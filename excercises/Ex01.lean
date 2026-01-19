-- 姜懿轩

import Mathlib

-- 看看如下check命令在infoview分别输出什么并理解原因:
section
variable (a b c : ℝ)

#check (a : ℝ)
-- #check (a : ℕ)
#check (mul_comm a b : a * b = b * a)
#check mul_assoc c a b
#check mul_comm a
#check mul_comm

end

-- 按定义相等
example (a b : ℝ) : a - b = a + -b := by
  rfl


-- 只用 rw tactic和 #check 给出的定理完成如下习题

section
variable (a b c d f e : ℝ)

#check lt_trans
#check mul_assoc
#check mul_comm

example : c * b * a = b * (a * c) := by
  rw [mul_assoc, mul_comm, mul_assoc]

example : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

example (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  rw [mul_assoc a, h, ← mul_assoc]

#check sub_self

example (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  rw[hyp, hyp', mul_comm, sub_self]

#check mul_add
#check add_mul
#check add_assoc
#check two_mul

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw[add_mul,mul_add,mul_add,← add_assoc,mul_comm b a]
  rw[add_assoc (a * a) (a * b),← two_mul]

#check add_zero
#check pow_two
#check mul_sub
#check add_sub
#check sub_sub

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  rw[add_mul,mul_sub,mul_sub,add_sub,add_comm]
  rw[add_sub,add_comm,← add_sub,mul_comm b a]
  rw[sub_self,add_zero,pow_two,pow_two]
end


-- 使用 rw , 考虑结合 \verb|exact, nth_rw, have, apply 完成如下练习

example (a b c d : ℝ) (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw[two_mul,add_mul]
  nth_rw 2 [← hyp']
  rw[mul_comm]
  exact hyp

example (a b c : ℕ) (h : a + b = c) : (a + b) * (a + b) = a * c + b * c := by
  nth_rw 2 [h]
  exact add_mul a b c

#check add_left_cancel
example (a : ℝ) : 0 * a = 0 := by
  have h: 0 * a + 0 * a = 0 * a + 0 := by
    rw[← add_mul,add_zero,add_zero]
  rw[add_left_cancel h]


#check neg_add_cancel_left

theorem neg_eq_of_add_eq_zero {a b : ℝ} (h : a + b = 0) : -a = b := by
  have f : -a + (a + b) = b := by
    exact neg_add_cancel_left a b
  rw [h,add_zero] at f
  exact f

theorem neg_neg' (a : ℝ) : - -a = a := by
  have h : -a + a = 0 := by
    nth_rw 2 [← add_zero a]
    rw[neg_add_cancel_left]
  apply neg_eq_of_add_eq_zero h

#check inv_mul_cancel
#check one_mul

theorem my_mul_inv_cancel {G : Type*} [Group G] (a : G) : a * a⁻¹ = 1 := by
  have h : (a⁻¹)⁻¹ * a⁻¹ * a * a⁻¹ = (a⁻¹)⁻¹ * a⁻¹ := by
    rw[mul_assoc (a⁻¹)⁻¹, inv_mul_cancel, mul_assoc,one_mul]
  rw[inv_mul_cancel a⁻¹,one_mul] at h
  exact h
