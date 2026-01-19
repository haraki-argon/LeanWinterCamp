import Mathlib
#eval 1+1
#check 1+1

def f (x : ℕ) :=
  x+3
#check f

#check 2+2=4

/-
theorem the_first_exapmple {G : Type*} [Group G] {a b c d e f : G} (h : a * b = c * d) (h' : e = f) : a * (b * e)=c * (d * f) := by
  sorry
-/

def div_two {a : ℕ} (h : Even a) : ℕ := a / 2


example (a b c : Real) : (a * b) * c = a * (b * c) := by
  exact mul_assoc a b c

example (x y : Real) : x + 37 * y = x + 37 * y := by
  rfl

example (a b c : Real) (h1 : a < b) (h2 : b < c) : (a < c):= by
  apply lt_trans h1 h2
-- apply 相比 exact，可以拆分目标，不用直接满足所有条件
example (a b c : Real) (h1 : a < b) (h2 : b < c) : (a < c):= by
  apply lt_trans
  apply h1
  apply h2

example (a b c : Real) (h1 : a < b) (h2 : b < c) : (a < c):= by
  apply lt_trans ?_ h2
  apply h1
-- ?_ 代表未完成的条件

-- rw：左换成右
example (a b c d : ℝ) (h1 : a = c) (h2 : b = d) : (a * b = c * d):= by
  rw [h1, h2]

example (a b c d : ℝ) (h1 : a = c) (h2 : b = d) : (a * b = c * d):= by
  rw [<- h1, <- h2]
  -- <- 代表右换成左

#check mul_add
example (a : ℝ) : a * 0 + a * 0 = a * 0 := by
  rw [← mul_add]
  rw [add_zero]

-- rw 的参数匹配
#check mul_comm
example (a b c : ℝ) : a * (b * c)= b * c * a := by
  rw [mul_comm] -- 第一个能匹配的对

example (a b c : ℝ) : a * (b * c)= b * c * a := by
  rw [mul_comm a (b * c)]

example (a b c : ℝ) : a * (b * c)= a * (c * b):= by
  rw [mul_comm b c] -- 想要交换 b 和 c

-- section 和 variable
-- section 是 variable 的作用域
section haraki
variable (a b c d e f : ℝ)

#check add_mul
-- nth_rw
example {h : a + b = c} : (a + b) * (a + b) = a * c + b * c := by
  nth_rw 2 [h]
  rw [add_mul]

-- have：中途引理
example : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0:= by
    rw [← mul_add, add_zero, add_zero]
  rw [add_left_cancel h]
  -- rw [add_left_cancel this]
end haraki

-- 用 structure 打包信息
structure Point where
  (x : ℝ)
  (y : ℝ)
  (z : ℝ)

-- 函数的线性性
structure IsLinear (f : ℝ → ℝ) where
  is_additive : ∀ x y : ℝ, f (x + y) = f x + f y
  is_scalar : ∀ (c x : ℝ), f (c * x) = c * f x

-- class k类型，instance 宣告一个实例

class PreOrder' (α : Type*) where
  le : α → α → Prop
  le_refl : ∀ a : α, le a a
  le_trans : ∀ {a b c : α}, le a b → le b c → le a c

instance : PreOrder' ℝ where
  le := sorry
  le_refl := sorry
  le_trans := sorry

-- 三种括号参数：(), [], {}
