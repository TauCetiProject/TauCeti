/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.MvPolynomial.Polya.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Coeff

/-!
# Checks for Pólya's theorem with the Powers–Reznick bound

For a real `c`, the binary quadratic form `f_c = x² - c x y + y²` (`TauCeti.PolyaChecks.quadratic`)
is written `a_{(2,0)} x² + a_{(1,1)} · 2 x y + a_{(0,2)} y²` with `a = (1, -c/2, 1)`, so `L = 1`
bounds its coefficients in the sense of Powers and Reznick as soon as `|c| ≤ 2`
(`TauCeti.PolyaChecks.abs_coeff_quadratic_le`). On the standard simplex `x + y = 1` it
equals `1 - (2 + c) x y`. For `-2 ≤ c` its minimum is `λ = (2 - c) / 4`, attained at `(1/2, 1/2)`.
The Powers–Reznick bound for `d = 2` then asks `1 < λ (N + 2)`, that is, `4 < (2 - c) (N + 2)`, and
under this condition every coefficient of degree `N + 2` of `(x + y)^N f_c` is positive
(`TauCeti.PolyaChecks.coeff_sum_X_pow_mul_quadratic_pos`).

The coefficient of `x^a y^b`, `a + b = N + 2`, in `(x + y)^N f_c` is, times `a! b!`, equal to
`N!` times `a (a - 1) - c a b + b (b - 1)`
(`TauCeti.PolyaChecks.coeff_sum_X_pow_mul_quadratic_mul_factorial`). At `a = b = k + 1` and
`c = 2k / (k + 1)` this vanishes for `N = 2k`, where `(2 - c) (N + 2) = 4`: the bound is attained
for every even `N` (`TauCeti.PolyaChecks.coeff_sum_X_pow_mul_quadratic_eq_zero`), so the
Powers–Reznick bound cannot be improved in degree `2`. The cases `c = 1` (`N > 2`) and
`c = 19/10` (`N > 38`) are worked out below. For `c = 2`, `f_2 = (x - y)²` has the zero
`(1/2, 1/2)` on the simplex, and every `(x + y)^N (x - y)²` has a negative coefficient.

## References

* V. Powers and B. Reznick, *A new bound for Pólya's theorem with applications to polynomials
  positive on polyhedra*, J. Pure Appl. Algebra 164 (2001), 221–229.
* Tan Ze Kang, *Degree bound of Pólya Positivstellensatz*, arXiv:1802.02752 (2018), equations
  (1)–(2).
-/

public section

open MvPolynomial Finsupp
open scoped Nat

namespace TauCeti.PolyaChecks

/-- The binary quadratic form `x² - c x y + y²`, in the variables `x = X 0` and `y = X 1`. -/
noncomputable def quadratic (c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 - C c * (X 0 * X 1) + X 1 ^ 2

/-- The value of `x² - c x y + y²` at a point. -/
@[simp]
theorem eval_quadratic (c : ℝ) (x : Fin 2 → ℝ) :
    eval x (quadratic c) = x 0 ^ 2 - c * (x 0 * x 1) + x 1 ^ 2 := by
  simp [quadratic]

/-- `x² - c x y + y²` is a form of degree `2`. -/
theorem isHomogeneous_quadratic (c : ℝ) : (quadratic c).IsHomogeneous 2 :=
  (((isHomogeneous_X_pow _ 2).sub
    ((isHomogeneous_C _ c).mul ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)))).add
      (isHomogeneous_X_pow _ 2))

/-- `x² - c x y + y²` as a sum of its three monomials. -/
theorem quadratic_eq_monomial_add (c : ℝ) :
    quadratic c = monomial (single 0 2) 1 + monomial (single 0 1 + single 1 1) (-c) +
      monomial (single 1 2) 1 := by
  have h (a b : ℕ) (r : ℝ) :
      monomial (single 0 a + single 1 b : Fin 2 →₀ ℕ) r = C r * X 0 ^ a * X 1 ^ b := by
    simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have h₀ (a : ℕ) : monomial (single 0 a : Fin 2 →₀ ℕ) (1 : ℝ) = X 0 ^ a := by
    simpa using h a 0 1
  have h₁ (b : ℕ) : monomial (single 1 b : Fin 2 →₀ ℕ) (1 : ℝ) = X 1 ^ b := by
    simpa using h 0 b 1
  rw [h₀, h₁, h, quadratic, map_neg]
  ring

/-- Its coefficients are `1`, `-c`, `1` at `x²`, `x y`, `y²`, and at most `L = 1` times the
multinomial coefficients `1, 2, 1` when `|c| ≤ 2`. -/
theorem abs_coeff_quadratic_le {c : ℝ} (hc : |c| ≤ 2) (α : Fin 2 →₀ ℕ) :
    |(quadratic c).coeff α| ≤ 1 * Nat.multinomial Finset.univ α := by
  classical
  have hm : (1 : ℝ) ≤ Nat.multinomial Finset.univ α := mod_cast Nat.multinomial_pos _ _
  rw [one_mul, quadratic_eq_monomial_add]
  simp only [AddMonoidAlgebra.coeff_add, _root_.add_apply, coeff_monomial]
  by_cases h1 : α = single 0 1 + single 1 1
  · subst h1
    simp [Finsupp.ext_iff, Fin.forall_fin_two, Nat.multinomial, Fin.sum_univ_two,
      Fin.prod_univ_two, hc]
  · simp only [h1, ↓reduceIte, add_zero]
    split_ifs with h2 h3 h3
    · subst h2
      simp [Finsupp.ext_iff, Fin.forall_fin_two] at h3
    · simpa using hm
    · simpa using hm
    · simp

/-- For `-2 ≤ c`, on the line `x + y = 1`, hence on the standard simplex, `x² - c x y + y²` is at
least `(2 - c) / 4`: there it equals `(2 - c) / 4 + (2 + c) (x - y)² / 4`. -/
theorem le_eval_quadratic {c : ℝ} (hc : -2 ≤ c) (x : Fin 2 → ℝ) (hsum : ∑ i, x i = 1) :
    (2 - c) / 4 ≤ eval x (quadratic c) := by
  rw [Fin.sum_univ_two] at hsum
  rw [eval_quadratic, show x 1 = 1 - x 0 by linarith]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + c) (sq_nonneg (2 * x 0 - 1))]

/-- The value of `x² - c x y + y²` at `(1/2, 1/2)` is `(2 - c) / 4`. For `-2 ≤ c` this is the
minimum on the simplex, by `TauCeti.PolyaChecks.le_eval_quadratic`. -/
theorem eval_quadratic_half (c : ℝ) : eval (fun _ ↦ 1 / 2) (quadratic c) = (2 - c) / 4 := by
  rw [eval_quadratic]
  ring

/-- **Pólya's theorem with the Powers–Reznick bound for `x² - c x y + y²`.** If `-2 ≤ c` and
`4 < (2 - c) (N + 2)`, every monomial of degree `N + 2` has a positive coefficient in
`(x + y)^N (x² - c x y + y²)`. -/
theorem coeff_sum_X_pow_mul_quadratic_pos {c : ℝ} (hc : -2 ≤ c) {N : ℕ}
    (hN : 4 < (2 - c) * (N + 2)) {β : Fin 2 →₀ ℕ} (hβ : β.degree = N + 2) :
    0 < ((∑ i, X i) ^ N * quadratic c).coeff β := by
  -- `c < 2`, since `N + 2 > 0`.
  have hc' : |c| ≤ 2 := abs_le.2 ⟨hc, by nlinarith [N.cast_nonneg (α := ℝ)]⟩
  refine (isHomogeneous_quadratic c).coeff_sum_X_pow_mul_pos
    (fun x _ ↦ le_eval_quadratic hc x) (abs_coeff_quadratic_le hc') ?_ hβ
  norm_num
  linarith

/-- The coefficient of `X 0 ^ p * X 1 ^ q` times `(X 0 + X 1) ^ N` at `x^a y^b`, scaled by
`a! b!`, is `N! (a)_p (b)_q`. -/
private theorem coeff_sum_X_pow_mul_X_pow_mul_X_pow_mul_factorial {N a b : ℕ} (p q : ℕ)
    (h : a + b = N + (p + q)) :
    ((∑ i, X i) ^ N * (X 0 ^ p * X 1 ^ q) : MvPolynomial (Fin 2) ℝ).coeff
        (single 0 a + single 1 b) * (a ! * b !) =
      N ! * (a.descFactorial p * b.descFactorial q) := by
  have := coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial (R := ℝ) (m := N)
    (single 0 a + single 1 b : Fin 2 →₀ ℕ) (single 0 p + single 1 q) (by simpa using h)
  simpa [Fin.prod_univ_two] using this

/-- **The coefficients of `(x + y)^N (x² - c x y + y²)`.** For `a + b = N + 2`, the coefficient
of `x^a y^b`, times `a! b!`, is `N! (a (a - 1) - c a b + b (b - 1))`. -/
theorem coeff_sum_X_pow_mul_quadratic_mul_factorial (c : ℝ) {N a b : ℕ} (h : a + b = N + 2) :
    ((∑ i, X i) ^ N * quadratic c).coeff (single 0 a + single 1 b) * (a ! * b !) =
      N ! * (a * (a - 1) - c * a * b + b * (b - 1)) := by
  have h₁ := coeff_sum_X_pow_mul_X_pow_mul_X_pow_mul_factorial 2 0 (h.trans rfl)
  have h₂ := coeff_sum_X_pow_mul_X_pow_mul_X_pow_mul_factorial 1 1 (h.trans rfl)
  have h₃ := coeff_sum_X_pow_mul_X_pow_mul_X_pow_mul_factorial 0 2 (h.trans rfl)
  simp only [pow_zero, mul_one, one_mul, pow_one, Nat.descFactorial_zero, Nat.cast_one,
    Nat.descFactorial_one, Nat.cast_descFactorial_two] at h₁ h₂ h₃
  rw [quadratic, mul_add, mul_sub, mul_left_comm _ (C c)]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, _root_.add_apply,
    _root_.sub_apply, coeff_C_mul]
  rw [add_mul, sub_mul, mul_assoc, h₁, h₂, h₃]
  ring

/-- **The Powers–Reznick bound is attained in degree `2`.** For `c = 2k / (k + 1)` the bound
`4 < (2 - c) (N + 2)` holds exactly when `N > 2k`; at `N = 2k` it is an equality, and there the
coefficient of `x^(k+1) y^(k+1)` in `(x + y)^(2k) (x² - c x y + y²)` is `0`. -/
theorem coeff_sum_X_pow_mul_quadratic_eq_zero (k : ℕ) :
    ((∑ i, X i) ^ (2 * k) * quadratic (2 * k / (k + 1))).coeff
      (single 0 (k + 1) + single 1 (k + 1)) = 0 := by
  have h := coeff_sum_X_pow_mul_quadratic_mul_factorial (2 * k / (k + 1)) (N := 2 * k)
    (a := k + 1) (b := k + 1) (by ring)
  have hf : ((k + 1)! * (k + 1)! : ℝ) ≠ 0 := by positivity
  refine (mul_eq_zero.1 (h.trans ?_)).resolve_right hf
  rw [mul_eq_zero]
  right
  push_cast
  field_simp
  ring

/-- For `c = 2k / (k + 1)` the Powers–Reznick hypothesis at `N = 2k` is the equality
`(2 - c) (N + 2) = 4`. -/
theorem two_sub_mul_add_two_eq_four (k : ℕ) :
    (2 - 2 * k / (k + 1) : ℝ) * ((2 * k : ℕ) + 2) = 4 := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **A zero on the simplex rules out every `N`.** `(x + y)^N (x - y)²` has a negative
coefficient for every `N`: the coefficient of `x^a y^b` with `b = ⌊(N + 2) / 2⌋` and
`a = N + 2 - b`. -/
theorem exists_coeff_sum_X_pow_mul_quadratic_two_neg (N : ℕ) :
    ∃ β : Fin 2 →₀ ℕ, β.degree = N + 2 ∧ ((∑ i, X i) ^ N * quadratic 2).coeff β < 0 := by
  obtain ⟨a, b, hab, hba⟩ : ∃ a b : ℕ, a + b = N + 2 ∧ (a = b ∨ a = b + 1) :=
    ⟨N + 2 - (N + 2) / 2, (N + 2) / 2, by omega, by omega⟩
  refine ⟨single 0 a + single 1 b, by simp [hab], ?_⟩
  have h := coeff_sum_X_pow_mul_quadratic_mul_factorial 2 hab
  have hf : (0 : ℝ) < a ! * b ! := by positivity
  have hN : (0 : ℝ) < N ! := by positivity
  -- `a (a - 1) - 2 a b + b (b - 1) = (a - b)² - (a + b)`, and `a - b ∈ {0, 1}`.
  have hd : (a : ℝ) * (a - 1) - 2 * a * b + b * (b - 1) < 0 := by
    have hab' : (a : ℝ) + b = N + 2 := by exact_mod_cast hab
    rcases hba with rfl | rfl
    · nlinarith
    · push_cast at hab' ⊢
      nlinarith
  by_contra hc
  nlinarith [mul_nonneg (not_lt.1 hc) hf.le, mul_neg_of_pos_of_neg hN hd]

/-! ### `x² - x y + y²`: the bound asks `N > 2` -/

example : quadratic 1 = (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) - X 0 * X 1 + X 1 ^ 2 := by
  simp [quadratic]

/-- `(x + y) f = x³ + y³`. -/
example : (X 0 + X 1) * quadratic 1 = (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℝ) := by
  simp only [quadratic, map_one, one_mul]
  ring

/-- `(x + y)² f = x⁴ + x³ y + x y³ + y⁴`, with coefficient `0` at `x² y²`. -/
example : (X 0 + X 1) ^ 2 * quadratic 1 =
    (X 0 ^ 4 + X 0 ^ 3 * X 1 + X 0 * X 1 ^ 3 + X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) := by
  simp only [quadratic, map_one, one_mul]
  ring

example : ((∑ i, X i) ^ 2 * quadratic 1).coeff (single 0 2 + single 1 2) = 0 := by
  have := coeff_sum_X_pow_mul_quadratic_eq_zero 1
  norm_num at this ⊢
  exact this

/-- `(x + y)³ f = x⁵ + 2 x⁴ y + x³ y² + x² y³ + 2 x y⁴ + y⁵`. -/
example : (X 0 + X 1) ^ 3 * quadratic 1 =
    (X 0 ^ 5 + 2 * X 0 ^ 4 * X 1 + X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 3 + 2 * X 0 * X 1 ^ 4 +
      X 1 ^ 5 : MvPolynomial (Fin 2) ℝ) := by
  simp only [quadratic, map_one, one_mul]
  ring

/-- `λ = 1/4`, attained at `(1/2, 1/2)`. -/
example : eval (fun _ ↦ 1 / 2) (quadratic 1) = 1 / 4 := by
  rw [eval_quadratic_half]
  norm_num

/-- `L = 1` and `λ = 1/4`: the bound `4 < N + 2` holds at `N = 3`. -/
example {β : Fin 2 →₀ ℕ} (hβ : β.degree = 5) : 0 < ((∑ i, X i) ^ 3 * quadratic 1).coeff β :=
  coeff_sum_X_pow_mul_quadratic_pos (by norm_num) (by norm_num) hβ

/-! ### `x² - (19/10) x y + y²`: the bound asks `N > 38` -/

/-- `λ = 1/40`, attained at `(1/2, 1/2)`. -/
example : eval (fun _ ↦ 1 / 2) (quadratic (19 / 10)) = 1 / 40 := by
  rw [eval_quadratic_half]
  norm_num

/-- `c = 19/10` is `2k / (k + 1)` for `k = 19`, and at `N = 38` the bound is an equality. -/
example : (2 - 19 / 10 : ℝ) * ((38 : ℕ) + 2) = 4 := by
  have := two_sub_mul_add_two_eq_four 19
  norm_num at this ⊢

/-- `N = 38` leaves the coefficient `0` at `x^20 y^20`. -/
example : ((∑ i, X i) ^ 38 * quadratic (19 / 10)).coeff (single 0 20 + single 1 20) = 0 := by
  have := coeff_sum_X_pow_mul_quadratic_eq_zero 19
  norm_num at this ⊢
  exact this

/-- `N = 39` makes every coefficient positive. -/
example {β : Fin 2 →₀ ℕ} (hβ : β.degree = 41) :
    0 < ((∑ i, X i) ^ 39 * quadratic (19 / 10)).coeff β :=
  coeff_sum_X_pow_mul_quadratic_pos (by norm_num [abs_le]) (by norm_num) hβ

/-! ### `(x - y)²`: a zero on the simplex -/

/-- For `c = 2` the form is `(x - y)²`. -/
theorem quadratic_two : quadratic 2 = (X 0 - X 1) ^ 2 := by
  simp only [quadratic, map_ofNat]
  ring

/-- `(x - y)²` vanishes at `(1/2, 1/2)`, and every `(x + y)^N (x - y)²` has a negative coefficient
of degree `N + 2`. -/
example (N : ℕ) : eval (fun _ ↦ 1 / 2) ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 ∧
    ∃ β : Fin 2 →₀ ℕ, β.degree = N + 2 ∧
      ((∑ i, X i) ^ N * (X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℝ).coeff β < 0 := by
  rw [← quadratic_two, eval_quadratic_half]
  exact ⟨by norm_num, exists_coeff_sum_X_pow_mul_quadratic_two_neg N⟩

end TauCeti.PolyaChecks
