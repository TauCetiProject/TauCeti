/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# The Choi–Lam quartic is not a sum of squares

The Choi–Lam quartic `Q(x, y, z, w) = x²y² + x²z² + y²z² + w⁴ − 4xyzw` (`TauCeti.choiLamQ`) is a
form of degree `4` in four variables. It is nonnegative over every ordered ring, by the inequality
of the arithmetic and geometric means for its four positive terms, whose product is `(xyzw)⁴`
(`TauCeti.eval_choiLamQ_nonneg`), but it is not a sum of squares of polynomials
(`TauCeti.not_isSumSq_choiLamQ`). It is the base case in degree `4` of the negative half of
Hilbert's 1888 theorem.

The proof is by term inspection. The exponents of `Q` span the simplex with vertices `(2, 2, 0, 0)`,
`(2, 0, 2, 0)`, `(0, 2, 2, 0)` and `(0, 0, 0, 4)`, cut out in the hyperplane of degree `4` by the
triangle inequalities `v₀ ≤ v₁ + v₂`, `v₁ ≤ v₀ + v₂` and `v₂ ≤ v₀ + v₁`. If `Q = ∑ₖ qₖ²`, Reznick's
theorem on Newton polytopes (`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`) puts twice
every exponent of every `qₖ` there, so the `qₖ` are combinations of `xy`, `xz`, `yz` and `w²`. No
two of these multiply to `xyzw`, so `xyzw` has coefficient `0` in `∑ₖ qₖ²`, while in `Q` it is
`−4`. The argument works over every nontrivial formally real coefficient ring, such as `ℚ` or `ℝ`.

## Main definitions

* `TauCeti.choiLamQ R`: the Choi–Lam quartic in `MvPolynomial (Fin 4) R`.

## Main results

* `TauCeti.eval_choiLamQ_nonneg`: the Choi–Lam quartic is nonnegative.
* `TauCeti.not_isSumSq_choiLamQ`: the Choi–Lam quartic is not a sum of squares.

## References

* M. D. Choi and T. Y. Lam, *Extremal positive semidefinite forms*, Math. Ann. 231 (1977), 1–18.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4c.
-/

public section

open MvPolynomial Finsupp

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The Choi–Lam quartic `x²y² + x²z² + y²z² + w⁴ − 4xyzw`, in the variables `x = X 0`, `y = X 1`,
`z = X 2` and `w = X 3`. -/
noncomputable def choiLamQ : MvPolynomial (Fin 4) R :=
  X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 3 ^ 4 - 4 * X 0 * X 1 * X 2 * X 3

@[simp]
theorem eval_choiLamQ (x : Fin 4 → R) :
    eval x (choiLamQ R) = x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 3 ^ 4 -
      4 * x 0 * x 1 * x 2 * x 3 := by
  simp [choiLamQ]

/-- The Choi–Lam quartic is a form of degree `4`. -/
theorem isHomogeneous_choiLamQ : (choiLamQ R).IsHomogeneous 4 := by
  have h (a b c d : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d : MvPolynomial (Fin 4) R)
      |>.IsHomogeneous (a + b + c + d) :=
    (((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
      (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
  convert ((((h 2 2 0 0).add (h 2 0 2 0)).add (h 0 2 2 0)).add (h 0 0 0 4)).sub
    ((h 1 1 1 1).C_mul 4) using 1
  simp only [choiLamQ, pow_zero, pow_one, mul_one, one_mul, map_ofNat]
  ring

/-- The Choi–Lam quartic as a sum of its five monomials. -/
theorem choiLamQ_eq_monomial_add :
    choiLamQ R = monomial (single 0 2 + single 1 2) 1 + monomial (single 0 2 + single 2 2) 1 +
      monomial (single 1 2 + single 2 2) 1 + monomial (single 3 4) 1 +
      monomial (single 0 1 + single 1 1 + single 2 1 + single 3 1) (-4) := by
  have h₁ (β : Fin 4 →₀ ℕ) (i : Fin 4) (a : ℕ) (r : R) :
      monomial (β + single i a) r = monomial β r * X i ^ a := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have h₂ (i : Fin 4) (a : ℕ) (r : R) : monomial (single i a) r = C r * X i ^ a := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  simp only [h₁, h₂, choiLamQ, map_neg, map_one, map_ofNat, pow_one]
  ring

/-- The exponents of the Choi–Lam quartic are among `(2, 2, 0, 0)`, `(2, 0, 2, 0)`, `(0, 2, 2, 0)`,
`(0, 0, 0, 4)` and `(1, 1, 1, 1)`. -/
theorem support_choiLamQ_subset :
    (choiLamQ R).support ⊆
      {single 0 2 + single 1 2, single 0 2 + single 2 2, single 1 2 + single 2 2, single 3 4,
        single 0 1 + single 1 1 + single 2 1 + single 3 1} := by
  classical
  intro α hα
  rw [MvPolynomial.mem_support_iff, choiLamQ_eq_monomial_add] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! h
  simp [coeff_monomial, h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm] at hα

/-- The coefficient of `xyzw` in the Choi–Lam quartic is `−4`. -/
theorem coeff_choiLamQ_one_one_one_one :
    (choiLamQ R).coeff (single 0 1 + single 1 1 + single 2 1 + single 3 1) = -4 := by
  classical
  rw [choiLamQ_eq_monomial_add]
  simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ]

variable {R}

/-- **The Choi–Lam quartic is nonnegative**, by the inequality of the arithmetic and geometric
means for `x²y²`, `x²z²`, `y²z²` and `w⁴`. With `t = |xy|`, `x²z² + y²z² ≥ 2tz²` and
`x²y² + w⁴ ≥ 2tw²`, and `2t (z² + w²) ≥ 4t |z| |w| ≥ 4xyzw`. -/
theorem eval_choiLamQ_nonneg [LinearOrder R] [IsStrictOrderedRing R] (x : Fin 4 → R) :
    0 ≤ eval x (choiLamQ R) := by
  rw [eval_choiLamQ]
  have h₁ : 2 * |x 0 * x 1| * x 2 ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * x 2 ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_mul]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  have h₂ : 2 * |x 0 * x 1| * x 3 ^ 2 ≤ x 0 ^ 2 * x 1 ^ 2 + x 3 ^ 4 := by
    nlinarith [sq_nonneg (|x 0 * x 1| - x 3 ^ 2), sq_abs (x 0 * x 1)]
  have h₃ : x 0 * x 1 * x 2 * x 3 ≤ |x 0 * x 1| * (|x 2| * |x 3|) := by
    rw [← abs_mul, ← abs_mul, ← mul_assoc]
    exact le_abs_self _
  have h₄ : 2 * |x 0 * x 1| * (|x 2| * |x 3|) ≤ |x 0 * x 1| * (x 2 ^ 2 + x 3 ^ 2) := by
    rw [← sq_abs (x 2), ← sq_abs (x 3)]
    nlinarith [mul_nonneg (abs_nonneg (x 0 * x 1)) (sq_nonneg (|x 2| - |x 3|))]
  linarith

variable [IsFormallyReal R]

/-- If the Choi–Lam quartic is `∑ i ∈ s, q i ^ 2`, every exponent `α` of every `q k` has degree `2`
and satisfies the triangle inequalities `α₀ ≤ α₁ + α₂`, `α₁ ≤ α₀ + α₂`, `α₂ ≤ α₀ + α₁`: twice
these exponents span the Newton polytope of the quartic. -/
private theorem mem_of_choiLamQ_eq {ι : Type*} {s : Finset ι} {q : ι → MvPolynomial (Fin 4) R}
    (h : choiLamQ R = ∑ i ∈ s, q i ^ 2) {k : ι} (hk : k ∈ s) {α : Fin 4 →₀ ℕ}
    (hα : α ∈ (q k).support) :
    α 0 ≤ α 1 + α 2 ∧ α 1 ≤ α 0 + α 2 ∧ α 2 ≤ α 0 + α 1 ∧ α 0 + α 1 + α 2 + α 3 = 2 := by
  set C : Set (Fin 4 → ℝ) :=
    {v | v 0 ≤ v 1 + v 2 ∧ v 1 ≤ v 0 + v 2 ∧ v 2 ≤ v 0 + v 1 ∧ v 0 + v 1 + v 2 + v 3 = 4}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · linear_combination a * hx.2.2.2 + b * hy.2.2.2 + 4 * hab
  have hN : newtonPolytope (choiLamQ R) ⊆ C := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ?_
    have := support_choiLamQ_subset R hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [C]
  have hα2 := hN (h ▸ two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  simp only [C, Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply, smul_eq_mul] at hα2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hα2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (α 0 : ℝ) ≤ α 1 + α 2)
  · exact_mod_cast (by linarith : (α 1 : ℝ) ≤ α 0 + α 2)
  · exact_mod_cast (by linarith : (α 2 : ℝ) ≤ α 0 + α 1)
  · exact_mod_cast (by linarith : (α 0 : ℝ) + α 1 + α 2 + α 3 = 2)

/-- **The Choi–Lam quartic is not a sum of squares** (Choi and Lam 1977; Reznick 2000, §4c), over
any nontrivial formally real coefficient ring, such as `ℝ`. -/
theorem not_isSumSq_choiLamQ [Nontrivial R] : ¬ IsSumSq (choiLamQ R) := by
  intro h
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- The admissible exponents are those of `xy`, `xz`, `yz` and `w²`; no two of them add up to
  -- the exponent of `xyzw`.
  have hc := coeff_sum_sq_eq_zero_of_forall_add_ne Finset.univ q
    (S := {α | α 0 ≤ α 1 + α 2 ∧ α 1 ≤ α 0 + α 2 ∧ α 2 ≤ α 0 + α 1 ∧ α 0 + α 1 + α 2 + α 3 = 2})
    (fun _ hi _ hγ ↦ mem_of_choiLamQ_eq hq hi hγ)
    (γ := single 0 1 + single 1 1 + single 2 1 + single 3 1)
    (by
      rintro a ⟨ha₁, ha₂, ha₃, ha₄⟩ b ⟨hb₁, hb₂, hb₃, hb₄⟩ he
      have h₀ := congr($he 0)
      have h₁ := congr($he 1)
      have h₂ := congr($he 2)
      have h₃ := congr($he 3)
      simp only [coe_add, Pi.add_apply, single_apply] at h₀ h₁ h₂ h₃
      norm_num at h₀ h₁ h₂ h₃
      omega)
  rw [← hq, coeff_choiLamQ_one_one_one_one, neg_eq_zero] at hc
  -- `4 = 0` in a formally real ring forces `1 = 0`.
  refine one_ne_zero (IsFormallyReal.eq_zero_of_nsmul_eq_zero (four_ne_zero (α := ℕ))
    (a := (1 : R)) ?_)
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast hc

end TauCeti
