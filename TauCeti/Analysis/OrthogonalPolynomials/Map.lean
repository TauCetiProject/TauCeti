/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# Polynomial images of measures and affine changes of variable

To test two polynomials for orthogonality under the image of `μ` by a polynomial `P`,
compose both with `P` and compute their pairing under `μ`. The module `Parity` uses this
identity for reflection `x ↦ -x`. The module `QuadraticSubstitution` uses it for squaring
and then applies the affine change of variable `t ↦ 2t - 1` to obtain the substitution
`x ↦ 2x² - 1`.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_map_eval`: transport of the pairing by a polynomial.
* `TauCeti.OrthogonalPolynomials.monic_map_affine_comp`: the monic orthogonal polynomials of the
  image of a measure under `x ↦ a x + b`.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.map_eval`: the image of an orthogonality
  measure under a nonconstant polynomial is an orthogonality measure.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-! ## Images under a polynomial -/

/-- The pairing of the image of `μ` under a polynomial `P` is the pairing of the compositions
with `P`. -/
theorem pairing_map_eval (μ : Measure ℝ) (P p q : ℝ[X]) :
    pairing (μ.map fun x ↦ P.eval x) p q = pairing μ (p.comp P) (q.comp P) := by
  rw [pairing_def, pairing_def, integral_map P.continuous.aemeasurable (by fun_prop)]
  simp only [eval_comp]

/-- A polynomial image of a measure with finite moments has finite moments. -/
theorem integrable_pow_map_eval (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (P : ℝ[X]) (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (μ.map fun x ↦ P.eval x) := by
  refine (integrable_map_measure (continuous_pow n).aestronglyMeasurable
    P.continuous.aemeasurable).2 ?_
  simpa [Function.comp_def] using
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint (P ^ n)

/-- The image of an orthogonality measure under a nonconstant polynomial is an orthogonality
measure. -/
theorem IsOrthogonalityMeasure.map_eval (hμ : IsOrthogonalityMeasure μ) {P : ℝ[X]}
    (hP : P.natDegree ≠ 0) : IsOrthogonalityMeasure (μ.map fun x ↦ P.eval x) := by
  refine isOrthogonalityMeasure_iff_pairing_self_pos.2
    ⟨integrable_pow_map_eval hμ.integrable_pow P, fun q hq ↦ ?_⟩
  rw [pairing_map_eval]
  refine hμ.pairing_self_pos fun h ↦ ?_
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact hq h
  · exact hP (by rw [h, natDegree_C])

/-- **Affine change of variable.** Let `μ` have finite moments and at least `n` support points.
The monic orthogonal polynomial of degree `n` of the image of `μ` under `x ↦ a x + b`, taken at
`a x + b`, is `aⁿ` times that of `μ` at `x`. -/
theorem monic_map_affine_comp (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (a b : ℝ) :
    (monic (μ.map fun x ↦ a * x + b) n).comp (C a * X + C b) = C (a ^ n) * monic μ n := by
  have hP : (fun x : ℝ ↦ a * x + b) = fun x ↦ (C a * X + C b : ℝ[X]).eval x := by simp
  set ν := μ.map fun x ↦ a * x + b
  have hν (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ν := by
    unfold ν
    rw [hP]
    exact integrable_pow_map_eval hint _ k
  rcases eq_or_ne a 0 with rfl | ha
  · -- the image is a point mass at `b`, and `p n` is orthogonal to `1`
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp
    have h1 : 0 < pairing μ 1 1 := pairing_self_pos_of_natDegree_lt hint one_ne_zero
      ((by simpa using hn0 : ((1 : ℝ[X]).natDegree : ℕ∞) < n).trans_le hn)
    have hconst : (monic ν n).eval b * pairing μ 1 1 = 0 := by
      have h := pairing_map_eval μ (C 0 * X + C b) (monic ν n) 1
      rw [← hP, pairing_monic_eq_zero hν (by simpa using hn0)] at h
      simp only [C_0, zero_mul, zero_add, comp_C, eval_one, C_1] at h
      rw [← pairing_C_mul_left, mul_one]
      exact h.symm
    have heval := (mul_eq_zero_iff_right h1.ne').1 hconst
    simp only [C_0, zero_mul, zero_add, comp_C, heval, zero_pow hn0.ne']
  · -- `a⁻ⁿ` times the left side is monic and orthogonal to all polynomials of lower degree
    have hdeg : (C a * X + C b : ℝ[X]).natDegree = 1 := natDegree_linear ha
    have hinv : (C a⁻¹ * (X - C b) : ℝ[X]).comp (C a * X + C b) = X := by
      simp [← mul_assoc, ← C_mul, ha]
    have key : C (a ^ n)⁻¹ * (monic ν n).comp (C a * X + C b) = monic μ n := by
      refine eq_monic hint hn ?_ ?_ fun q hq ↦ ?_
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp [hdeg]),
          (monic_monic ν n).leadingCoeff, natDegree_monic, leadingCoeff_linear ha, one_mul,
          inv_mul_cancel₀ (pow_ne_zero n ha)]
      · rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero n ha)), natDegree_comp, hdeg,
          natDegree_monic, mul_one]
      · have hq' : q = (q.comp (C a⁻¹ * (X - C b))).comp (C a * X + C b) := by
          rw [comp_assoc, hinv, comp_X]
        have hdegq : (q.comp (C a⁻¹ * (X - C b))).natDegree < n := by
          rw [natDegree_comp, natDegree_C_mul (inv_ne_zero ha), natDegree_X_sub_C, mul_one]
          exact hq
        rw [pairing_C_mul_left, hq', ← pairing_map_eval, ← hP, pairing_monic_eq_zero hν hdegq,
          mul_zero]
    rw [← key, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero n ha), C_1, one_mul]

end TauCeti.OrthogonalPolynomials
