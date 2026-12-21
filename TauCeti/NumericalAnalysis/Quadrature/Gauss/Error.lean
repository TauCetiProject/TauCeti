/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.OrthogonalPolynomials.System
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.MeasureTheory.Integral.MeanValue

/-!
# The error of Gauss quadrature

Let `μ` be an orthogonality measure carried by `[a, b]`, and let `f` be `2n` times continuously
differentiable on `[a, b]`. The `n`-point Gauss rule of `μ`, with nodes the zeros `x_i` of the
monic orthogonal polynomial `π_n` and weights the Christoffel numbers `λ_i`, has the error
`∫ f dμ - ∑ λ_i f(x_i) = f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ` for some `ξ ∈ (a, b)`
(`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.exists_gauss_remainder`). For `n = 0` the
rule is empty and this is the mean value theorem for integrals.

The proof interpolates `f` in the sense of Hermite, with values and first derivatives at the
nodes, by a polynomial `H` of degree less than `2n`; the Gauss rule is exact on `H`. The Hermite
error formula gives `f(t) - H(t) = f⁽²ⁿ⁾(ξ_t) / (2n)! · π_n(t)²` with `ξ_t ∈ [a, b]`, and with
`ξ_t ∈ (a, b)` when `t ∈ (a, b)`, by applying it on a subinterval of `(a, b)` that contains `t`
and the nodes. Integrating against `μ`, the quotient `∫ (f - H) dμ / ∫ π_n² dμ` is a value of
`f⁽²ⁿ⁾ / (2n)!` on `(a, b)`: otherwise the continuous function `f⁽²ⁿ⁾ / (2n)!` stays on one side
of it on `(a, b)`, hence on `[a, b]`, and the integral comparison is strict because `μ` is not
carried by a finite set. Derivatives are taken within `[a, b]`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Corollary to Theorem 1.48.
* P. J. Davis, P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984,
  §2.7.
* The argument follows `NASC.exists_gauss_remainder` of B. Braams, `lean-NASC`,
  https://github.com/bjbraams/lean-NASC (`NASC/Quadrature/Errors.lean`).
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti

namespace OrthogonalPolynomials.IsOrthogonalityMeasure

variable {μ : Measure ℝ}

/-- **The error of Gauss quadrature** (Gautschi, Corollary to Theorem 1.48). For an orthogonality
measure `μ` carried by `[a, b]` and `f` of class `C^{2n}` on `[a, b]`, the error of the `n`-point
Gauss rule is `f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ` for some `ξ ∈ (a, b)`, where `π_n = monic μ n`. -/
theorem exists_gauss_remainder (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x, f x ∂μ) - ∑ i, christoffelNumber μ n i * f (zeros μ n i) =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * normSq μ (monic μ) n := by
  have hab' := lt_of_ae_mem_Icc (by simpa using hμ.not_ae_mem_finset {a}) hab
  have := hμ.isFiniteMeasure
  have hxIn (i : Fin n) : zeros μ n i ∈ Ioo a b := hμ.zeros_mem_Ioo hab n i
  obtain ⟨H, hH, hHvd⟩ := Polynomial.exists_degree_lt_eval_eq_and_derivative_eval_eq f
    (iteratedDerivWithin 1 f (Icc a b)) (zeros μ n)
  rw [Fintype.card_fin] at hH
  have hHv (i : Fin n) := (hHvd i).1
  have hHd (i : Fin n) := (hHvd i).2
  let D (z : ℝ) : ℝ := iteratedDerivWithin (2 * n) f (Icc a b) z / (2 * n)!
  let W (t : ℝ) : ℝ := (monic μ n).eval t ^ 2
  let F (t : ℝ) : ℝ := f t - H.eval t
  have hW_eq (t : ℝ) : W t = (∏ i, (t - zeros μ n i)) ^ 2 := by
    simp only [W, hμ.monic_eq_prod_zeros n, eval_prod, eval_sub, eval_X, eval_C]
  have hfi : Integrable f μ := by
    have h : IntegrableOn f (Icc a b) μ := hf.continuousOn.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hab] at h
  have hF : Integrable F μ := hfi.sub (hμ.integrable_eval H)
  have hW : Integrable W μ := by
    simpa only [W, sq] using hμ.integrable_eval_mul_eval (monic μ n) (monic μ n)
  have hWI : ∫ t, W t ∂μ = normSq μ (monic μ) n := by simp only [W, normSq_def, pairing_def, sq]
  have hWpos : 0 < ∫ t, W t ∂μ := by
    rw [hWI, normSq_def]
    exact hμ.pairing_self_pos (monic_ne_zero μ n)
  have hD : ContinuousOn D (Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab')).div_const _
  have hWp (t : ℝ) (ht : t ∉ (monic μ n).roots.toFinset) : 0 < W t :=
    sq_pos_of_ne_zero fun h ↦ ht
      (Multiset.mem_toFinset.2 ((mem_roots (monic_ne_zero μ n)).2 h))
  obtain ⟨ξ, hξ, hDξ⟩ := exists_mem_Ioo_eq_integral_div_integral hμ.not_ae_mem_finset
    hab hF hW (fun t ↦ sq_nonneg _) hWp hD
    (fun t ht ↦ by
      simpa only [hW_eq] using exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo (hμ.zeros_injective n)
        hab' hxIn hf hH hHv hHd ht)
  refine ⟨ξ, hξ, ?_⟩
  -- the Gauss rule is exact on the interpolant
  have hsum : ∑ i, christoffelNumber μ n i * f (zeros μ n i) = ∫ t, H.eval t ∂μ := by
    simp only [← hHv]
    rcases eq_or_ne H 0 with rfl | hH0
    · simp
    · exact (hμ.integral_eq_sum_christoffelNumber ((natDegree_lt_iff_degree_lt hH0).2 hH)).symm
  rw [hsum, ← integral_sub hfi (hμ.integrable_eval H), ← hWI]
  exact (show D ξ * ∫ t, W t ∂μ = ∫ t, F t ∂μ by rw [hDξ, div_mul_cancel₀ _ hWpos.ne']).symm

end OrthogonalPolynomials.IsOrthogonalityMeasure

end TauCeti
