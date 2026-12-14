/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Analysis.SpecialFunctions.Laguerre.Measure
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Laguerre.Orthogonality

/-!
# The Laguerre polynomials as an orthogonal system

For `-1 < α` the Laguerre measure `x ^ α e^{-x} dx` on `(0, ∞)` is an orthogonality measure, and
the generalized Laguerre polynomials `Lₙ^{(α)}` are an orthogonal system for it with squared norms
`hₙ = Γ(n + α + 1) / n!` (DLMF 18.2.1 with Table 18.3.1). This places them in the general theory
of `TauCeti.OrthogonalPolynomials`: for instance the Christoffel–Darboux identity
`TauCeti.OrthogonalPolynomials.cdKernel_eq` applies to them.

## Main results

* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_laguerreMeasure`: the Laguerre measure is
  an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.isOrthogonal_laguerre`: the Laguerre polynomials are an
  orthogonal system for it.
* `TauCeti.OrthogonalPolynomials.normSq_laguerre`: their squared norms are `Γ(n + α + 1) / n!`.

## References

* *NIST Digital Library of Mathematical Functions*, 18.2.1 and Table 18.3.1.
-/

public section

open MeasureTheory Polynomial Real Set
open scoped Nat

namespace TauCeti.OrthogonalPolynomials

variable {α : ℝ}

/-- For `-1 < α` the Laguerre measure `x ^ α e^{-x} dx` on `(0, ∞)` is an orthogonality
measure. -/
theorem isOrthogonalityMeasure_laguerreMeasure (hα : -1 < α) :
    IsOrthogonalityMeasure (laguerreMeasure α) := by
  have hmass := integral_laguerreMeasure (α := α) fun _ ↦ (1 : ℝ)
  simp only [integral_const, smul_eq_mul, mul_one, laguerreMeasure_real_univ hα] at hmass
  rw [laguerreMeasure_def]
  refine isOrthogonalityMeasure_withDensity (hmass ▸ Gamma_pos_of_pos (by linarith))
    fun k ↦ ?_
  have h := integrable_laguerreMeasure_iff.mp
    (integrable_pow_laguerreMeasure (α := α) (k := k)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).abs
  simpa [abs_pow, mul_comm] using h

/-- For `-1 < α` the generalized Laguerre polynomials `Lₙ^{(α)}` are an orthogonal system for the
Laguerre measure. -/
theorem isOrthogonal_laguerre (hα : -1 < α) : IsOrthogonal (laguerreMeasure α) (laguerre α) where
  natDegree_eq := natDegree_laguerre α
  ne_zero n h := coeff_laguerre_self_ne_zero α n (by rw [h, coeff_zero])
  pairing_eq_zero m n hmn := by
    rw [pairing_def, integral_laguerre_mul_laguerre_laguerreMeasure hα, ite_eq_right hmn]

/-- For `-1 < α` the squared norm of `Lₙ^{(α)}` for the Laguerre measure is
`Γ(n + α + 1) / n!`. -/
theorem normSq_laguerre (hα : -1 < α) (n : ℕ) :
    normSq (laguerreMeasure α) (laguerre α) n = Gamma (n + α + 1) / n ! := by
  rw [normSq_def, pairing_def, integral_laguerre_mul_laguerre_laguerreMeasure hα, ite_eq_left rfl]

end TauCeti.OrthogonalPolynomials
