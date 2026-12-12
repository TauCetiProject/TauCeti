/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality

/-!
# The Jacobi polynomials as an orthogonal system

For `-1 < α` and `-1 < β` the Jacobi measure `(1 - x) ^ α (1 + x) ^ β dx` on `(-1, 1)` is an
orthogonality measure, and the Jacobi polynomials `Pₙ^{(α,β)}` are an orthogonal system for it
with squared norms `Polynomial.jacobiNormSq α β n` (DLMF 18.2.1 with Table 18.3.1). This places
them in the general theory of `TauCeti.OrthogonalPolynomials`: for instance the
Christoffel–Darboux identity `TauCeti.OrthogonalPolynomials.cdKernel_eq` applies to them.

## Main results

* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure`: the Jacobi measure is
  an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.isOrthogonal_jacobi`: the Jacobi polynomials are an orthogonal
  system for it.
* `TauCeti.OrthogonalPolynomials.normSq_jacobi`: their squared norms are
  `Polynomial.jacobiNormSq α β n`.

## References

* *NIST Digital Library of Mathematical Functions*, 18.2.1 and Table 18.3.1.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti.OrthogonalPolynomials

variable {α β : ℝ}

/-- For `-1 < α` and `-1 < β` the Jacobi measure `(1 - x) ^ α (1 + x) ^ β dx` on `(-1, 1)` is an
orthogonality measure. -/
theorem isOrthogonalityMeasure_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalityMeasure (jacobiMeasure α β) := by
  have hmass := integral_jacobiMeasure (α := α) (β := β) fun _ ↦ (1 : ℝ)
  simp only [integral_const, smul_eq_mul, mul_one, jacobiMeasure_real_univ hα hβ,
    ← jacobiNormSq_zero] at hmass
  rw [jacobiMeasure_def]
  refine isOrthogonalityMeasure_withDensity (hmass ▸ jacobiNormSq_pos hα hβ 0) fun k ↦ ?_
  have h := integrable_jacobiMeasure_iff.mp (integrable_eval_jacobiMeasure hα hβ (X ^ k)).abs
  simpa [abs_pow, mul_comm] using h

/-- For `-1 < α` and `-1 < β` the Jacobi polynomials `Pₙ^{(α,β)}` are an orthogonal system for the
Jacobi measure. -/
theorem isOrthogonal_jacobi (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonal (jacobiMeasure α β) (jacobi α β) where
  natDegree_eq n :=
    natDegree_jacobi α β n (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  ne_zero n h :=
    coeff_jacobi_self_ne_zero (α := α) (β := β)
      (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
      (by rw [h, coeff_zero])
  pairing_eq_zero m n hmn := by
    rw [pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_right hmn]

/-- For `-1 < α` and `-1 < β` the squared norm of `Pₙ^{(α,β)}` for the Jacobi measure is
`Polynomial.jacobiNormSq α β n`. -/
theorem normSq_jacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normSq (jacobiMeasure α β) (jacobi α β) n = jacobiNormSq α β n := by
  rw [normSq_def, pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_left rfl]

end TauCeti.OrthogonalPolynomials
