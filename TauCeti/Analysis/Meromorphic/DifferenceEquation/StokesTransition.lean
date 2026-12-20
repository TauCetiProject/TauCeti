/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Stokes transitions on overlaps of admissible domains

Given two pole-bounded gauges from a common model to the same system, the transition
`F⁻¹ * G` is holomorphic, block upper unitriangular and horizontal for the model.
On a triple overlap the transitions satisfy the cocycle identity. These statements
take the gauges as inputs and do not require a choice of summation procedure.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), after Corollary 3.4.
-/

public section

namespace TauCeti.HasSlopePoleBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
  {q c d : ℂˣ} {F G : ℂ → Matrix ι ι ℂ}

/-- The transition between two pole-bounded gauges is block upper unitriangular on the overlap. -/
theorem stokesTransition_blockUnitriangular (hF : HasSlopePoleBound q μ c F)
    (hG : HasSlopePoleBound q μ d G) {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :
    ((F z)⁻¹ * G z).BlockUnitriangular μ :=
  (hF.inv.blockUnitriangular hz.1).mul (hG.blockUnitriangular hz.2)

/-- The entries of a transition are holomorphic wherever both gauges are defined. -/
theorem stokesTransition_analyticOnNhd (hq : ‖(q : ℂ)‖ < 1)
    (hF : HasSlopePoleBound q μ c F) (hG : HasSlopePoleBound q μ d G) (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦ ((F z)⁻¹ * G z) i j)
      (admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) := by
  intro z hz
  exact AnalyticAt.matrix_mul_apply
    (fun a b ↦ hF.inv.analyticOnNhd hq a b z hz.1)
    (fun a b ↦ hG.analyticOnNhd hq a b z hz.2) i j

/-- Two gauges from `B` to `A` give a horizontal transition for `B` wherever the first
gauge is invertible at the point and its shift. -/
theorem stokesTransition_gauge_eq (hF : HasSlopePoleBound q μ c F) {A B : Matrix ι ι ℂ}
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hf : F ((q : ℂ) * z) * B = A * F z) (hg : G ((q : ℂ) * z) * B = A * G z) :
    ((F ((q : ℂ) * z))⁻¹ * G ((q : ℂ) * z)) * B = B * ((F z)⁻¹ * G z) := by
  have hqz := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hz
  have hinv := congrArg (fun M ↦ (F ((q : ℂ) * z))⁻¹ * M * (F z)⁻¹) hf
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ (hF.blockUnitriangular hqz).isUnit_det,
    Matrix.mul_assoc _ (A * F z), Matrix.mul_nonsing_inv_cancel_right _ _
      (hF.blockUnitriangular hz).isUnit_det] at hinv
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← hinv, Matrix.mul_assoc]

/-- On a triple overlap the middle gauge cancels in the product of transitions.
Only the middle gauge needs a pole bound. -/
theorem stokesTransition_cocycle (hG : HasSlopePoleBound q μ d G)
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (d : ℂ)) (F H : ℂ → Matrix ι ι ℂ) :
    ((F z)⁻¹ * G z) * ((G z)⁻¹ * H z) = (F z)⁻¹ * H z := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
    (hG.blockUnitriangular hz).isUnit_det]

end TauCeti.HasSlopePoleBound
