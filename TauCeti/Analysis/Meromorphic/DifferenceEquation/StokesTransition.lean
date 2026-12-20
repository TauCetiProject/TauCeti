/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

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

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
  {q c d e : ℂˣ} {F G H : ℂ → Matrix ι ι ℂ}

/-- The transition from one choice of gauge to another. -/
noncomputable def stokesTransition (F G : ℂ → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  (F z)⁻¹ * G z

/-- Evaluate the transition matrix at a point. -/
theorem stokesTransition_apply (F G : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    stokesTransition F G z = (F z)⁻¹ * G z := by
  unfold stokesTransition
  rfl

namespace HasSlopePoleBound

/-- The transition between two pole-bounded gauges is block upper unitriangular on the overlap. -/
theorem stokesTransition_blockUnitriangular (hF : HasSlopePoleBound q μ c F)
    (hG : HasSlopePoleBound q μ d G) {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :
    (stokesTransition F G z).BlockUnitriangular μ :=
  (hF.inv.blockUnitriangular hz.1).mul (hG.blockUnitriangular hz.2)

/-- The entries of a transition are holomorphic wherever both gauges are defined. -/
theorem stokesTransition_analyticOnNhd (hq : ‖(q : ℂ)‖ < 1)
    (hF : HasSlopePoleBound q μ c F) (hG : HasSlopePoleBound q μ d G) (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦ (stokesTransition F G z) i j)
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
    stokesTransition F G ((q : ℂ) * z) * B = B * (stokesTransition F G z) := by
  have hqz := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hz
  exact Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul hf hg
    (hF.blockUnitriangular hz).isUnit_det (hF.blockUnitriangular hqz).isUnit_det

/-- The transitions satisfy the cocycle identity as functions on every triple overlap. -/
theorem stokesTransition_cocycle (hG : HasSlopePoleBound q μ d G)
    (F H : ℂ → Matrix ι ι ℂ) (c e : ℂˣ) :
    Set.EqOn (fun z ↦ stokesTransition F G z * stokesTransition G H z)
      (stokesTransition F H)
      (admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ) ∩
        admissibleDomain (q : ℂ) (e : ℂ)) := by
  intro z hz
  simp only [stokesTransition_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right _ _ (hG.blockUnitriangular hz.1.2).isUnit_det]

end HasSlopePoleBound

end TauCeti
