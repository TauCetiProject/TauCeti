/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# The Fubini–Study form is the Levi form of `log ‖z‖²`

On a complex inner product space, away from the origin, the Levi form of `log ‖z‖²` is
`(‖z‖² ⟪v, w⟫ - ⟪v, z⟫ ⟪z, w⟫) / ‖z‖⁴`, which is `π` times the homogeneous Fubini–Study Hermitian
form `TauCeti.fubiniStudyHermitian`. In other words `log ‖z‖² / π` is a potential of that form, the
statement `ω_FS = (i / 2π) ∂∂bar log ‖z‖²` for the Fubini–Study form normalized to have area `1`
on a projective line.

## Main results

* `TauCeti.leviForm_log_norm_sq_apply`: the Levi form of `log ‖z‖²`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §15.
-/

public section

open Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Levi form of `log ‖z‖²`** at a point `z ≠ 0` of a complex inner product space is `π` times
the homogeneous Fubini–Study Hermitian form at `z`. -/
theorem leviForm_log_norm_sq_apply {z : E} (hz : z ≠ 0) (v w : E) :
    leviForm (fun y ↦ Real.log (‖y‖ ^ 2)) z v w =
      (Real.pi : ℂ) * fubiniStudyHermitian ℂ z v w := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by simpa using hz
  have hn' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h2 : iteratedDeriv 2 Real.log (‖z‖ ^ 2) = -((‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
  have h := leviForm_scalar_comp_apply (f := fun y : E ↦ ‖y‖ ^ 2) (x := z)
    (Real.contDiffAt_log.2 hn) (contDiff_norm_sq ℂ).contDiffAt v w
  simp only [Function.comp_def] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h, Real.deriv_log, h2, leviForm_norm_sq, fubiniStudyHermitian_apply]
  simp [extendRCLike_fderiv_norm_sq, inner_conj_symm, map_ofNat]
  field_simp
  ring

end TauCeti
