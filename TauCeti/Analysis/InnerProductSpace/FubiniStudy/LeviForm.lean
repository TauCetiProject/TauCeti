/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Basic
import TauCeti.Analysis.Complex.LogOneAddNormSq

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
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- This is the case `C = 0` of the Levi form of `log (‖z‖² + C)`.
  have h := leviForm_log_norm_sq_add_apply (C := 0) (x := z) (by simpa using hz) v w
  simp only [add_zero, ofReal_zero] at h
  rw [h, fubiniStudyHermitian_apply]
  simp only [coe_algebraMap, ofReal_mul, ofReal_pow]
  field_simp

end TauCeti
