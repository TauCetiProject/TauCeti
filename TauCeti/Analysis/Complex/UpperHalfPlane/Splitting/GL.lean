/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The decomposition of `GL(2, ℝ)^+` along the upper half-plane

Every real `2 × 2` matrix `g` of positive determinant is a product `s(g • i) · t · r_θ` of the
standard section `s = UpperHalfPlane.toSL2R` of `g ↦ g • i`, a positive scalar `t` and a rotation
`r_θ = (cos θ, sin θ; -sin θ, cos θ)`. For `SL(2, ℝ)`, where `t = 1`, the corresponding
homeomorphism is `UpperHalfPlane.toSL2RMulHomeomorph`.

## Main results

* `UpperHalfPlane.exists_toSL2R_mul_scalar_mul_rotation_eq`: the decomposition.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace UpperHalfPlane

/-- **`GL(2, ℝ)^+ = s(ℍ) · ℝ_{>0} · SO(2)`**: a real matrix `g` of positive determinant is
`toSL2R (g • i)` times a positive scalar times a rotation. -/
theorem exists_toSL2R_mul_scalar_mul_rotation_eq {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    ∃ t : ℝˣ, 0 < (t : ℝ) ∧ ∃ θ : ℝ,
      mapGL ℝ (g • UpperHalfPlane.I).toSL2R * GeneralLinearGroup.scalar (Fin 2) t *
        mapGL ℝ (rotation θ) = g := by
  set s : GL (Fin 2) ℝ := mapGL ℝ (g • UpperHalfPlane.I).toSL2R with hs
  have hsI : s • UpperHalfPlane.I = g • UpperHalfPlane.I :=
    (mapGL_smul _ _).trans (toSL2R_smul_I _)
  have hdet : 0 < (s⁻¹ * g).det.val := by simpa [hs] using hg
  have hI : (s⁻¹ * g) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, hsI]
  obtain ⟨r, hr, θ, h⟩ := (TauCeti.UpperLowerHalfPlane.smul_I_eq_I_iff_exists_rotation _).mp
    ((TauCeti.UpperLowerHalfPlane.gl_smul_I_eq_I_iff_smul_I_eq_I_of_det_pos hdet).mp hI)
  -- A negative factor is absorbed by a half turn.
  obtain ⟨t, ht, θ', h'⟩ : ∃ t : ℝ, 0 < t ∧ ∃ θ' : ℝ,
      ((s⁻¹ * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        t • (rotation θ' : Matrix (Fin 2) (Fin 2) ℝ) := by
    rcases hr.lt_or_gt with hr | hr
    · refine ⟨-r, neg_pos.mpr hr, θ + Real.pi, h.trans ?_⟩
      simp [coe_rotation, Real.cos_add_pi, Real.sin_add_pi]
    · exact ⟨r, hr, θ, h⟩
  refine ⟨Units.mk0 t ht.ne', ht, θ', ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  rw [GeneralLinearGroup.coe_scalar_mul, h', Units.val_mk0, mapGL_coe_matrix]
  simp

end UpperHalfPlane
