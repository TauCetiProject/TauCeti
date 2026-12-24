/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic

/-!
# Fubini–Study form comparison on the projectivization model

The standard affine projective manifold and the sphere-quotient model of complex projective space
are biholomorphic. This file records the pullback and closed-form consequences of the existing
transported Fubini–Study form, so later projective-coordinate constructions can use the same
normalization.
-/

public noncomputable section

open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- Pulling the transported form back to the sphere-quotient model recovers the normalized
Fubini–Study form. -/
@[simp]
theorem mpullback_homeomorphProjectivization_projectivizationFubiniStudyForm :
    SmoothForm.mpullback (homeomorphProjectivization n)
      (contMDiff_homeomorphProjectivization_real n ∞)
      (projectivizationFubiniStudyForm (n := n)) = fubiniStudyForm n := by
  rw [projectivizationFubiniStudyForm_def]
  have h := SmoothForm.mpullback_mpullback_of_comp_eq
    (contMDiff_homeomorphProjectivization_real n ∞)
    (contMDiff_homeomorphProjectivization_symm_real n ∞)
    contMDiff_id contMDiff_id (by simp) (fubiniStudyForm n)
  simpa using h

/-- In every homogeneous affine chart, the transported form has the same pullback as the
corresponding affine chart of the sphere-quotient model. -/
theorem mpullback_affineChart_symm_projectivizationFubiniStudyForm (k : Fin (n + 1)) :
    SmoothForm.mpullback (Projectivization.affineChart (K := ℂ) k).symm
        (by
          simpa only [modelWithCornersSelf_restrictScalars] using
            (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) k ∞).restrictScalars ℝ)
        (projectivizationFubiniStudyForm (n := n)) =
      SmoothForm.mpullback (affineParam k) (contMDiff_affineParam_real k ∞)
        (fubiniStudyForm n) := by
  have hchart : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (Projectivization.affineChart (K := ℂ) k).symm := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) k ∞).restrictScalars ℝ
  have hcomp : (homeomorphProjectivization n).symm ∘
      (Projectivization.affineChart (K := ℂ) k).symm =
      affineParam k := by
    funext z
    rw [Function.comp_apply, ← homeomorphProjectivization_affineParam,
      (homeomorphProjectivization n).symm_apply_apply]
  rw [projectivizationFubiniStudyForm_def]
  have h := SmoothForm.mpullback_mpullback_of_comp_eq hchart
    (contMDiff_homeomorphProjectivization_symm_real n ∞)
    (contMDiff_affineParam_real k ∞) (contMDiff_id) hcomp (fubiniStudyForm n)
  simpa using h

/-- The transported Fubini–Study form is closed on the projectivization model. -/
theorem mextDeriv_projectivizationFubiniStudyForm :
    mextDeriv (projectivizationFubiniStudyForm (n := n)).val = 0 := by
  rw [projectivizationFubiniStudyForm_def]
  apply (SmoothForm.isClosed_def _).mp
  exact SmoothForm.IsClosed.mpullback
    ((SmoothForm.isClosed_def (fubiniStudyForm n)).mpr
      (by exact mextDeriv_fubiniStudyForm n))
    (homeomorphProjectivization n).symm
    (contMDiff_homeomorphProjectivization_symm_real n ∞)

/-- The transported Fubini–Study form packaged as a closed de Rham form. -/
def projectivizationFubiniStudyClosedForm :
    closedForms 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) 2 :=
  ⟨projectivizationFubiniStudyForm (n := n),
    (mem_closedForms _ _).2 (mextDeriv_projectivizationFubiniStudyForm (n := n))⟩

@[simp]
theorem coe_projectivizationFubiniStudyClosedForm :
    (projectivizationFubiniStudyClosedForm (n := n) :
      SmoothForm 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) ℝ 2) =
      projectivizationFubiniStudyForm (n := n) := by
  rfl

end TauCeti.ComplexProjectiveSpace
