/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Grassmannian.Plucker
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The Kähler form of the complex Grassmannian

The Plücker embedding pulls the Fubini–Study form back to a Kähler form on the complex
Grassmannian with its graph atlas. Positivity follows from injectivity of the Plücker
differential. The target coordinates are numbered by an equivalence with a finite
initial segment to use the standard projective atlas.
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.finiteGrassmannian

variable {r N m : ℕ}

/-- The pullback of the Fubini–Study form along the Plücker embedding of the complex
Grassmannian, with its Plücker coordinates numbered by `d`. -/
noncomputable def _root_.Equiv.pluckerKahlerForm (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    SmoothTwoForm 𝓘(ℝ, Fin r → Fin (N - r) → ℂ) (finiteGrassmannian ℂ r N) :=
  SmoothForm.mpullback (Projectivization.reindex ℂ d ∘ pluckerMap)
    (d.contMDiff_reindex_pluckerMap_real ∞)
    (ComplexProjectiveSpace.projectivizationFubiniStudyForm m)

/-- The Plücker form is the pullback of the Fubini–Study form. -/
theorem _root_.Equiv.pluckerKahlerForm_def (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    d.pluckerKahlerForm = SmoothForm.mpullback (Projectivization.reindex ℂ d ∘ pluckerMap)
      (d.contMDiff_reindex_pluckerMap_real ∞)
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm m) :=
  (rfl)

/-- The Plücker form is Kähler for the complex structure of the graph atlas. -/
theorem _root_.Equiv.isKahler_pluckerKahlerForm (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    (d.pluckerKahlerForm).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin r → Fin (N - r) → ℂ)
        (finiteGrassmannian ℂ r N)) := by
  rw [d.pluckerKahlerForm_def]
  have h := (d.isSmoothEmbedding_reindex_pluckerMap (𝕜 := ℂ) ∞).isImmersion
  have hd := h.contMDiff.mdifferentiable (by simp)
  refine (ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm m)
    |>.mpullback_ofComplexManifold (d.contMDiff_reindex_pluckerMap_real ∞) hd fun V ↦ ?_
  have hinj := TauCeti.injective_mfderiv_restrictScalars ℝ (h.mfderiv_injective (by simp) V)
  rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hinj

end TauCeti.finiteGrassmannian
