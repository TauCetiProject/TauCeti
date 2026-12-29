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
noncomputable def pluckerKahlerForm (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    SmoothTwoForm 𝓘(ℝ, Fin r → Fin (N - r) → ℂ) (finiteGrassmannian ℂ r N) :=
  SmoothForm.mpullback (Projectivization.reindex ℂ d ∘ pluckerMap)
    (contMDiff_reindex_pluckerMap_real d)
    (ComplexProjectiveSpace.projectivizationFubiniStudyForm m)

/-- The Plücker form is the pullback of the Fubini–Study form. -/
theorem pluckerKahlerForm_def (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    pluckerKahlerForm d = SmoothForm.mpullback (Projectivization.reindex ℂ d ∘ pluckerMap)
      (contMDiff_reindex_pluckerMap_real d)
      (ComplexProjectiveSpace.projectivizationFubiniStudyForm m) :=
  (rfl)

/-- The Plücker form is Kähler for the complex structure of the graph atlas. -/
theorem isKahler_pluckerKahlerForm (d : Set.powersetCard (Fin N) r ≃ Fin (m + 1)) :
    (pluckerKahlerForm d).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin r → Fin (N - r) → ℂ)
        (finiteGrassmannian ℂ r N)) := by
  rw [pluckerKahlerForm_def]
  have h := (isSmoothEmbedding_reindex_pluckerMap (𝕜 := ℂ) d
    (n := ∞) (by simp)).isImmersion
  have hd := h.contMDiff.mdifferentiable (by simp)
  refine (ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm m)
    |>.mpullback_ofComplexManifold (contMDiff_reindex_pluckerMap_real d) hd fun V ↦ ?_
  have hdiff : MDifferentiableAt 𝓘(ℂ, Fin r → Fin (N - r) → ℂ) 𝓘(ℂ, Fin m → ℂ)
      (Projectivization.reindex ℂ d ∘ pluckerMap) V := hd V
  intro u v huv
  exact h.mfderiv_injective (by simp) V
    ((hdiff.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ u).symm.trans
      (huv.trans (hdiff.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v)))

end TauCeti.finiteGrassmannian
