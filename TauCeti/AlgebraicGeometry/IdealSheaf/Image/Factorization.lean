/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct

import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Factoring through an image ideal

The image ideal is the least ideal sheaf through which a morphism to the structure sheaf
factors. In particular, the image of a morphism out of a coproduct is the sum of the images
of its components.

The vanishing criterion is adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve)
(Apache-2.0), `AlgebraicGeometry/IdealSheaf/Image/Basic.lean`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ X.Modules)

/-- A morphism to the structure sheaf factors through an ideal exactly when its image lies
in that ideal. -/
theorem imageIdealSheaf_le_iff (I : X.IdealSheafData) :
    φ.imageIdealSheaf ≤ I ↔ ∃ ψ : M ⟶ I.sheaf, ψ ≫ I.sheafιUnit = φ := by
  constructor
  · intro h
    let ψ := I.sheafLift φ fun U s ↦
      Scheme.IdealSheafData.sections_mono h U (φ.app_mem_imageIdealSheaf_sections U s)
    exact ⟨ψ, by
      rw [Scheme.IdealSheafData.sheafιUnit_def]
      exact I.sheafLift_ι _ _⟩
  · rintro ⟨ψ, hψ⟩
    exact φ.imageIdealSheaf_le_of_factor I ψ (by
      simpa only [Scheme.IdealSheafData.sheafιUnit_def] using hψ)

/-- Only the zero morphism has zero image ideal. -/
@[simp]
theorem imageIdealSheaf_eq_bot_iff : φ.imageIdealSheaf = ⊥ ↔ φ = 0 := by
  constructor
  · intro h
    ext U s
    have hs := φ.app_mem_imageIdealSheaf_sections U s
    rw [h, Scheme.IdealSheafData.sections_bot] at hs
    exact (Ideal.mem_bot (R := Γ(X, U))).mp hs
  · rintro rfl
    ext U r
    rw [imageIdealSheaf_ideal, mem_imageIdeal, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      Ideal.mem_bot]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, hr.symm⟩⟩

/-- The image of a map out of a coproduct is the sum of its component images. -/
theorem imageIdealSheaf_eq_iSup_of_isColimit {ι : Type v} {F : ι → X.Modules}
    [∀ i, (F i).IsQuasicoherent] {ιF : ∀ i, F i ⟶ M}
    (h : IsColimit (Cofan.mk M ιF)) :
    φ.imageIdealSheaf = ⨆ i, (ιF i ≫ φ).imageIdealSheaf := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · let J := ⨆ i, (ιF i ≫ φ).imageIdealSheaf
    have hfactor (i : ι) : ∃ ψ : F i ⟶ J.sheaf, ψ ≫ J.sheafιUnit = ιF i ≫ φ :=
      ((ιF i ≫ φ).imageIdealSheaf_le_iff J).mp (le_iSup (fun j ↦ (ιF j ≫ φ).imageIdealSheaf) i)
    choose ψ hψ using hfactor
    refine (φ.imageIdealSheaf_le_iff J).mpr ⟨Cofan.IsColimit.desc h ψ, ?_⟩
    apply Cofan.IsColimit.hom_ext h
    intro i
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ J.sheafιUnit) (Cofan.IsColimit.fac h ψ i)).trans (hψ i))
  · exact (ιF i ≫ φ).imageIdealSheaf_le_of_factor _ (ιF i ≫ φ.toImageIdealSheaf)
      ((Category.assoc _ _ _).trans (congrArg (ιF i ≫ ·) φ.toImageIdealSheaf_ι))

/-- The image ideal of a surjection onto the structure sheaf is the unit ideal. -/
@[simp]
theorem imageIdealSheaf_eq_top_of_epi [Epi φ] : φ.imageIdealSheaf = ⊤ := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, eq_top_iff]
  intro s _
  rw [imageIdealSheaf_ideal, mem_imageIdeal]
  exact φ.app_surjective_of_epi_of_isAffineOpen U U.property s

end AlgebraicGeometry.Scheme.Modules.Hom
