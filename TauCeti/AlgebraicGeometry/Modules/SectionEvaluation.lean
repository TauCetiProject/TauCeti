/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-!
# Evaluation of families of global sections

A family `s : ι → Γ(M, ⊤)` of global sections of a scheme module `M` determines the morphism
`Scheme.Modules.sectionEvaluation M s` from the free module with one generator for each index,
sending the `i`-th generator to `s i`. Every morphism out of a free module is the evaluation of
the global sections given by its generators. The free module and its tensor products with
quasicoherent modules are quasicoherent.

Pulling back the morphism `𝒪_X ⟶ M` of a global section along a scheme morphism gives the
morphism of the pulled-back section (`Scheme.Modules.unitHomEquivTop_symm_pullbackSections`).

## References

* The pullback comparison of global sections is adapted from
  `QPainleve/AlgebraicGeometry/Modules/Pullback/Sections.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) {ι : Type u}

/-- A free module on a scheme is quasicoherent. -/
instance isQuasicoherent_free :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules).IsQuasicoherent :=
  isQuasicoherent_sigma fun _ : ι ↦ 𝟙_ X.Modules

/-- The tensor product of a free module with a quasicoherent module is quasicoherent. This
specializes `Scheme.Modules.isQuasicoherent_tensorObj`, whose scheme instance search cannot
recover from the free module of the underlying sheaf category. -/
instance isQuasicoherent_free_tensorObj (N : X.Modules) [N.IsQuasicoherent] :
    (tensorObj (C := X.Modules) (SheafOfModules.free (R := X.ringCatSheaf) ι) N).IsQuasicoherent :=
  isQuasicoherent_tensorObj X _ _

/-- `unitHomEquivTop` is Mathlib's `unitHomEquiv` followed by `sectionsEquivTop`. -/
private lemma unitHomEquivTop_eq_sectionsEquivTop
    (f : SheafOfModules.unit X.ringCatSheaf ⟶ M) :
    M.unitHomEquivTop f = M.sectionsEquivTop (M.unitHomEquiv f) :=
  (unitHomEquivTop_apply M f).trans
    ((sectionsEquivTop_apply M _).trans (SheafOfModules.unitHomEquiv_apply_coe M f _)).symm

/-- Evaluation of a family of global sections, as the morphism from the free module that sends
the `i`-th generator to `s i`. -/
def sectionEvaluation (s : ι → Γ(M, ⊤)) :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) ⟶ M :=
  M.freeHomEquiv.symm fun i ↦ M.sectionsEquivTop.symm (s i)

/-- The `i`-th generator of the free module evaluates to the section `s i`. -/
@[simp, reassoc]
lemma ιFree_sectionEvaluation (s : ι → Γ(M, ⊤)) (i : ι) :
    SheafOfModules.ιFree i ≫ M.sectionEvaluation s = M.unitHomEquivTop.symm (s i) := by
  apply M.unitHomEquivTop.eq_symm_apply.mpr
  have h :=
    (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M.sectionEvaluation s) i).symm.trans
    (congrArg M.unitHomEquiv.symm
      (congrFun (M.freeHomEquiv.apply_symm_apply fun i ↦ M.sectionsEquivTop.symm (s i)) i))
  exact (unitHomEquivTop_eq_sectionsEquivTop M _).trans
    ((congrArg M.sectionsEquivTop (M.unitHomEquiv.eq_symm_apply.mp h)).trans
      (M.sectionsEquivTop.apply_symm_apply (s i)))

/-- Every morphism out of a free module is the evaluation of the global sections given by its
generators. -/
lemma sectionEvaluation_unitHomEquivTop
    (φ : (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) ⟶ M) :
    M.sectionEvaluation (fun i ↦ M.unitHomEquivTop (SheafOfModules.ιFree i ≫ φ)) = φ := by
  refine (congrArg M.freeHomEquiv.symm (funext fun i ↦ ?_)).trans
    (M.freeHomEquiv.symm_apply_apply φ)
  exact (congrArg M.sectionsEquivTop.symm (unitHomEquivTop_eq_sectionsEquivTop M _)).trans
    ((M.sectionsEquivTop.symm_apply_apply _).trans
      (M.unitHomEquiv.symm_apply_eq.mp
        (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply φ i)).symm)

/-- The morphism `𝒪_Y ⟶ f^* M` of a pulled-back global section is the pullback of the morphism
`𝒪_X ⟶ M` of the section, under the identification `f^* 𝒪_X ≅ 𝒪_Y`. -/
lemma unitHomEquivTop_symm_pullbackSections (f : Y ⟶ X) (s : Γ(M, ⊤)) :
    ((pullback f).obj M).unitHomEquivTop.symm (f.pullbackSections M ⊤ s) =
      (pullbackObjUnitIso f).inv ≫ (pullback f).map (M.unitHomEquivTop.symm s) := by
  apply ((pullback f).obj M).unitHomEquivTop.symm_apply_eq.mpr
  -- Evaluate both sides at `1`, which pulls back to `1`.
  have h := (congrArg (((pullback f).map (M.unitHomEquivTop.symm s)).app (f ⁻¹ᵁ ⊤) ·)
    f.pullbackObjUnitIso_inv_app_one).trans
    (f.pullbackSections_naturality (𝟙_ X.Modules) ⊤ (M.unitHomEquivTop.symm s) (1 : Γ(X, ⊤)))
  exact ((unitHomEquivTop_apply _ _).trans (h.trans
    (congrArg (f.pullbackSections M ⊤) ((unitHomEquivTop_apply M _).symm.trans
      (M.unitHomEquivTop.apply_symm_apply s))))).symm

end AlgebraicGeometry.Scheme.Modules
