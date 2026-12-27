/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation

/-!
# Pullback of the evaluation of a family of global sections

A family `s : ι → Γ(M, ⊤)` of global sections of an `𝒪_Y`-module `M` defines a morphism
`𝒪_Y^{(ι)} ⟶ M`, the evaluation of `s`. For `f : X ⟶ Y`, its pullback is the evaluation of the
pulled-back family, under `f^* 𝒪_Y^{(ι)} ≅ 𝒪_X^{(ι)}`
(`AlgebraicGeometry.Scheme.Modules.pullback_map_sectionEvaluation`). In particular, sections freely
generating `M` pull back to sections freely generating `f^* M`
(`AlgebraicGeometry.Scheme.Modules.isIso_sectionEvaluation_pullbackSections`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) {ι : Type u}

/-- The pullback along `f` of the evaluation of a family `s` of global sections of `M` is the
evaluation of the family of pulled-back sections of `f^* M`, under `f^* 𝒪_Y^{(ι)} ≅ 𝒪_X^{(ι)}`. -/
theorem pullback_map_sectionEvaluation (s : ι → Γ(M, ⊤)) :
    (pullback f).map (M.sectionEvaluation s) =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι).hom ≫
        ((pullback f).obj M).sectionEvaluation fun i ↦ f.pullbackSections M ⊤ (s i) := by
  refine (Iso.inv_comp_eq (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι)).mp ?_
  rw [← sectionEvaluation_unitHomEquivTop ((pullback f).obj M)
    ((SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι).inv ≫
      (pullback f).map (M.sectionEvaluation s))]
  congr 1
  funext i
  refine (Equiv.eq_symm_apply _).mp ?_
  rw [unitHomEquivTop_symm_pullbackSections, ← ιFree_sectionEvaluation]
  -- Composites with Mathlib's `ιFree` and `pullbackObjFreeIso` are not reducibly composites in
  -- `X.Modules`, so the generator rule enters by `Eq.trans`.
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (ιFree_pullbackObjFreeIso_inv f i)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)))

variable {M} in
/-- If a family of global sections freely generates `M`, that is if its evaluation
`𝒪_Y^{(ι)} ⟶ M` is an isomorphism, then the family of pulled-back sections freely generates
`f^* M`. -/
theorem isIso_sectionEvaluation_pullbackSections {s : ι → Γ(M, ⊤)}
    (hs : IsIso (M.sectionEvaluation s)) :
    IsIso (((pullback f).obj M).sectionEvaluation fun i ↦ f.pullbackSections M ⊤ (s i)) := by
  -- `SheafOfModules.free` and Mathlib's `pullbackObjFreeIso` live in `SheafOfModules`, so the
  -- category `X.Modules` of the functor `pullback f` has to be supplied by its explicit form.
  have : IsIso ((pullback f).map (M.sectionEvaluation s)) :=
    @Functor.map_isIso _ _ _ _ _ _ (pullback f) _ hs
  rw [← (Iso.inv_comp_eq _).mpr (pullback_map_sectionEvaluation f M s)]
  exact IsIso.comp_isIso' (Iso.isIso_inv _) this

end AlgebraicGeometry.Scheme.Modules
