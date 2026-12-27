/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# Pullback of free sheaves of modules on sections

Let `φ : S ⟶ F_* R` be a morphism of sheaves of rings along a final continuous functor `F` of
sites, for instance a morphism of ringed spaces. Mathlib's `SheafOfModules.pullbackObjFreeIso`
identifies the pullback `φ^* (free I)` of the free sheaf of modules on `I` with `free I`. This file
computes this isomorphism on the images `f^♯ t` of sections `t` of `free I` under the unit of the
pullback--pushforward adjunction: it sends `f^♯ (c • freeSection i)` to `φ c • freeSection i`, so
the pullback of a basis section is the basis section, and, for finite `I` and commutative rings,
the coordinates of `f^♯ t` in `TauCeti.SheafOfModules.freeBasis` are the images under `φ` of the
coordinates of `t`. For `I = PUnit` this says that the pullback acts on the coordinate of a section
of the free rank-one sheaf through `φ`.

For a not necessarily final functor `F`, the pullback of the free sheaf of modules on the presheaf
represented by an object `U` is the free sheaf of modules on the presheaf represented by `F U`: both
classify the sections over `F U`.

## Main declarations

* `SheafOfModules.pullbackFreeYonedaIso`: the pullback of the free sheaf on a representable `U` is
  the free sheaf on `F U`, characterized by
  `SheafOfModules.freeYonedaEquiv_homEquiv_pullbackFreeYonedaIso_hom_comp`;
* `SheafOfModules.pullbackObjFreeIso_hom_val_app_unit_app_ιFree`: `f^♯ (c • freeSection i)` goes
  to `φ c • freeSection i`;
* `SheafOfModules.pullbackObjFreeIso_hom_val_app_unit_app_freeSection`: the pullback of a basis
  section is the basis section;
* `TauCeti.SheafOfModules.freeBasis_repr_pullbackObjFreeIso_hom_val_app_unit_app`: the
  coordinates of `f^♯ t` are the images under `φ` of those of `t`.
-/

public section

open CategoryTheory Opposite

universe u u₁ u₂

noncomputable section

namespace SheafOfModules

section Yoneda

variable {C : Type u₁} [Category.{u} C] {D : Type u₂} [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(pushforward.{u} φ).IsRightAdjoint]
  [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Morphisms out of the pullback of the free sheaf on `U` are sections over `F U`. -/
private def pullbackFreeYonedaCorepresentableBy (U : C) :
    (evaluation R (op (F.obj U)) ⋙ CategoryTheory.forget _).CorepresentableBy
      ((pullback φ).obj ((freeYonedaFunctor S).obj U)) where
  homEquiv {N} := ((pullbackPushforwardAdjunction φ).homEquiv _ N).trans
    (freeYonedaEquiv S U ((pushforward φ).obj N))
  homEquiv_comp g m :=
    (congrArg (freeYonedaEquiv S U _) (Adjunction.homEquiv_naturality_right _ m g)).trans
      (freeYonedaEquiv_comp S _ ((pushforward φ).map g))

/-- The pullback of the free sheaf of modules on the presheaf represented by `U` is the free sheaf
of modules on the presheaf represented by `F U`. -/
def pullbackFreeYonedaIso (U : C) :
    (pullback φ).obj ((freeYonedaFunctor S).obj U) ≅ (freeYonedaFunctor R).obj (F.obj U) :=
  (pullbackFreeYonedaCorepresentableBy φ U).uniqueUpToIso (freeYonedaCorepresentableBy R (F.obj U))

/-- Composition with `pullbackFreeYonedaIso φ U` does not change the classified section over `F U`:
the morphisms `g` and `φ^* (free (y U)) ≅ free (y (F U)) ⟶ N` correspond to the same section. -/
@[simp]
lemma freeYonedaEquiv_homEquiv_pullbackFreeYonedaIso_hom_comp (U : C) {N : SheafOfModules.{u} R}
    (g : (freeYonedaFunctor R).obj (F.obj U) ⟶ N) :
    freeYonedaEquiv S U ((pushforward φ).obj N) ((pullbackPushforwardAdjunction φ).homEquiv _ N
      ((pullbackFreeYonedaIso φ U).hom ≫ g)) = freeYonedaEquiv R (F.obj U) N g := by
  let e := pullbackFreeYonedaCorepresentableBy φ U
  let e' := freeYonedaCorepresentableBy R (F.obj U)
  have h : e.homEquiv ((e.uniqueUpToIso e').hom ≫ g) = e'.homEquiv g := by
    rw [e.homEquiv_comp, e.homEquiv_uniqueUpToIso_hom, ← e'.homEquiv_comp, Category.id_comp]
  exact h.trans (congrFun (congrArg _ (freeYonedaCorepresentableBy_homEquiv R _ N)) g)

/-- Composition with the inverse of `pullbackFreeYonedaIso φ U` does not change the classified
section over `F U`. -/
@[simp]
lemma freeYonedaEquiv_pullbackFreeYonedaIso_inv_comp (U : C) {N : SheafOfModules.{u} R}
    (g : (pullback φ).obj ((freeYonedaFunctor S).obj U) ⟶ N) :
    freeYonedaEquiv R (F.obj U) N ((pullbackFreeYonedaIso φ U).inv ≫ g) =
      freeYonedaEquiv S U ((pushforward φ).obj N)
        ((pullbackPushforwardAdjunction φ).homEquiv _ N g) := by
  rw [← freeYonedaEquiv_homEquiv_pullbackFreeYonedaIso_hom_comp φ U, Iso.hom_inv_id_assoc]

/-- The isomorphisms `φ^* (free (y U)) ≅ free (y (F U))` are natural in `U`. -/
@[reassoc]
lemma pullbackFreeYonedaIso_hom_naturality {U V : C} (i : U ⟶ V) :
    (pullback φ).map ((freeYonedaFunctor S).map i) ≫ (pullbackFreeYonedaIso φ V).hom =
      (pullbackFreeYonedaIso φ U).hom ≫ (freeYonedaFunctor R).map (F.map i) := by
  have h (V : C) : freeYonedaEquiv S V _ ((pullbackPushforwardAdjunction φ).homEquiv _ _
      (pullbackFreeYonedaIso φ V).hom) = freeYonedaEquiv R (F.obj V) _ (𝟙 _) := by
    simpa using freeYonedaEquiv_homEquiv_pullbackFreeYonedaIso_hom_comp φ V (𝟙 _)
  apply ((pullbackPushforwardAdjunction φ).homEquiv _ _).injective
  apply (freeYonedaEquiv S U _).injective
  rw [freeYonedaEquiv_homEquiv_pullbackFreeYonedaIso_hom_comp, Adjunction.homEquiv_naturality_left,
    freeYonedaEquiv_naturality, h]
  -- restriction along `i` in a pushforward is restriction along `F.map i`
  refine (PresheafOfModules.pushforward_obj_map_apply _ _ i.op _).trans ?_
  exact (freeYonedaEquiv_naturality R (F.map i) _ (𝟙 _)).symm.trans
    (congrArg (freeYonedaEquiv R (F.obj U) _) (Category.comp_id _))

end Yoneda

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(pushforward.{u} φ).IsRightAdjoint]
  [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.Final]

/-- The isomorphism `φ^* (free I) ≅ free I` sends the adjunction-unit image of the section
`ιFree i c = c • freeSection i` over `U` to `ιFree i (φ c) = φ c • freeSection i` over `F U`. -/
theorem pullbackObjFreeIso_hom_val_app_unit_app_ιFree {I : Type u} (U : Cᵒᵖ) (i : I)
    (c : S.obj.obj U) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
        (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
          ((ιFree (R := S) i).val.app U c)) =
      (ιFree (R := R) i).val.app (F.op.obj U) (φ.hom.app U c) := by
  let adj := pullbackPushforwardAdjunction φ
  -- Move `ιFree i` past the unit, then use the compatibility of `pullbackObjFreeIso` with the
  -- basis inclusions and the formula for `pullbackObjUnitToUnit`.
  have hn := congrArg (fun g ↦ g.val.app U c) (adj.unit.naturality (ιFree (R := S) i))
  have hf := congrArg (fun g ↦ g.val.app (F.op.obj U) ((adj.unit.app (unit S)).val.app U c))
    (pullback_map_ιFree_comp_pullbackObjFreeIso_hom φ i)
  -- The right side of `hn` evaluates `(pushforward φ).map ((pullback φ).map (ιFree i))` over `U`
  -- after the unit; by definition of `pushforward φ` this is `(pullback φ).map (ιFree i)` over
  -- `F.op.obj U`, so it is the first factor of the composite that `hf` evaluates. The two agree
  -- only by unfolding `pushforward`: rewriting `hn` with `comp_app` and `pushforward_map_val`
  -- fails, because `c : S.obj.obj U` is not a section of `(𝟭 _).obj (unit S)` up to reducible
  -- unfolding, so the rewritten statement is not type-correct.
  refine (congrArg ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)) hn).trans (hf.trans ?_)
  exact congrArg ((ιFree (R := R) i).val.app (F.op.obj U))
    (pullbackObjUnitToUnit_val_app_unit_app φ U c)

/-- The isomorphism `φ^* (free I) ≅ free I` sends the adjunction-unit image of the basis section
`freeSection i` over `U` to the basis section `freeSection i` over `F U`. -/
theorem pullbackObjFreeIso_hom_val_app_unit_app_freeSection {I : Type u} (U : Cᵒᵖ) (i : I) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
        (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
          ((freeSection (R := S) i).eval U)) =
      (freeSection (R := R) i).eval (F.op.obj U) := by
  rw [TauCeti.SheafOfModules.freeSection_eval, TauCeti.SheafOfModules.freeSection_eval,
    pullbackObjFreeIso_hom_val_app_unit_app_ιFree]
  exact congrArg ((ιFree (R := R) i).val.app (F.op.obj U)) (map_one (φ.hom.app U).hom)

end SheafOfModules

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules (free ιFree pullbackObjFreeIso pullbackPushforwardAdjunction
  pullbackObjFreeIso_hom_val_app_unit_app_ιFree)

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {F : C ⥤ D} [F.IsContinuous J K] [F.Final]
  {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))

/-- The isomorphism `φ^* (free I) ≅ free I` sends the adjunction-unit image of a section `t` of
`free I` over `U` to the section over `F U` whose coordinates in `freeBasis` are the images under
`φ` of the coordinates of `t`. -/
theorem freeBasis_repr_pullbackObjFreeIso_hom_val_app_unit_app {I : Type u} [Finite I]
    (U : Cᵒᵖ) (t : (free (R := ringCatSheaf S) I).val.obj U) (i : I) :
    (freeBasis (R := R) I (F.op.obj U)).repr
        ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
          (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U t)) i =
      φ.hom.app U ((freeBasis (R := S) I U).repr t i) := by
  have := Fintype.ofFinite I
  have ht : t = ∑ j, (ιFree (R := ringCatSheaf S) j).val.app U
      ((freeBasis (R := S) I U).repr t j) := by
    simp only [ιFree_val_app, ← freeBasis_apply]
    exact ((freeBasis (R := S) I U).sum_repr t).symm
  -- The composite of the unit with `pullbackObjFreeIso φ I`, as an additive map; its source
  -- `((pushforward φ).obj _).val.obj U` and the domain of the second map agree only after
  -- unfolding the pushforward, so the composite is formed here rather than rewritten.
  let g : (free (R := ringCatSheaf S) I).val.obj U →+
      (free (R := ringCatSheaf R) I).val.obj (F.op.obj U) :=
    ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)).hom.toAddMonoidHom.comp
      (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U).hom.toAddMonoidHom
  have hg (x : (free (R := ringCatSheaf S) I).val.obj U) :
      (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
        (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U x) = g x := rfl
  -- The coordinates of `t`, mapped by `φ`, as scalars over `F U`.
  let a (j : I) : R.obj.obj (F.op.obj U) := φ.hom.app U ((freeBasis (R := S) I U).repr t j)
  have hterm (j : I) : g ((ιFree (R := ringCatSheaf S) j).val.app U
      ((freeBasis (R := S) I U).repr t j)) = a j • freeBasis (R := R) I (F.op.obj U) j :=
    ((pullbackObjFreeIso_hom_val_app_unit_app_ιFree φ U j _).trans
      (ιFree_val_app j (F.op.obj U) _)).trans (by rw [freeBasis_apply])
  conv_lhs => rw [hg, ht, map_sum]
  simp only [hterm]
  exact congrFun ((freeBasis (R := R) I (F.op.obj U)).repr_sum_self a) i

end TauCeti.SheafOfModules
