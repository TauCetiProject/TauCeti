/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Transformation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Doctrinal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Category.Cat

/-!
# The 2-functor of spans and induced adjunctions

Functors between categories with pullbacks and natural transformations between them assemble into
a strict `2`-functor `TauCeti.SpanDbl.toDblCatOplax` into `DblCatOplax` from the full
sub-`2`-category of `Cat` on categories with pullbacks (formed via Mathlib's
`Bicategory.InducedBicategory`). This 2-functor is locally fully faithful, so every adjunction of
categories with pullbacks transfers to an adjunction of span double categories in `DblCatOplax`.

Across arbitrary universe levels, an ordinary adjunction `adj : L ⊣ R` induces a prelax adjunction
`TauCeti.SpanDbl.mapPrelaxAdjunction adj` and an oplax–lax adjunction
`TauCeti.SpanDbl.mapOplaxLaxAdjunction adj`, using the fact that the right adjoint `R` preserves
pullbacks. When `L` also preserves pullbacks, this descends to an adjunction
`TauCeti.SpanDbl.mapPseudoAdjunction adj` in `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Examples 6.4 and 6.20.
* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §§3–4.
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Whiskering

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

private theorem cell_heq_of_hom_eq {A : Type*} [Category A] [HasPullbacks A]
    {a b c d : SpanDbl A} {m₁ m₂ : Loose a b} {n₁ n₂ : Loose c d}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α : Cell m₁ n₁ f₁ g₁} {β : Cell m₂ n₂ f₂ g₂}
    (h : HEq (FramedHom.hom α) (FramedHom.hom β)) : HEq α β := by
  subst hm hn hf hg
  exact heq_of_eq (cell_ext (eq_of_heq h))

/-- Left whiskering of natural transformations corresponds to left whiskering of oplax span tight
transformations up to the strict composition equality `mapOplax_comp`. -/
@[simp]
theorem mapNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) :
    mapNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapOplax_comp F G) ≫
        OplaxTightTrans.whiskerLeft (mapOplax F) (mapNatTrans α) ≫
        eqToHom (mapOplax_comp F H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerLeft (mapOplax F).toPrelaxDoubleFunctor
          (mapNatTrans α).toPrelaxTightTrans).app a =
        (mapNatTrans (Functor.whiskerLeft F α)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp]
    simp only [mapNatTrans_app_hom, Functor.whiskerLeft_app]
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F G))
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp]
  simp only [mapNatTrans_appLoose_hom, Functor.whiskerLeft_app]
  rfl

/-- Right whiskering of natural transformations corresponds to right whiskering of oplax span tight
transformations up to the strict composition equality `mapOplax_comp`. -/
@[simp]
theorem mapNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E) :
    mapNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapOplax_comp F H) ≫
        OplaxTightTrans.whiskerRight (mapNatTrans α) (mapOplax H) ≫
        eqToHom (mapOplax_comp G H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans,
    OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans]
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerRight (mapNatTrans α).toPrelaxTightTrans
          (mapOplax H).toPrelaxDoubleFunctor).app a =
        (mapNatTrans (Functor.whiskerRight α H)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerRight, PrelaxDoubleFunctor.comp]
    simp only [mapNatTrans_app_hom, Functor.whiskerRight_app]
    rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp F H))
    (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor (mapOplax_comp G H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [mapOplax, mapPrelax, PrelaxTightTrans.whiskerRight, PrelaxDoubleFunctor.comp]
  simp only [FramedHom.map_hom, mapNatTrans_appLoose_hom, Functor.whiskerRight_app]
  rfl

/-- Left whiskering of natural transformations between pullback-preserving functors corresponds
to left whiskering of pseudo span tight transformations. -/
@[simp]
theorem mapPseudoNatTrans_whiskerLeft (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] :
    mapPseudoNatTrans (Functor.whiskerLeft F α) =
      eqToHom (mapPseudo_comp F G) ≫
        PseudoDoubleFunctor.whiskerLeft (mapPseudo F) (mapPseudoNatTrans α) ≫
        eqToHom (mapPseudo_comp F H).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
    PseudoDoubleFunctor.whiskerLeft_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans]
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerLeft (mapPseudo F).toPrelaxDoubleFunctor
          (mapNatTrans α).toPrelaxTightTrans).app a =
        (mapNatTrans (Functor.whiskerLeft F α)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp,
      mapPseudo_toPrelaxDoubleFunctor]
    simp only [mapNatTrans_app_hom, Functor.whiskerLeft_app]
    rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg PseudoDoubleFunctor.toPrelaxDoubleFunctor (mapPseudo_comp F G))
    (congrArg PseudoDoubleFunctor.toPrelaxDoubleFunctor (mapPseudo_comp F H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [PrelaxTightTrans.whiskerLeft, PrelaxDoubleFunctor.comp,
    mapPseudo_toPrelaxDoubleFunctor]
  simp only [mapNatTrans_appLoose_hom, Functor.whiskerLeft_app]
  rfl

/-- Right whiskering of natural transformations between pullback-preserving functors corresponds
to right whiskering of pseudo span tight transformations. -/
@[simp]
theorem mapPseudoNatTrans_whiskerRight {F G : C ⥤ D} (α : F ⟶ G) (H : D ⥤ E)
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    [PreservesLimitsOfShape WalkingCospan H] :
    mapPseudoNatTrans (Functor.whiskerRight α H) =
      eqToHom (mapPseudo_comp F H) ≫
        PseudoDoubleFunctor.whiskerRight (mapPseudoNatTrans α) (mapPseudo H) ≫
        eqToHom (mapPseudo_comp G H).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
    PseudoDoubleFunctor.whiskerRight_toPrelaxTightTrans,
    mapPseudoNatTrans_toPrelaxTightTrans]
  have hmap {x y : SpanDbl D} (f : x ⟶ y) :
      ((mapPseudo H).toFunctor.map f).hom = H.map f.hom := eq_of_heq <| by
    have key : ∀ K : PrelaxDoubleFunctor (SpanDbl D) (SpanDbl E),
        K = mapPrelax H → HEq (K.toFunctor.map f).hom (H.map f.hom) := by
      rintro _ rfl
      exact heq_of_eq (mapPrelax_map_hom H f)
    exact key _ (mapPseudo_toPrelaxDoubleFunctor H)
  have hcell {a' b' c' d' : SpanDbl D} {m₁ : Loose a' b'} {m₂ : Loose c' d'}
      {f : a' ⟶ c'} {g : b' ⟶ d'} (β : Cell m₁ m₂ f g) :
      FramedHom.hom ((mapPseudo H).mapCell β) = H.map (FramedHom.hom β) := eq_of_heq <| by
    have key : ∀ K : PrelaxDoubleFunctor (SpanDbl D) (SpanDbl E),
        K = mapPrelax H → HEq (FramedHom.hom (K.mapCell β)) (H.map (FramedHom.hom β)) := by
      rintro _ rfl
      exact heq_of_eq (mapPrelax_mapCell_hom H β)
    exact key _ (mapPseudo_toPrelaxDoubleFunctor H)
  have happ (a : SpanDbl C) :
      (PrelaxTightTrans.whiskerRight (mapNatTrans α).toPrelaxTightTrans
          (mapPseudo H).toPrelaxDoubleFunctor).app a =
        (mapNatTrans (Functor.whiskerRight α H)).toPrelaxTightTrans.app a := by
    apply InducedCategory.hom_ext
    dsimp only [PrelaxTightTrans.whiskerRight]
    rw [Functor.whiskerRight_app]
    change ((mapPseudo H).toFunctor.map ((mapNatTrans α).app a)).hom = _
    rw [hmap]
    simp only [mapNatTrans_app_hom, Functor.whiskerRight_app]
    rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg PseudoDoubleFunctor.toPrelaxDoubleFunctor (mapPseudo_comp F H))
    (congrArg PseudoDoubleFunctor.toPrelaxDoubleFunctor (mapPseudo_comp G H).symm)
    (fun a ↦ heq_of_eq (happ a)) ?_).symm
  intro a b m
  refine cell_heq_of_hom_eq rfl rfl (happ a) (happ b) (heq_of_eq ?_)
  dsimp only [PrelaxTightTrans.whiskerRight, PrelaxDoubleFunctor.comp]
  rw [hcell]
  simp only [mapNatTrans_appLoose_hom, Functor.whiskerRight_app]
  rfl

end Whiskering

section TwoFunctor

/-- The strict `2`-functor from the full sub-`2`-category of `Cat` on categories with pullbacks
to `DblCatOplax`, sending a category `C` to `SpanDbl C`, a functor to `mapOplax`, and a natural
transformation to `mapNatTrans`. -/
-- Exposed so endpoint objects and mapped 1-morphisms compute in dependent 2-cell types.
@[expose]
noncomputable def toDblCatOplax :
    StrictPseudofunctor
      (Bicategory.InducedBicategory Cat.{v, u}
        (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u}))
      DblCatOplax.{u, v, max u v, v} :=
  StrictPseudofunctor.mk''
    { obj C := let := C.property; DblCatOplax.of (SpanDbl C.val)
      map {C D} F := let := C.property; let := D.property; mapOplax F.hom.toFunctor
      map₂ {C D F G} α := let := C.property; let := D.property; mapNatTrans α.hom.toNatTrans
      map₂_id {C D} F := let := C.property; let := D.property; mapNatTrans_id F.hom.toFunctor
      map₂_comp {C D F G H} α β := let := C.property; let := D.property;
        mapNatTrans_comp α.hom.toNatTrans β.hom.toNatTrans
      map_id C := let := C.property; mapOplax_id (C := C.val)
      map_comp {C D E} F G := let := C.property; let := D.property; let := E.property;
        mapOplax_comp F.hom.toFunctor G.hom.toFunctor
      map₂_whisker_left {C D E} F {G H} α := by
        let := C.property; let := D.property; let := E.property
        simp [DblCatOplax.whiskerLeft_def]
      map₂_whisker_right {C D E F G} α H := by
        let := C.property; let := D.property; let := E.property
        simp [DblCatOplax.whiskerRight_def] }

@[simp]
theorem toDblCatOplax_obj (C : { C : Cat.{v, u} // HasPullbacks C }) :
    (toDblCatOplax.{u, v}).obj C =
      @DblCatOplax.of (SpanDbl C.val) _ (@SpanDbl.instPseudoDoubleCategory C.val _ C.property) :=
  (rfl)

@[simp]
theorem toDblCatOplax_map
    {C D : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u})}
    (F : C ⟶ D) :
    (toDblCatOplax.{u, v}).map F =
      @mapOplax C.val _ C.property D.val _ D.property F.hom.toFunctor :=
  (rfl)

@[simp]
theorem toDblCatOplax_map₂
    {C D : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u})}
    {F G : C ⟶ D} (α : F ⟶ G) :
    (toDblCatOplax.{u, v}).map₂ α =
      @mapNatTrans C.val _ C.property D.val _ D.property
        F.hom.toFunctor G.hom.toFunctor α.hom.toNatTrans :=
  (rfl)

/-- `toDblCatOplax` is locally full: every tight transformation between induced oplax span
double functors arises from a unique natural transformation. -/
instance toDblCatOplax_mapFunctor_full
    (C D : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u})) :
    ((toDblCatOplax.{u, v}).mapFunctor C D).Full where
  map_surjective {F G} τ := by
    let C₀ : { C : Cat.{v, u} // HasPullbacks C } := C
    let D₀ : { C : Cat.{v, u} // HasPullbacks C } := D
    let ff := @fullyFaithfulMapFunctor C₀.val _ C₀.property D₀.val _ D₀.property
    refine ⟨Bicategory.InducedBicategory.mkHom₂
      (NatTrans.toCatHom₂ (ff.preimage τ)), ?_⟩
    exact ff.map_preimage τ

/-- `toDblCatOplax` is locally faithful. -/
instance toDblCatOplax_mapFunctor_faithful
    (C D : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u})) :
    ((toDblCatOplax.{u, v}).mapFunctor C D).Faithful where
  map_injective {F G α β} h := by
    let C₀ : { C : Cat.{v, u} // HasPullbacks C } := C
    let D₀ : { C : Cat.{v, u} // HasPullbacks C } := D
    let ff := @fullyFaithfulMapFunctor C₀.val _ C₀.property D₀.val _ D₀.property
    apply Bicategory.InducedBicategory.hom₂_ext
    apply Cat.Hom₂.ext
    exact ff.map_injective h

/-- An adjunction between categories with pullbacks induces an adjunction between their span
double categories in `DblCatOplax` via `toDblCatOplax`. -/
noncomputable def mapOplaxAdjunction {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    Bicategory.Adjunction (a := DblCatOplax.of (SpanDbl C)) (b := DblCatOplax.of (SpanDbl D))
      (mapOplax L) (mapOplax R) :=
  let C' : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u}) := ⟨Cat.of C, ‹_›⟩
  let D' : Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u}) := ⟨Cat.of D, ‹_›⟩
  let adj' : @Bicategory.Adjunction _ _ C' D'
      (Bicategory.InducedBicategory.mkHom L.toCatHom)
      (Bicategory.InducedBicategory.mkHom R.toCatHom) :=
    { unit := Bicategory.InducedBicategory.mkHom₂ adj.toCat.unit
      counit := Bicategory.InducedBicategory.mkHom₂ adj.toCat.counit
      left_triangle := Bicategory.InducedBicategory.hom₂_ext adj.toCat.left_triangle
      right_triangle := Bicategory.InducedBicategory.hom₂_ext adj.toCat.right_triangle }
  (toDblCatOplax.{u, v}).mapAdjunction adj'

@[simp]
theorem mapOplaxAdjunction_unit {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxAdjunction adj).unit =
      eqToHom (mapOplax_id (C := C)).symm ≫ mapNatTrans adj.unit ≫
        eqToHom (mapOplax_comp L R) := by
  dsimp only [mapOplaxAdjunction]
  erw [StrictPseudofunctor.mapAdjunction_unit']
  rfl

@[simp]
theorem mapOplaxAdjunction_counit {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxAdjunction adj).counit =
      eqToHom (mapOplax_comp R L).symm ≫ mapNatTrans adj.counit ≫
        eqToHom (mapOplax_id (C := D)) := by
  dsimp only [mapOplaxAdjunction]
  erw [StrictPseudofunctor.mapAdjunction_counit']
  rfl

end TwoFunctor

section OplaxLax

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]

private noncomputable def mapPrelaxAdj₀ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelax L).toFunctor ⊣ (mapPrelax R).toFunctor where
  unit :=
    { app a := InducedCategory.homMk (adj.unit.app a.of)
      naturality {_ _} f := InducedCategory.hom_ext <| by
        erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
        exact adj.unit.naturality f.hom }
  counit :=
    { app b := InducedCategory.homMk (adj.counit.app b.of)
      naturality {_ _} f := InducedCategory.hom_ext <| by
        erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
        exact adj.counit.naturality f.hom }
  left_triangle_components a := InducedCategory.hom_ext <| by
    erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
    exact adj.left_triangle_components a.of
  right_triangle_components b := InducedCategory.hom_ext <| by
    erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
    exact adj.right_triangle_components b.of

private noncomputable def mapPrelaxAdj₁UnitApp {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (X : LooseArrow (SpanDbl C)) :
    (𝟭 (LooseArrow (SpanDbl C))).obj X ⟶
      ((mapPrelax L).mapLooseArrow ⋙ (mapPrelax R).mapLooseArrow).obj X :=
  ⟨InducedCategory.homMk (adj.unit.app X.src.of), InducedCategory.homMk (adj.unit.app X.tgt.of),
    { hom := adj.unit.app X.loose.apex
      hom_l := (adj.unit.naturality X.loose.l).symm
      hom_r := (adj.unit.naturality X.loose.r).symm }⟩

private theorem mapPrelaxAdj₁_unit_naturality {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X Y : LooseArrow (SpanDbl C)} (φ : X ⟶ Y) :
    φ ≫ mapPrelaxAdj₁UnitApp adj Y =
      mapPrelaxAdj₁UnitApp adj X ≫
        ((mapPrelax L).mapLooseArrow ⋙ (mapPrelax R).mapLooseArrow).map φ :=
  LooseArrow.Hom.ext
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
      exact adj.unit.naturality φ.left.hom)
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
      exact adj.unit.naturality φ.right.hom)
    (cell_ext <| by
      erw [cell_cast_hom, LooseArrow.comp_cell, LooseArrow.comp_cell, vcomp_hom, vcomp_hom,
        PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxDoubleFunctor.mapLooseArrow_map]
      exact adj.unit.naturality φ.cell.hom)

private noncomputable def mapPrelaxAdj₁CounitApp {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (Y : LooseArrow (SpanDbl D)) :
    ((mapPrelax R).mapLooseArrow ⋙ (mapPrelax L).mapLooseArrow).obj Y ⟶
      (𝟭 (LooseArrow (SpanDbl D))).obj Y :=
  ⟨InducedCategory.homMk (adj.counit.app Y.src.of),
    InducedCategory.homMk (adj.counit.app Y.tgt.of),
    { hom := adj.counit.app Y.loose.apex
      hom_l := (adj.counit.naturality Y.loose.l).symm
      hom_r := (adj.counit.naturality Y.loose.r).symm }⟩

private theorem mapPrelaxAdj₁_counit_naturality {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {X Y : LooseArrow (SpanDbl D)} (ψ : X ⟶ Y) :
    ((mapPrelax R).mapLooseArrow ⋙ (mapPrelax L).mapLooseArrow).map ψ ≫
        mapPrelaxAdj₁CounitApp adj Y =
      mapPrelaxAdj₁CounitApp adj X ≫ ψ :=
  LooseArrow.Hom.ext
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
      exact adj.counit.naturality ψ.left.hom)
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.comp_hom]
      exact adj.counit.naturality ψ.right.hom)
    (cell_ext <| by
      erw [cell_cast_hom, LooseArrow.comp_cell, LooseArrow.comp_cell, vcomp_hom, vcomp_hom,
        PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxDoubleFunctor.mapLooseArrow_map]
      exact adj.counit.naturality ψ.cell.hom)

private noncomputable def mapPrelaxAdj₁ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelax L).mapLooseArrow ⊣ (mapPrelax R).mapLooseArrow where
  unit :=
    { app := mapPrelaxAdj₁UnitApp adj
      naturality {_ _} φ := mapPrelaxAdj₁_unit_naturality adj φ }
  counit :=
    { app := mapPrelaxAdj₁CounitApp adj
      naturality {_ _} ψ := mapPrelaxAdj₁_counit_naturality adj ψ }
  left_triangle_components X := LooseArrow.Hom.ext
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
      exact adj.left_triangle_components X.src.of)
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
      exact adj.left_triangle_components X.tgt.of)
    (cell_ext <| by
      erw [cell_cast_hom, LooseArrow.comp_cell, vcomp_hom, PrelaxDoubleFunctor.mapLooseArrow_map]
      exact adj.left_triangle_components X.loose.apex)
  right_triangle_components Y := LooseArrow.Hom.ext
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
      exact adj.right_triangle_components Y.src.of)
    (InducedCategory.hom_ext <| by
      erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom]
      exact adj.right_triangle_components Y.tgt.of)
    (cell_ext <| by
      erw [cell_cast_hom, LooseArrow.comp_cell, vcomp_hom, PrelaxDoubleFunctor.mapLooseArrow_map]
      exact adj.right_triangle_components Y.loose.apex)

/-- An ordinary adjunction `L ⊣ R` induces a prelax adjunction between `mapPrelax L` and
`mapPrelax R`. -/
noncomputable def mapPrelaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    PrelaxAdjunction (mapPrelax L) (mapPrelax R) where
  adj₀ := mapPrelaxAdj₀ adj
  adj₁ := mapPrelaxAdj₁ adj
  adj₁_unit_app_left _ := rfl
  adj₁_unit_app_right _ := rfl
  adj₁_counit_app_left _ := rfl
  adj₁_counit_app_right _ := rfl

@[simp]
theorem mapPrelaxAdjunction_adj₀_unit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (a : SpanDbl C) :
    ((mapPrelaxAdjunction adj).adj₀.unit.app a).hom = adj.unit.app a.of :=
  (rfl)

@[simp]
theorem mapPrelaxAdjunction_adj₀_counit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (b : SpanDbl D) :
    ((mapPrelaxAdjunction adj).adj₀.counit.app b).hom = adj.counit.app b.of :=
  (rfl)

@[simp]
theorem mapPrelaxAdjunction_adj₁_unit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (X : LooseArrow (SpanDbl C)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.unit.app X).cell =
      adj.unit.app X.loose.apex :=
  (rfl)

@[simp]
theorem mapPrelaxAdjunction_adj₁_counit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (Y : LooseArrow (SpanDbl D)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.counit.app Y).cell =
      adj.counit.app Y.loose.apex :=
  (rfl)

@[simp]
theorem mapPrelaxAdjunction_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).unit =
      eqToHom (mapPrelax_id (C := C)).symm ≫ (mapNatTrans adj.unit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_comp L R) := by
  have happ (a : SpanDbl C) :
      (mapNatTrans adj.unit).app a = (mapPrelaxAdjunction adj).unit.app a :=
    InducedCategory.hom_ext <| by
      rw [mapNatTrans_app_hom]
      exact (mapPrelaxAdjunction_adj₀_unit_app_hom adj a).symm
  have hm₁ {a b : SpanDbl C} (m : Loose a b) :
      (mapPrelax (𝟭 C)).mapLoose m = (PrelaxDoubleFunctor.id (SpanDbl C)).mapLoose m := by
    cases m; rfl
  have hm₂ {a b : SpanDbl C} (m : Loose a b) :
      (mapPrelax (L ⋙ R)).mapLoose m = ((mapPrelax L).comp (mapPrelax R)).mapLoose m := by
    cases m; rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (mapPrelax_id (C := C)).symm (mapPrelax_comp L R)
    (fun a ↦ heq_of_eq (happ a))
    fun {a b} m ↦ cell_heq_of_hom_eq (hm₁ m) (hm₂ m) (happ a) (happ b) <|
      (heq_of_eq (mapNatTrans_appLoose_hom adj.unit m)).trans
        (heq_of_eq ((congrArg FramedHom.hom (PrelaxAdjunction.unit_appLoose _ m)).trans
          ((cell_cast_hom _ _ _).trans
            (mapPrelaxAdjunction_adj₁_unit_app_cell_hom adj ⟨a, b, m⟩)))).symm).symm

@[simp]
theorem mapPrelaxAdjunction_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).counit =
      eqToHom (mapPrelax_comp R L).symm ≫ (mapNatTrans adj.counit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_id (C := D)) := by
  have happ (b : SpanDbl D) :
      (mapNatTrans adj.counit).app b = (mapPrelaxAdjunction adj).counit.app b :=
    InducedCategory.hom_ext <| by
      rw [mapNatTrans_app_hom]
      exact (mapPrelaxAdjunction_adj₀_counit_app_hom adj b).symm
  have hn₁ {c d : SpanDbl D} (n : Loose c d) :
      (mapPrelax (R ⋙ L)).mapLoose n = ((mapPrelax R).comp (mapPrelax L)).mapLoose n := by
    cases n; rfl
  have hn₂ {c d : SpanDbl D} (n : Loose c d) :
      (mapPrelax (𝟭 D)).mapLoose n = (PrelaxDoubleFunctor.id (SpanDbl D)).mapLoose n := by
    cases n; rfl
  refine (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (mapPrelax_comp R L).symm (mapPrelax_id (C := D))
    (fun b ↦ heq_of_eq (happ b))
    fun {c d} n ↦ cell_heq_of_hom_eq (hn₁ n) (hn₂ n) (happ c) (happ d) <|
      (heq_of_eq (mapNatTrans_appLoose_hom adj.counit n)).trans
        (heq_of_eq ((congrArg FramedHom.hom (PrelaxAdjunction.counit_appLoose _ n)).trans
          ((cell_cast_hom _ _ _).trans
            (mapPrelaxAdjunction_adj₁_counit_app_cell_hom adj ⟨c, d, n⟩)))).symm).symm

private theorem mate_mapComp_left_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    L.map (FramedHom.hom
        (hcomp ((mapPrelaxAdjunction adj).unit.appLoose m)
          ((mapPrelaxAdjunction adj).unit.appLoose n)) ≫
      FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose m)
        ((mapOplax L).mapLoose n)).hom) ≫
      adj.counit.app ((mapOplax L).mapLoose m ⊙ (mapOplax L).mapLoose n).apex ≫
      SpanBicat.πₗ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
        ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n) =
      L.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) := by
  have h1 :
      FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose m)
          ((mapOplax L).mapLoose n)).hom ≫
        R.map (SpanBicat.πₗ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
          ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n)) =
      SpanBicat.πₗ (X := ⟨R.obj (L.obj a.of)⟩) (Y := ⟨R.obj (L.obj b.of)⟩)
        (Z := ⟨R.obj (L.obj c.of)⟩)
        (((mapPrelax L).comp (mapPrelax R)).mapLoose m)
        (((mapPrelax L).comp (mapPrelax R)).mapLoose n) :=
    mapPseudo_mapComp_hom_hom_πₗ R ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n)
  have h2 :
      FramedHom.hom (hcomp ((mapPrelaxAdjunction adj).unit.appLoose m)
          ((mapPrelaxAdjunction adj).unit.appLoose n)) ≫
        SpanBicat.πₗ (X := ⟨R.obj (L.obj a.of)⟩) (Y := ⟨R.obj (L.obj b.of)⟩)
          (Z := ⟨R.obj (L.obj c.of)⟩)
          (((mapPrelax L).comp (mapPrelax R)).mapLoose m)
          (((mapPrelax L).comp (mapPrelax R)).mapLoose n) =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n ≫
        adj.unit.app m.apex := by
    erw [hcomp_hom_πₗ, PrelaxAdjunction.unit_appLoose, cell_cast_hom,
      mapPrelaxAdjunction_adj₁_unit_app_cell_hom]
    rfl
  have hnat :
      adj.counit.app ((mapOplax L).mapLoose m ⊙ (mapOplax L).mapLoose n).apex ≫
        SpanBicat.πₗ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
          ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n) =
      L.map (R.map (SpanBicat.πₗ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
        ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n))) ≫
      adj.counit.app ((mapOplax L).mapLoose m).apex :=
    (adj.counit.naturality _).symm
  erw [hnat]
  erw [← Category.assoc, ← L.map_comp, Category.assoc, h1, h2, L.map_comp, Category.assoc,
    adj.left_triangle_components, Category.comp_id]
  rfl

private theorem mate_mapComp_right_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R]
    {a b c : SpanDbl C} (m : Loose a b) (n : Loose b c) :
    L.map (FramedHom.hom
        (hcomp ((mapPrelaxAdjunction adj).unit.appLoose m)
          ((mapPrelaxAdjunction adj).unit.appLoose n)) ≫
      FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose m)
        ((mapOplax L).mapLoose n)).hom) ≫
      adj.counit.app ((mapOplax L).mapLoose m ⊙ (mapOplax L).mapLoose n).apex ≫
      SpanBicat.πᵣ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
        ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n) =
      L.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) := by
  have h1 :
      FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose m)
          ((mapOplax L).mapLoose n)).hom ≫
        R.map (SpanBicat.πᵣ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
          ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n)) =
      SpanBicat.πᵣ (X := ⟨R.obj (L.obj a.of)⟩) (Y := ⟨R.obj (L.obj b.of)⟩)
        (Z := ⟨R.obj (L.obj c.of)⟩)
        (((mapPrelax L).comp (mapPrelax R)).mapLoose m)
        (((mapPrelax L).comp (mapPrelax R)).mapLoose n) :=
    mapPseudo_mapComp_hom_hom_πᵣ R ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n)
  have h2 :
      FramedHom.hom (hcomp ((mapPrelaxAdjunction adj).unit.appLoose m)
          ((mapPrelaxAdjunction adj).unit.appLoose n)) ≫
        SpanBicat.πᵣ (X := ⟨R.obj (L.obj a.of)⟩) (Y := ⟨R.obj (L.obj b.of)⟩)
          (Z := ⟨R.obj (L.obj c.of)⟩)
          (((mapPrelax L).comp (mapPrelax R)).mapLoose m)
          (((mapPrelax L).comp (mapPrelax R)).mapLoose n) =
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n ≫
        adj.unit.app n.apex := by
    erw [hcomp_hom_πᵣ, PrelaxAdjunction.unit_appLoose, cell_cast_hom,
      mapPrelaxAdjunction_adj₁_unit_app_cell_hom]
    rfl
  have hnat :
      adj.counit.app ((mapOplax L).mapLoose m ⊙ (mapOplax L).mapLoose n).apex ≫
        SpanBicat.πᵣ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
          ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n) =
      L.map (R.map (SpanBicat.πᵣ (X := ⟨L.obj a.of⟩) (Y := ⟨L.obj b.of⟩) (Z := ⟨L.obj c.of⟩)
        ((mapOplax L).mapLoose m) ((mapOplax L).mapLoose n))) ≫
      adj.counit.app ((mapOplax L).mapLoose n).apex :=
    (adj.counit.naturality _).symm
  erw [hnat]
  erw [← Category.assoc, ← L.map_comp, Category.assoc, h1, h2, L.map_comp, Category.assoc,
    adj.left_triangle_components, Category.comp_id]
  rfl

private theorem mateEquiv_mapUnitNatTrans_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    let : PreservesLimitsOfShape WalkingCospan R :=
      adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
    mateEquiv (mapPrelaxAdjunction adj).adj₀ (mapPrelaxAdjunction adj).adj₁
        (mapOplax L).mapUnitNatTrans =
      (mapPseudo R).toLax.mapUnitNatTrans := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  refine (Equiv.eq_symm_apply _).mp ?_
  refine NatTrans.ext (funext fun a ↦ ?_)
  have hleft :
      ((mapOplax L).mapUnitNatTrans.app a).left =
        (((mateEquiv (mapPrelaxAdjunction adj).adj₀ (mapPrelaxAdjunction adj).adj₁).symm
          (mapPseudo R).toLax.mapUnitNatTrans).app a).left := by
    rw [OplaxDoubleFunctor.mapUnitNatTrans_app]
    exact (mateEquiv_symm_mapUnitNatTrans_app_left_eq_id (mapPseudo R).toLax
      (mapPrelaxAdjunction adj) a).symm
  have hright :
      ((mapOplax L).mapUnitNatTrans.app a).right =
        (((mateEquiv (mapPrelaxAdjunction adj).adj₀ (mapPrelaxAdjunction adj).adj₁).symm
          (mapPseudo R).toLax.mapUnitNatTrans).app a).right := by
    rw [OplaxDoubleFunctor.mapUnitNatTrans_app]
    exact (mateEquiv_symm_mapUnitNatTrans_app_right_eq_id (mapPseudo R).toLax
      (mapPrelaxAdjunction adj) a).symm
  refine LooseArrow.Hom.ext' hleft hright
    (cell_heq_of_hom_eq rfl rfl hleft hright (heq_of_eq ?_))
  have hu :
      ((mapPrelax L).mapCell (unitCell ((mapPrelaxAdjunction adj).adj₀.unit.app a))).hom =
        L.map (adj.unit.app a.of) :=
    (mapPrelax_mapCell_hom L _).trans
      (congrArg L.map ((unitCell_hom _).trans (mapPrelaxAdjunction_adj₀_unit_app_hom adj a)))
  have hm :
      ((mapPrelax L).mapLooseArrow.map (((mapPrelax L).toFunctor.whiskerLeft
        (mapPseudo R).toLax.mapUnitNatTrans).app a)).cell.hom = 𝟙 _ := by
    erw [PrelaxDoubleFunctor.mapLooseArrow_map, Functor.whiskerLeft_app,
      LaxDoubleFunctor.mapUnitNatTrans_app, PseudoDoubleFunctor.toLax_mapUnit]
    dsimp only
    erw [mapPrelax_mapCell_hom, mapPseudo_mapUnit_hom_hom]
    exact L.map_id _
  rw [OplaxDoubleFunctor.mapUnitNatTrans_app, mapOplax_mapUnit_hom]
  refine Eq.symm ?_
  conv_lhs =>
    erw [mateEquiv_symm_apply]
    simp +instances only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app, Functor.associator_hom_app,
      Functor.associator_inv_app, LooseArrow.comp_cell, vcomp_hom]
    erw [Functor.comp_map, PseudoDoubleCategory.unit_map,
      PrelaxDoubleFunctor.mapLooseArrow_map]
    dsimp only
    erw [hu, hm, mapPrelaxAdjunction_adj₁_counit_app_cell_hom]
    repeat (first | erw [LooseArrow.id_cell] | erw [mapPrelax_mapCell_hom] |
      erw [cellId_hom] | erw [L.map_id] | erw [Category.id_comp] | erw [Category.comp_id])
  exact adj.left_triangle_components a.of

private theorem mateEquiv_mapCompNatTrans_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R] (X : LooseArrow.ComposablePair (SpanDbl C)) :
    (((mateEquiv (mapPrelaxAdjunction adj).adjPair
      (mapPrelaxAdjunction adj).adj₁).symm (mapPseudo R).toLax.mapCompNatTrans).app X).cell.hom =
      L.map (FramedHom.hom
          (hcomp ((mapPrelaxAdjunction adj).unit.appLoose X.fstLoose)
            ((mapPrelaxAdjunction adj).unit.appLoose X.sndLoose)) ≫
        FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose X.fstLoose)
          ((mapOplax L).mapLoose X.sndLoose)).hom) ≫
        adj.counit.app
          (((mapPrelax L).mapComposablePair ⋙ hcompFunctor (SpanDbl D)).obj X).loose.apex := by
  conv_lhs =>
    erw [mateEquiv_symm_apply]
    simp +instances only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app, Functor.associator_hom_app,
      Functor.associator_inv_app, LooseArrow.comp_cell, vcomp_hom]
    erw [Functor.comp_map, hcompFunctor_map, PrelaxAdjunction.adjPair_unit_app,
      PrelaxDoubleFunctor.mapLooseArrow_map]
    dsimp only
    erw [Functor.whiskerLeft_app, LaxDoubleFunctor.mapCompNatTrans_app,
      PrelaxDoubleFunctor.mapLooseArrow_map]
    dsimp only
    erw [PseudoDoubleFunctor.toLax_mapComp, mapPrelaxAdjunction_adj₁_counit_app_cell_hom]
    repeat (first | erw [LooseArrow.id_cell] | erw [mapPrelax_mapCell_hom] |
      erw [cellId_hom] | erw [L.map_id] | erw [Category.id_comp] | erw [Category.comp_id])
    dsimp only
    erw [← Category.assoc, ← L.map_comp]
  rfl

private theorem mateEquiv_mapCompNatTrans_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    let : PreservesLimitsOfShape WalkingCospan R :=
      adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
    mateEquiv (mapPrelaxAdjunction adj).adjPair (mapPrelaxAdjunction adj).adj₁
        (mapOplax L).mapCompNatTrans =
      (mapPseudo R).toLax.mapCompNatTrans := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  refine (Equiv.eq_symm_apply _).mp ?_
  refine NatTrans.ext (funext fun X ↦ ?_)
  have hleft :
      ((mapOplax L).mapCompNatTrans.app X).left =
        (((mateEquiv (mapPrelaxAdjunction adj).adjPair (mapPrelaxAdjunction adj).adj₁).symm
          (mapPseudo R).toLax.mapCompNatTrans).app X).left := by
    rw [OplaxDoubleFunctor.mapCompNatTrans_app]
    exact (mateEquiv_symm_mapCompNatTrans_app_left_eq_id (mapPseudo R).toLax
      (mapPrelaxAdjunction adj) X).symm
  have hright :
      ((mapOplax L).mapCompNatTrans.app X).right =
        (((mateEquiv (mapPrelaxAdjunction adj).adjPair (mapPrelaxAdjunction adj).adj₁).symm
          (mapPseudo R).toLax.mapCompNatTrans).app X).right := by
    rw [OplaxDoubleFunctor.mapCompNatTrans_app]
    exact (mateEquiv_symm_mapCompNatTrans_app_right_eq_id (mapPseudo R).toLax
      (mapPrelaxAdjunction adj) X).symm
  refine LooseArrow.Hom.ext' hleft hright
    (cell_heq_of_hom_eq rfl rfl hleft hright (heq_of_eq ?_))
  apply SpanBicat.comp_hom_ext_apex
    (X := ⟨L.obj X.left.of⟩) (Y := ⟨L.obj X.mid.of⟩) (Z := ⟨L.obj X.right.of⟩)
  · rw [OplaxDoubleFunctor.mapCompNatTrans_app, mapOplax_mapComp_hom]
    erw [SpanBicat.mapComp_hom_πₗ, mateEquiv_mapCompNatTrans_cell_hom, Category.assoc]
    exact (mate_mapComp_left_aux adj X.fstLoose X.sndLoose).symm
  · rw [OplaxDoubleFunctor.mapCompNatTrans_app, mapOplax_mapComp_hom]
    erw [SpanBicat.mapComp_hom_πᵣ, mateEquiv_mapCompNatTrans_cell_hom, Category.assoc]
    exact (mate_mapComp_right_aux adj X.fstLoose X.sndLoose).symm

/-- An ordinary adjunction `L ⊣ R` induces an oplax–lax adjunction between `mapOplax L` and
`(mapPseudo R).toLax` (using that the right adjoint `R` preserves pullbacks). -/
noncomputable def mapOplaxLaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    OplaxLaxAdjunction (mapOplax L)
      (@mapPseudo D _ _ C _ _ R adj.rightAdjoint_preservesLimits.preservesLimitsOfShape).toLax where
  toPrelaxAdjunction := mapPrelaxAdjunction adj
  mateEquiv_mapUnitNatTrans := mateEquiv_mapUnitNatTrans_aux adj
  mateEquiv_mapCompNatTrans := by
    let : PreservesLimitsOfShape WalkingCospan R :=
      adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
    refine Eq.trans ?_ (mateEquiv_mapCompNatTrans_aux adj)
    rfl

@[simp]
theorem mapOplaxLaxAdjunction_toPrelaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxLaxAdjunction adj).toPrelaxAdjunction = mapPrelaxAdjunction adj :=
  (rfl)

end OplaxLax

section PseudoAdjunction

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks C] [HasPullbacks D]

private theorem mapPseudo_unit_toLooseArrow {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    let : PreservesLimitsOfShape WalkingCospan R :=
      adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
    (eqToHom (mapPseudo_id (C := C)).symm ≫ mapPseudoNatTrans adj.unit ≫
        eqToHom (mapPseudo_comp L R)).toPrelaxTightTrans.toLooseArrowNatTrans =
      (mapPrelaxAdjunction adj).adj₁.unit := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  rw [← (mapPrelaxAdjunction adj).unit_toLooseArrowNatTrans, mapPrelaxAdjunction_unit]
  congr 1
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).trans
    (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
      _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

private theorem mapPseudo_counit_toLooseArrow {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    let : PreservesLimitsOfShape WalkingCospan R :=
      adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
    (eqToHom (mapPseudo_comp R L).symm ≫ mapPseudoNatTrans adj.counit ≫
        eqToHom (mapPseudo_id (C := D))).toPrelaxTightTrans.toLooseArrowNatTrans =
      (mapPrelaxAdjunction adj).adj₁.counit := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  rw [← (mapPrelaxAdjunction adj).counit_toLooseArrowNatTrans, mapPrelaxAdjunction_counit]
  congr 1
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).trans
    (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
      _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

/-- An adjunction `L ⊣ R` between categories with pullbacks whose left adjoint `L` preserves
pullbacks induces an adjunction `mapPseudo L ⊣ mapPseudo R` of span double categories in
`DblCat`. -/
noncomputable def mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    Bicategory.Adjunction (a := DblCat.of (SpanDbl C)) (b := DblCat.of (SpanDbl D))
      (mapPseudo L)
      (@mapPseudo D _ _ C _ _ R adj.rightAdjoint_preservesLimits.preservesLimitsOfShape) :=
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  DblCat.adjunctionOfLooseArrow
    (eqToHom (mapPseudo_id (C := C)).symm ≫ mapPseudoNatTrans adj.unit ≫
      eqToHom (mapPseudo_comp L R))
    (eqToHom (mapPseudo_comp R L).symm ≫ mapPseudoNatTrans adj.counit ≫
      eqToHom (mapPseudo_id (C := D)))
    (mapPrelaxAdjunction adj).adj₁
    (mapPseudo_unit_toLooseArrow adj)
    (mapPseudo_counit_toLooseArrow adj)

@[simp]
theorem mapPseudoAdjunction_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).unit =
      let : PreservesLimitsOfShape WalkingCospan R :=
        adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
      eqToHom (mapPseudo_id (C := C)).symm ≫ mapPseudoNatTrans adj.unit ≫
        eqToHom (mapPseudo_comp L R) :=
  DblCat.adjunctionOfLooseArrow_unit _ _ _ _ _

@[simp]
theorem mapPseudoAdjunction_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).counit =
      let : PreservesLimitsOfShape WalkingCospan R :=
        adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
      eqToHom (mapPseudo_comp R L).symm ≫ mapPseudoNatTrans adj.counit ≫
        eqToHom (mapPseudo_id (C := D)) :=
  DblCat.adjunctionOfLooseArrow_counit _ _ _ _ _

@[simp]
theorem toTight_mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).toTight = (mapPrelaxAdjunction adj).adj₀ := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  apply CategoryTheory.Adjunction.ext
  rw [Bicategory.Adjunction.toTight_unit, mapPseudoAdjunction_unit]
  refine (congrArg PrelaxTightTrans.toNatTrans ?_).trans
    (mapPrelaxAdjunction adj).unit_toNatTrans
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans,
    mapPrelaxAdjunction_unit]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).trans
    (PrelaxTightTrans.eqToHom_comp_comp_eqToHom
      _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

@[simp]
theorem toLooseArrow_mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).toLooseArrow = (mapPrelaxAdjunction adj).adj₁ :=
  DblCat.toLooseArrow_adjunctionOfLooseArrow _ _ _ _ _

/-- The oplax–lax adjunction underlying `mapPseudoAdjunction adj` agrees heterogeneously with
`mapOplaxLaxAdjunction adj`. -/
theorem toOplaxLax_mapPseudoAdjunction_heq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    HEq (mapPseudoAdjunction adj).toOplaxLax (mapOplaxLaxAdjunction adj) := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have hOplax : ∀ {F₁ F₂ : OplaxDoubleFunctor (SpanDbl C) (SpanDbl D)} (_ : F₁ = F₂)
      (A₁ : OplaxLaxAdjunction F₁ (mapPseudo R).toLax)
      (A₂ : OplaxLaxAdjunction F₂ (mapPseudo R).toLax),
      HEq A₁.adj₀ A₂.adj₀ → HEq A₁.adj₁ A₂.adj₁ → HEq A₁ A₂ := by
    rintro F₁ _ rfl A₁ A₂ h₀ h₁
    exact heq_of_eq (OplaxLaxAdjunction.ext (PrelaxAdjunction.ext (eq_of_heq h₀) (eq_of_heq h₁)))
  refine hOplax (mapPseudo_toOplax L) _ _ (heq_of_eq ?_) (heq_of_eq ?_)
  · rw [Bicategory.Adjunction.toOplaxLax_adj₀, toTight_mapPseudoAdjunction,
      mapOplaxLaxAdjunction_toPrelaxAdjunction]
  · rw [Bicategory.Adjunction.toOplaxLax_adj₁, toLooseArrow_mapPseudoAdjunction,
      mapOplaxLaxAdjunction_toPrelaxAdjunction]

/-- Viewing `mapPseudoAdjunction adj` in `DblCatOplax` via `DblCat.toOplax` agrees
heterogeneously with `mapOplaxAdjunction adj`. -/
theorem toOplax_mapAdjunction_mapPseudoAdjunction_heq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    HEq (DblCat.toOplax.mapAdjunction (mapPseudoAdjunction adj))
      (mapOplaxAdjunction adj) := by
  let : PreservesLimitsOfShape WalkingCospan R :=
    adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have hL : (mapPseudo L).toOplax = mapOplax L := mapPseudo_toOplax L
  have hR : (mapPseudo R).toOplax = mapOplax R := mapPseudo_toOplax R
  have htoComp : ∀ {D' E' : DblCatOplax.{u, v, max u v, v}} {F G H : D' ⟶ E'}
      (τ : F ⟶ G) (σ : G ⟶ H),
      (@CategoryStruct.comp (D' ⟶ E') (Bicategory.homCategory D' E').toCategoryStruct F G H
        τ σ).toPrelaxTightTrans =
        @CategoryStruct.comp (PrelaxDoubleFunctor D' E') _ _ _ _
          τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
    fun τ σ ↦ OplaxTightTrans.comp_toPrelaxTightTrans τ σ
  have htoEq : ∀ {D' E' : DblCatOplax.{u, v, max u v, v}} {F G : D' ⟶ E'} (h : F = G),
      (@eqToHom (D' ⟶ E') (Bicategory.homCategory D' E').toCategoryStruct
        F G h).toPrelaxTightTrans =
        eqToHom (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor h) := by
    rintro D' E' F _ rfl; exact OplaxTightTrans.eqToHom_toPrelaxTightTrans rfl
  have hHeq : ∀ {D' : DblCatOplax.{u, v, max u v, v}} {F₁ F₂ G₁ G₂ : D' ⟶ D'}
      (hF : F₁ = F₂) (hG : G₁ = G₂) {τ : F₁ ⟶ G₁} {σ : F₂ ⟶ G₂},
      eqToHom (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor hF.symm) ≫
        τ.toPrelaxTightTrans ≫
        eqToHom (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor hG) =
      σ.toPrelaxTightTrans → HEq τ σ := by
    rintro D' _ _ _ _ rfl rfl τ σ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact heq_of_eq (OplaxTightTrans.ext_toPrelax h)
  refine (Bicategory.Adjunction.heq_iff_unit_counit rfl rfl (heq_of_eq hL) (heq_of_eq hR) _ _).2 ?_
  constructor
  all_goals
    first
    | refine hHeq rfl (congrArg₂ OplaxDoubleFunctor.comp hL hR) ?_
      rw [StrictPseudofunctor.mapAdjunction_unit', mapOplaxAdjunction_unit,
        DblCat.toOplax_map₂, mapPseudoAdjunction_unit]
    | refine hHeq (congrArg₂ OplaxDoubleFunctor.comp hR hL) rfl ?_
      rw [StrictPseudofunctor.mapAdjunction_counit', mapOplaxAdjunction_counit,
        DblCat.toOplax_map₂, mapPseudoAdjunction_counit]
    erw [htoComp, htoComp, htoEq, htoEq,
      PseudoDoubleFunctor.tightTransToOplax_toPrelaxTightTrans,
      PseudoDoubleFunctor.comp_toPrelaxTightTrans, PseudoDoubleFunctor.comp_toPrelaxTightTrans,
      PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
      PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans,
      mapPseudoNatTrans_toPrelaxTightTrans,
      OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.comp_toPrelaxTightTrans,
      OplaxTightTrans.eqToHom_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans]
    repeat (conv_lhs => erw [← Category.assoc, eqToHom_trans])
    rfl

end PseudoAdjunction

end TauCeti.SpanDbl
