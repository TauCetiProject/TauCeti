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

universe u v u₁ v₁ u₂ v₂

namespace TauCeti.SpanDbl

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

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

private theorem prelax_eqToHom_app_hom
    {A : Type*} [Category A] [HasPullbacks A] {B : Type*} [Category B] [HasPullbacks B]
    {F G : PrelaxDoubleFunctor (SpanDbl A) (SpanDbl B)} (h : F = G) (a : SpanDbl A) :
    ((eqToHom h).app a).hom = eqToHom (congrArg (fun K ↦ (K.obj a).of) h) := by
  subst h; rfl

private theorem prelax_eqToHom_appLoose_hom
    {A : Type*} [Category A] [HasPullbacks A] {B : Type*} [Category B] [HasPullbacks B]
    {F G : PrelaxDoubleFunctor (SpanDbl A) (SpanDbl B)} (h : F = G)
    {a b : SpanDbl A} (m : Loose a b) :
    FramedHom.hom ((eqToHom h).appLoose m) =
      eqToHom (congrArg (fun K ↦ (K.mapLoose m).apex) h) := by
  subst h; rfl

private noncomputable def mapPrelaxUnit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    PrelaxDoubleFunctor.id (SpanDbl C) ⟶ (mapPrelax L).comp (mapPrelax R) :=
  eqToHom (mapPrelax_id (C := C)).symm ≫ (mapNatTrans adj.unit).toPrelaxTightTrans ≫
    eqToHom (mapPrelax_comp L R)

private noncomputable def mapPrelaxCounit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelax R).comp (mapPrelax L) ⟶ PrelaxDoubleFunctor.id (SpanDbl D) :=
  eqToHom (mapPrelax_comp R L).symm ≫ (mapNatTrans adj.counit).toPrelaxTightTrans ≫
    eqToHom (mapPrelax_id (C := D))

private theorem mapPrelaxUnit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (a : SpanDbl C) :
    ((mapPrelaxUnit adj).app a).hom = adj.unit.app a.of :=
  eq_of_heq <|
    (heq_of_eq (InducedCategory.comp_hom _ _)).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (prelax_eqToHom_app_hom _ a)
      (InducedCategory.comp_hom _ _))).trans <|
    (eqToHom_comp_heq _ _).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (mapNatTrans_app_hom adj.unit a)
      (prelax_eqToHom_app_hom _ a))).trans <|
    (comp_eqToHom_heq _ _)

private theorem mapPrelaxUnit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom ((mapPrelaxUnit adj).appLoose m) = adj.unit.app m.apex :=
  eq_of_heq <|
    (heq_of_eq (vcomp_hom _ _ _ _)).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (prelax_eqToHom_appLoose_hom _ m) (vcomp_hom _ _ _ _))).trans <|
    (eqToHom_comp_heq _ _).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (mapNatTrans_appLoose_hom adj.unit m)
      (prelax_eqToHom_appLoose_hom _ m))).trans <|
    (comp_eqToHom_heq _ _)

private theorem mapPrelaxCounit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (b : SpanDbl D) :
    ((mapPrelaxCounit adj).app b).hom = adj.counit.app b.of :=
  eq_of_heq <|
    (heq_of_eq (InducedCategory.comp_hom _ _)).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (prelax_eqToHom_app_hom _ b)
      (InducedCategory.comp_hom _ _))).trans <|
    (eqToHom_comp_heq _ _).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (mapNatTrans_app_hom adj.counit b)
      (prelax_eqToHom_app_hom _ b))).trans <|
    (comp_eqToHom_heq _ _)

private theorem mapPrelaxCounit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {c d : SpanDbl D} (n : Loose c d) :
    FramedHom.hom ((mapPrelaxCounit adj).appLoose n) = adj.counit.app n.apex :=
  eq_of_heq <|
    (heq_of_eq (vcomp_hom _ _ _ _)).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (prelax_eqToHom_appLoose_hom _ n) (vcomp_hom _ _ _ _))).trans <|
    (eqToHom_comp_heq _ _).trans <|
    (heq_of_eq (congrArg₂ (· ≫ ·) (mapNatTrans_appLoose_hom adj.counit n)
      (prelax_eqToHom_appLoose_hom _ n))).trans <|
    (comp_eqToHom_heq _ _)

private theorem mapPrelax_left_triangle₀ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (a : SpanDbl C) :
    (mapPrelax L).map ((mapPrelaxUnit adj).app a) ≫
      (mapPrelaxCounit adj).app ((mapPrelax L).obj a) = 𝟙 ((mapPrelax L).obj a) :=
  InducedCategory.hom_ext <|
    (InducedCategory.comp_hom _ _).trans <|
    (congrArg₂ (· ≫ ·)
      ((mapPrelax_map_hom L _).trans (congrArg L.map (mapPrelaxUnit_app_hom adj a)))
      (mapPrelaxCounit_app_hom adj _)).trans <|
    (adj.left_triangle_components a.of).trans (InducedCategory.id_hom _).symm

private theorem mapPrelax_right_triangle₀ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (b : SpanDbl D) :
    (mapPrelaxUnit adj).app ((mapPrelax R).obj b) ≫
      (mapPrelax R).map ((mapPrelaxCounit adj).app b) = 𝟙 ((mapPrelax R).obj b) :=
  InducedCategory.hom_ext <|
    (InducedCategory.comp_hom _ _).trans <|
    (congrArg₂ (· ≫ ·)
      (mapPrelaxUnit_app_hom adj _)
      ((mapPrelax_map_hom R _).trans (congrArg R.map (mapPrelaxCounit_app_hom adj b)))).trans <|
    (adj.right_triangle_components b.of).trans (InducedCategory.id_hom _).symm

private theorem mapPrelax_left_triangle₁ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {a b : SpanDbl C} (m : Loose a b) :
    vcomp ((mapPrelax L).mapCell ((mapPrelaxUnit adj).appLoose m))
      ((mapPrelaxCounit adj).appLoose ((mapPrelax L).mapLoose m))
      (mapPrelax_left_triangle₀ adj a) (mapPrelax_left_triangle₀ adj b) =
      cellId ((mapPrelax L).mapLoose m) :=
  cell_ext <|
    (vcomp_hom _ _ _ _).trans <|
    (congrArg₂ (· ≫ ·)
      ((mapPrelax_mapCell_hom L _).trans (congrArg L.map (mapPrelaxUnit_appLoose_hom adj m)))
      (mapPrelaxCounit_appLoose_hom adj _)).trans <|
    (adj.left_triangle_components m.apex).trans (cellId_hom ((mapPrelax L).mapLoose m)).symm

private theorem mapPrelax_right_triangle₁ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {c d : SpanDbl D} (n : Loose c d) :
    vcomp ((mapPrelaxUnit adj).appLoose ((mapPrelax R).mapLoose n))
      ((mapPrelax R).mapCell ((mapPrelaxCounit adj).appLoose n))
      (mapPrelax_right_triangle₀ adj c) (mapPrelax_right_triangle₀ adj d) =
      cellId ((mapPrelax R).mapLoose n) :=
  cell_ext <|
    (vcomp_hom _ _ _ _).trans <|
    (congrArg₂ (· ≫ ·)
      (mapPrelaxUnit_appLoose_hom adj _)
      ((mapPrelax_mapCell_hom R _).trans
        (congrArg R.map (mapPrelaxCounit_appLoose_hom adj n)))).trans <|
    (adj.right_triangle_components n.apex).trans (cellId_hom ((mapPrelax R).mapLoose n)).symm

/-- An ordinary adjunction `L ⊣ R` induces a prelax adjunction between `mapPrelax L` and
`mapPrelax R`. -/
noncomputable def mapPrelaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    PrelaxAdjunction (mapPrelax L) (mapPrelax R) :=
  PrelaxAdjunction.ofPrelaxTightTrans (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj)
    (mapPrelax_left_triangle₀ adj) (mapPrelax_right_triangle₀ adj)
    (mapPrelax_left_triangle₁ adj) (mapPrelax_right_triangle₁ adj)

@[simp]
theorem mapPrelaxAdjunction_adj₀_unit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (a : SpanDbl C) :
    ((mapPrelaxAdjunction adj).adj₀.unit.app a).hom = adj.unit.app a.of := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₀_unit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj)]
  exact mapPrelaxUnit_app_hom adj a

@[simp]
theorem mapPrelaxAdjunction_adj₀_counit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (b : SpanDbl D) :
    ((mapPrelaxAdjunction adj).adj₀.counit.app b).hom = adj.counit.app b.of := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₀_counit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj)]
  exact mapPrelaxCounit_app_hom adj b

@[simp]
theorem mapPrelaxAdjunction_adj₁_unit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (X : LooseArrow (SpanDbl C)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.unit.app X).cell =
      adj.unit.app X.loose.apex := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₁_unit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj), PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact mapPrelaxUnit_appLoose_hom adj X.loose

@[simp]
theorem mapPrelaxAdjunction_adj₁_counit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (Y : LooseArrow (SpanDbl D)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.counit.app Y).cell =
      adj.counit.app Y.loose.apex := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₁_counit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj), PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact mapPrelaxCounit_appLoose_hom adj Y.loose

@[simp]
theorem mapPrelaxAdjunction_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).unit =
      eqToHom (mapPrelax_id (C := C)).symm ≫ (mapNatTrans adj.unit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_comp L R) :=
  PrelaxAdjunction.ofPrelaxTightTrans_unit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj)

@[simp]
theorem mapPrelaxAdjunction_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).counit =
      eqToHom (mapPrelax_comp R L).symm ≫ (mapNatTrans adj.counit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_id (C := D)) :=
  PrelaxAdjunction.ofPrelaxTightTrans_counit (mapPrelax L) (mapPrelax R)
    (mapPrelaxUnit adj) (mapPrelaxCounit adj) (mapPrelax_left_triangle₀ adj)
    (mapPrelax_right_triangle₀ adj) (mapPrelax_left_triangle₁ adj)
    (mapPrelax_right_triangle₁ adj)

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

private theorem mateEquiv_symm_app_cell_hom {A B : Type*} [Category A] [Category B]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {G : A ⥤ LooseArrow (SpanDbl C)} {H : B ⥤ LooseArrow (SpanDbl D)}
    (β : TwoSquare R₁ H G (mapPrelax R).mapLooseArrow) (x : A) :
    (((mateEquiv adj₁ (mapPrelaxAdjunction adj).adj₁).symm β).app x).cell.hom =
      L.map ((G.map (adj₁.unit.app x)).cell.hom ≫ (β.app (L₁.obj x)).cell.hom) ≫
        adj.counit.app (H.obj (L₁.obj x)).loose.apex := by
  have h :
      ((mateEquiv adj₁ (mapPrelaxAdjunction adj).adj₁).symm β).app x =
        (mapPrelax L).mapLooseArrow.map (G.map (adj₁.unit.app x)) ≫
          (mapPrelax L).mapLooseArrow.map (β.app (L₁.obj x)) ≫
          (mapPrelaxAdjunction adj).adj₁.counit.app (H.obj (L₁.obj x)) := by
    simp only [mateEquiv_symm_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.id_obj, Functor.comp_obj,
      Functor.comp_map, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [h, LooseArrow.comp_cell, LooseArrow.comp_cell, vcomp_hom, vcomp_hom,
    PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxDoubleFunctor.mapLooseArrow_map]
  simp only [mapPrelax_mapCell_hom, mapPrelaxAdjunction_adj₁_counit_app_cell_hom, L.map_comp]
  exact (Category.assoc _ _ _).symm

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
  have hmate := mateEquiv_symm_app_cell_hom adj (mapPrelaxAdjunction adj).adj₀
    (G := unit (SpanDbl C)) (H := unit (SpanDbl D)) (mapPseudo R).toLax.mapUnitNatTrans a
  rw [PseudoDoubleCategory.unit_map, unitCell_hom, mapPrelaxAdjunction_adj₀_unit_app_hom,
    LaxDoubleFunctor.mapUnitNatTrans_app, PseudoDoubleFunctor.toLax_mapUnit,
    mapPseudo_mapUnit_hom_hom] at hmate
  rw [OplaxDoubleFunctor.mapUnitNatTrans_app, mapOplax_mapUnit_hom]
  exact (hmate.trans
    ((congrArg (fun k ↦ L.map k ≫ adj.counit.app (L.obj a.of))
        (Category.comp_id (adj.unit.app a.of))).trans
      (adj.left_triangle_components a.of))).symm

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
  have hmate := mateEquiv_symm_app_cell_hom adj (mapPrelaxAdjunction adj).adjPair
    (G := hcompFunctor (SpanDbl C)) (H := hcompFunctor (SpanDbl D))
    (mapPseudo R).toLax.mapCompNatTrans X
  rw [hcompFunctor_map, PrelaxAdjunction.adjPair_unit_app,
    LaxDoubleFunctor.mapCompNatTrans_app, PseudoDoubleFunctor.toLax_mapComp] at hmate
  exact hmate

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

private theorem tightTransToOplax_mapPseudoNatTrans_heq {A B : Type u} [Category.{v} A]
    [Category.{v} B] [HasPullbacks A] [HasPullbacks B] {F G : A ⥤ B}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) :
    HEq (PseudoDoubleFunctor.tightTransToOplax (mapPseudoNatTrans α)) (mapNatTrans α) := by
  have hHeq : ∀ {F₁ F₂ G₁ G₂ : OplaxDoubleFunctor (SpanDbl A) (SpanDbl B)}
      (_ : F₁ = F₂) (_ : G₁ = G₂) {τ : OplaxTightTrans F₁ G₁} {σ : OplaxTightTrans F₂ G₂},
      HEq τ.toPrelaxTightTrans σ.toPrelaxTightTrans → HEq τ σ := by
    rintro _ _ _ _ rfl rfl τ σ h
    exact heq_of_eq (OplaxTightTrans.ext_toPrelax (eq_of_heq h))
  exact hHeq (mapPseudo_toOplax F) (mapPseudo_toOplax G)
    (heq_of_eq ((PseudoDoubleFunctor.tightTransToOplax_toPrelaxTightTrans _).trans
      (mapPseudoNatTrans_toPrelaxTightTrans α)))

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
  have hToOplax : ∀ {D' E' : DblCat.{u, v, max u v, v}} {F₁ F₂ G₁ G₂ : D' ⟶ E'}
      (_ : F₁ = F₂) (_ : G₁ = G₂) {τ : F₁ ⟶ G₁} {σ : F₂ ⟶ G₂},
      HEq τ σ → HEq (PseudoDoubleFunctor.tightTransToOplax τ)
        (PseudoDoubleFunctor.tightTransToOplax σ) := by
    rintro D' E' _ _ _ _ rfl rfl τ σ h; cases eq_of_heq h; exact HEq.rfl
  refine (Bicategory.Adjunction.heq_iff_unit_counit rfl rfl (heq_of_eq hL) (heq_of_eq hR) _ _).2 ?_
  constructor
  · have h1 : HEq (DblCat.toOplax.mapAdjunction (mapPseudoAdjunction adj)).unit
        (PseudoDoubleFunctor.tightTransToOplax (mapPseudoAdjunction adj).unit) := by
      rw [StrictPseudofunctor.mapAdjunction_unit', DblCat.toOplax_map₂]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    have h2 : HEq (mapPseudoAdjunction adj).unit (mapPseudoNatTrans adj.unit) := by
      rw [mapPseudoAdjunction_unit]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    have h4 : HEq (mapNatTrans adj.unit) (mapOplaxAdjunction adj).unit := by
      rw [mapOplaxAdjunction_unit]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    exact h1.trans <|
      (hToOplax (mapPseudo_id (C := C)).symm (mapPseudo_comp L R).symm h2).trans <|
      (tightTransToOplax_mapPseudoNatTrans_heq adj.unit).trans h4
  · have h1 : HEq (DblCat.toOplax.mapAdjunction (mapPseudoAdjunction adj)).counit
        (PseudoDoubleFunctor.tightTransToOplax (mapPseudoAdjunction adj).counit) := by
      rw [StrictPseudofunctor.mapAdjunction_counit', DblCat.toOplax_map₂]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    have h2 : HEq (mapPseudoAdjunction adj).counit (mapPseudoNatTrans adj.counit) := by
      rw [mapPseudoAdjunction_counit]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    have h4 : HEq (mapNatTrans adj.counit) (mapOplaxAdjunction adj).counit := by
      rw [mapOplaxAdjunction_counit]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    exact h1.trans <|
      (hToOplax (mapPseudo_comp R L).symm (mapPseudo_id (C := D)).symm h2).trans <|
      (tightTransToOplax_mapPseudoNatTrans_heq adj.counit).trans h4

end PseudoAdjunction

end TauCeti.SpanDbl
