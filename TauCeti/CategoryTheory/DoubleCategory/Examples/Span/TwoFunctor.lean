/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Transformation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Doctrinal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Oplax
public import Mathlib.CategoryTheory.Adjunction.Limits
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

private noncomputable def pullbackCat (C : Type u) [Category.{v} C] [HasPullbacks C] :
    Bicategory.InducedBicategory Cat.{v, u}
      (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u}) :=
  ⟨Cat.of C, ‹_›⟩

private noncomputable def inducedCatAdj {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    @Bicategory.Adjunction
      (Bicategory.InducedBicategory Cat.{v, u}
        (Subtype.val : { C : Cat.{v, u} // HasPullbacks C } → Cat.{v, u})) _
      (pullbackCat C) (pullbackCat D)
      (Bicategory.InducedBicategory.mkHom L.toCatHom)
      (Bicategory.InducedBicategory.mkHom R.toCatHom) where
  unit := Bicategory.InducedBicategory.mkHom₂ adj.toCat.unit
  counit := Bicategory.InducedBicategory.mkHom₂ adj.toCat.counit
  left_triangle := Bicategory.InducedBicategory.hom₂_ext adj.toCat.left_triangle
  right_triangle := Bicategory.InducedBicategory.hom₂_ext adj.toCat.right_triangle

/-- An adjunction between categories with pullbacks induces an adjunction between their span
double categories in `DblCatOplax` via `toDblCatOplax`. -/
noncomputable def mapOplaxAdjunction {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    Bicategory.Adjunction (a := DblCatOplax.of (SpanDbl C)) (b := DblCatOplax.of (SpanDbl D))
      (mapOplax L) (mapOplax R) :=
  (toDblCatOplax.{u, v}).mapAdjunction (inducedCatAdj adj)

@[simp]
theorem mapOplaxAdjunction_unit {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxAdjunction adj).unit =
      eqToHom (mapOplax_id (C := C)).symm ≫ mapNatTrans adj.unit ≫
        eqToHom (mapOplax_comp L R) := by
  rw [mapOplaxAdjunction, StrictPseudofunctor.mapAdjunction_unit', toDblCatOplax_map₂]
  -- `toDblCatOplax.map_id`/`map_comp` reduce definitionally to `mapOplax_id`/`mapOplax_comp`,
  -- and `(inducedCatAdj adj).unit.hom.toNatTrans` reduces to `adj.unit`.
  rfl

@[simp]
theorem mapOplaxAdjunction_counit {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxAdjunction adj).counit =
      eqToHom (mapOplax_comp R L).symm ≫ mapNatTrans adj.counit ≫
        eqToHom (mapOplax_id (C := D)) := by
  rw [mapOplaxAdjunction, StrictPseudofunctor.mapAdjunction_counit', toDblCatOplax_map₂]
  -- `toDblCatOplax.map_id`/`map_comp` reduce definitionally to `mapOplax_id`/`mapOplax_comp`,
  -- and `(inducedCatAdj adj).counit.hom.toNatTrans` reduces to `adj.counit`.
  rfl

end TwoFunctor

section OplaxLax

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]

private noncomputable def mapPrelaxUnit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    PrelaxDoubleFunctor.id (SpanDbl C) ⟶ (mapPrelax L).comp (mapPrelax R) :=
  eqToHom (mapPrelax_id (C := C)).symm ≫ (mapNatTrans adj.unit).toPrelaxTightTrans ≫
    eqToHom (mapPrelax_comp L R)

private noncomputable def mapPrelaxCounit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelax R).comp (mapPrelax L) ⟶ PrelaxDoubleFunctor.id (SpanDbl D) :=
  eqToHom (mapPrelax_comp R L).symm ≫ (mapNatTrans adj.counit).toPrelaxTightTrans ≫
    eqToHom (mapPrelax_id (C := D))

private theorem prelax_conj_app_hom
    {F F' G G' : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
    (hF : F = F') (hG : G' = G) (τ : F' ⟶ G') (a : SpanDbl C) :
    HEq (((eqToHom hF ≫ τ ≫ eqToHom hG).app a).hom) ((τ.app a).hom) := by
  subst hF hG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact HEq.rfl

private theorem prelax_conj_appLoose_hom
    {F F' G G' : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
    (hF : F = F') (hG : G' = G) (τ : F' ⟶ G') {a b : SpanDbl C} (m : Loose a b) :
    HEq (FramedHom.hom ((eqToHom hF ≫ τ ≫ eqToHom hG).appLoose m))
      (FramedHom.hom (τ.appLoose m)) := by
  subst hF hG
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem mapPrelaxUnit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (a : SpanDbl C) :
    ((mapPrelaxUnit adj).app a).hom = adj.unit.app a.of :=
  eq_of_heq <|
    (prelax_conj_app_hom _ _ (mapNatTrans adj.unit).toPrelaxTightTrans a).trans
      (heq_of_eq (mapNatTrans_app_hom adj.unit a))

private theorem mapPrelaxUnit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom ((mapPrelaxUnit adj).appLoose m) = adj.unit.app m.apex :=
  eq_of_heq <|
    (prelax_conj_appLoose_hom _ _ (mapNatTrans adj.unit).toPrelaxTightTrans m).trans
      (heq_of_eq (mapNatTrans_appLoose_hom adj.unit m))

private theorem mapPrelaxCounit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (b : SpanDbl D) :
    ((mapPrelaxCounit adj).app b).hom = adj.counit.app b.of :=
  eq_of_heq <|
    (prelax_conj_app_hom _ _ (mapNatTrans adj.counit).toPrelaxTightTrans b).trans
      (heq_of_eq (mapNatTrans_app_hom adj.counit b))

private theorem mapPrelaxCounit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {c d : SpanDbl D} (n : Loose c d) :
    FramedHom.hom ((mapPrelaxCounit adj).appLoose n) = adj.counit.app n.apex :=
  eq_of_heq <|
    (prelax_conj_appLoose_hom _ _ (mapNatTrans adj.counit).toPrelaxTightTrans n).trans
      (heq_of_eq (mapNatTrans_appLoose_hom adj.counit n))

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
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₀_unit]
  exact mapPrelaxUnit_app_hom adj a

@[simp]
theorem mapPrelaxAdjunction_adj₀_counit_app_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (b : SpanDbl D) :
    ((mapPrelaxAdjunction adj).adj₀.counit.app b).hom = adj.counit.app b.of := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₀_counit]
  exact mapPrelaxCounit_app_hom adj b

@[simp]
theorem mapPrelaxAdjunction_adj₁_unit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (X : LooseArrow (SpanDbl C)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.unit.app X).cell =
      adj.unit.app X.loose.apex := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₁_unit, PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact mapPrelaxUnit_appLoose_hom adj X.loose

@[simp]
theorem mapPrelaxAdjunction_adj₁_counit_app_cell_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (Y : LooseArrow (SpanDbl D)) :
    FramedHom.hom ((mapPrelaxAdjunction adj).adj₁.counit.app Y).cell =
      adj.counit.app Y.loose.apex := by
  dsimp only [mapPrelaxAdjunction]
  rw [PrelaxAdjunction.ofPrelaxTightTrans_adj₁_counit, PrelaxTightTrans.toLooseArrowNatTrans_app]
  exact mapPrelaxCounit_appLoose_hom adj Y.loose

@[simp]
theorem mapPrelaxAdjunction_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).unit =
      eqToHom (mapPrelax_id (C := C)).symm ≫ (mapNatTrans adj.unit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_comp L R) :=
  PrelaxAdjunction.ofPrelaxTightTrans_unit ..

@[simp]
theorem mapPrelaxAdjunction_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapPrelaxAdjunction adj).counit =
      eqToHom (mapPrelax_comp R L).symm ≫ (mapNatTrans adj.counit).toPrelaxTightTrans ≫
        eqToHom (mapPrelax_id (C := D)) :=
  PrelaxAdjunction.ofPrelaxTightTrans_counit ..

theorem mapPrelaxAdjunction_unit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom ((mapPrelaxAdjunction adj).unit.appLoose m) = adj.unit.app m.apex := by
  rw [mapPrelaxAdjunction, PrelaxAdjunction.ofPrelaxTightTrans_unit]
  exact mapPrelaxUnit_appLoose_hom adj m

theorem mapPrelaxAdjunction_counit_appLoose_hom {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {c d : SpanDbl D} (n : Loose c d) :
    FramedHom.hom ((mapPrelaxAdjunction adj).counit.appLoose n) = adj.counit.app n.apex := by
  rw [mapPrelaxAdjunction, PrelaxAdjunction.ofPrelaxTightTrans_counit]
  exact mapPrelaxCounit_appLoose_hom adj n

omit [HasPullbacks C] [HasPullbacks D] in
private theorem map_comp_counit_comp_eq_map {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {W X : C} {Y : D} (k : W ⟶ R.obj Y) (p : Y ⟶ L.obj X) (q : W ⟶ X)
    (h : k ≫ R.map p = q ≫ adj.unit.app X) :
    L.map k ≫ adj.counit.app Y ≫ p = L.map q := by
  have hnat : adj.counit.app Y ≫ p = L.map (R.map p) ≫ adj.counit.app (L.obj X) :=
    (adj.counit.naturality p).symm
  rw [hnat, ← L.map_comp_assoc, h, L.map_comp_assoc, adj.left_triangle_components,
    Category.comp_id]

private theorem mapOplax_mapComp_hom_πₗ (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapOplax F).mapComp m n) ≫
        SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
          ((mapOplax F).mapLoose m) ((mapOplax F).mapLoose n) =
      F.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) := by
  rw [mapOplax_mapComp_hom]
  exact SpanBicat.mapComp_hom_πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
    (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤) F le_top le_top m n

private theorem mapOplax_mapComp_hom_πᵣ (F : C ⥤ D) {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapOplax F).mapComp m n) ≫
        SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
          ((mapOplax F).mapLoose m) ((mapOplax F).mapLoose n) =
      F.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) := by
  rw [mapOplax_mapComp_hom]
  exact SpanBicat.mapComp_hom_πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩)
    (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤) F le_top le_top m n

private theorem mapPseudo_mapComp_hom_hom_πₗ_dbl (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πₗ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        ((mapOplax F).mapLoose m) ((mapOplax F).mapLoose n) :=
  mapPseudo_mapComp_hom_hom_πₗ F m n

private theorem mapPseudo_mapComp_hom_hom_πᵣ_dbl (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] {a b c : SpanDbl C}
    (m : Loose a b) (n : Loose b c) :
    FramedHom.hom ((mapPseudo F).mapComp m n).hom ≫
        F.map (SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) m n) =
      SpanBicat.πᵣ (X := ⟨F.obj a.of⟩) (Y := ⟨F.obj b.of⟩) (Z := ⟨F.obj c.of⟩)
        ((mapOplax F).mapLoose m) ((mapOplax F).mapLoose n) :=
  mapPseudo_mapComp_hom_hom_πᵣ F m n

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

private theorem mateEquiv_mapUnitNatTrans_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R] :
    mateEquiv (mapPrelaxAdjunction adj).adj₀ (mapPrelaxAdjunction adj).adj₁
        (mapOplax L).mapUnitNatTrans =
      (mapPseudo R).toLax.mapUnitNatTrans := by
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
          ((mapOplax L).mapLoose X.fstLoose ⊙ (mapOplax L).mapLoose X.sndLoose).apex := by
  have hmate := mateEquiv_symm_app_cell_hom adj (mapPrelaxAdjunction adj).adjPair
    (G := hcompFunctor (SpanDbl C)) (H := hcompFunctor (SpanDbl D))
    (mapPseudo R).toLax.mapCompNatTrans X
  rw [hcompFunctor_map, PrelaxAdjunction.adjPair_unit_app,
    LaxDoubleFunctor.mapCompNatTrans_app, PseudoDoubleFunctor.toLax_mapComp] at hmate
  exact hmate

private theorem mate_mapComp_proj_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R]
    (X : LooseArrow.ComposablePair (SpanDbl C)) {Z : C}
    (p : ((mapOplax L).mapLoose X.fstLoose ⊙ (mapOplax L).mapLoose X.sndLoose).apex ⟶
      L.obj Z)
    (pR : ((mapPrelax R).mapLoose ((mapOplax L).mapLoose X.fstLoose) ⊙
      (mapPrelax R).mapLoose ((mapOplax L).mapLoose X.sndLoose)).apex ⟶ R.obj (L.obj Z))
    (q : (X.fstLoose ⊙ X.sndLoose).apex ⟶ Z)
    (hOplax : FramedHom.hom ((mapOplax L).mapComp X.fstLoose X.sndLoose) ≫ p = L.map q)
    (hPseudo : FramedHom.hom ((mapPseudo R).mapComp ((mapOplax L).mapLoose X.fstLoose)
      ((mapOplax L).mapLoose X.sndLoose)).hom ≫ R.map p = pR)
    (hHcomp : FramedHom.hom (hcomp ((mapPrelaxAdjunction adj).unit.appLoose X.fstLoose)
      ((mapPrelaxAdjunction adj).unit.appLoose X.sndLoose)) ≫ pR = q ≫ adj.unit.app Z) :
    ((mapOplax L).mapCompNatTrans.app X).cell.hom ≫ p =
      (((mateEquiv (mapPrelaxAdjunction adj).adjPair (mapPrelaxAdjunction adj).adj₁).symm
        (mapPseudo R).toLax.mapCompNatTrans).app X).cell.hom ≫ p := by
  rw [OplaxDoubleFunctor.mapCompNatTrans_app]
  dsimp only
  refine hOplax.trans ?_
  rw [mateEquiv_mapCompNatTrans_cell_hom]
  dsimp only [PrelaxDoubleFunctor.mapComposablePair]
  refine (map_comp_counit_comp_eq_map adj _ _ _ ?_).symm.trans (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).trans ((congrArg _ hPseudo).trans hHcomp)

private theorem mateEquiv_mapCompNatTrans_aux {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan R] :
    mateEquiv (mapPrelaxAdjunction adj).adjPair (mapPrelaxAdjunction adj).adj₁
        (mapOplax L).mapCompNatTrans =
      (mapPseudo R).toLax.mapCompNatTrans := by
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
  · refine mate_mapComp_proj_aux adj X _ _ _
      (mapOplax_mapComp_hom_πₗ L X.fstLoose X.sndLoose)
      (mapPseudo_mapComp_hom_hom_πₗ_dbl R ((mapOplax L).mapLoose X.fstLoose)
        ((mapOplax L).mapLoose X.sndLoose)) ?_
    refine (hcomp_hom_πₗ _ _).trans (congrArg _ (mapPrelaxAdjunction_unit_appLoose_hom adj _))
  · refine mate_mapComp_proj_aux adj X _ _ _
      (mapOplax_mapComp_hom_πᵣ L X.fstLoose X.sndLoose)
      (mapPseudo_mapComp_hom_hom_πᵣ_dbl R ((mapOplax L).mapLoose X.fstLoose)
        ((mapOplax L).mapLoose X.sndLoose)) ?_
    refine (hcomp_hom_πᵣ _ _).trans (congrArg _ (mapPrelaxAdjunction_unit_appLoose_hom adj _))

/-- An ordinary adjunction `L ⊣ R` induces an oplax–lax adjunction between `mapOplax L` and
`(mapPseudo R).toLax` (using that the right adjoint `R` preserves pullbacks). -/
noncomputable def mapOplaxLaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    OplaxLaxAdjunction (mapOplax L)
      (@mapPseudo D _ _ C _ _ R adj.rightAdjoint_preservesLimits.preservesLimitsOfShape).toLax where
  toPrelaxAdjunction := mapPrelaxAdjunction adj
  mateEquiv_mapUnitNatTrans :=
    have := adj.isRightAdjoint
    mateEquiv_mapUnitNatTrans_aux adj
  mateEquiv_mapCompNatTrans :=
    have := adj.isRightAdjoint
    mateEquiv_mapCompNatTrans_aux adj

@[simp]
theorem mapOplaxLaxAdjunction_toPrelaxAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (mapOplaxLaxAdjunction adj).toPrelaxAdjunction = mapPrelaxAdjunction adj :=
  (rfl)

end OplaxLax

section PseudoAdjunction

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks C] [HasPullbacks D]

/-- An adjunction `L ⊣ R` between categories with pullbacks whose left adjoint `L` preserves
pullbacks induces an adjunction `mapPseudo L ⊣ mapPseudo R` of span double categories in
`DblCat`. -/
noncomputable def mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    Bicategory.Adjunction (a := DblCat.of (SpanDbl C)) (b := DblCat.of (SpanDbl D))
      (mapPseudo L)
      (@mapPseudo D _ _ C _ _ R adj.rightAdjoint_preservesLimits.preservesLimitsOfShape) :=
  haveI := adj.isRightAdjoint
  DblCat.adjunctionOfOplaxLax ((mapPseudo_toOplax L).symm ▸ mapOplaxLaxAdjunction adj)

private theorem mapPseudoOplaxLax_proj_heq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] [PreservesLimitsOfShape WalkingCospan R]
    {β : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D) →
         PrelaxDoubleFunctor (SpanDbl D) (SpanDbl C) → Sort*}
    (f : ∀ {F : PrelaxDoubleFunctor (SpanDbl C) (SpanDbl D)}
      {G : PrelaxDoubleFunctor (SpanDbl D) (SpanDbl C)}, PrelaxAdjunction F G → β F G) :
    HEq (f ((mapPseudo_toOplax L).symm ▸ mapOplaxLaxAdjunction adj :
        OplaxLaxAdjunction (mapPseudo L).toOplax (mapPseudo R).toLax).toPrelaxAdjunction)
      (f (mapPrelaxAdjunction adj)) := by
  have hcast : ∀ {F₁ F₂ : OplaxDoubleFunctor (SpanDbl C) (SpanDbl D)} (h : F₁ = F₂)
      (A : OplaxLaxAdjunction F₁ (mapPseudo R).toLax),
      HEq (f (h ▸ A : OplaxLaxAdjunction F₂ (mapPseudo R).toLax).toPrelaxAdjunction)
        (f A.toPrelaxAdjunction) := by
    rintro _ _ rfl _; exact HEq.rfl
  exact (hcast (mapPseudo_toOplax L).symm (mapOplaxLaxAdjunction adj)).trans
    (heq_of_eq (congrArg f (mapOplaxLaxAdjunction_toPrelaxAdjunction adj)))

@[simp]
theorem mapPseudoAdjunction_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).unit =
      let := adj.isRightAdjoint
      eqToHom (mapPseudo_id (C := C)).symm ≫ mapPseudoNatTrans adj.unit ≫
        eqToHom (mapPseudo_comp L R) := by
  have := adj.isRightAdjoint
  apply LaxTightTrans.ext_toPrelax
  rw [mapPseudoAdjunction, DblCat.adjunctionOfOplaxLax_unit,
    OplaxLaxAdjunction.pseudoUnit_toPrelaxTightTrans]
  refine (eq_of_heq (mapPseudoOplaxLax_proj_heq adj (fun A ↦ A.unit))).trans ?_
  rw [mapPrelaxAdjunction_unit]
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).trans
    (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

@[simp]
theorem mapPseudoAdjunction_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).counit =
      let := adj.isRightAdjoint
      eqToHom (mapPseudo_comp R L).symm ≫ mapPseudoNatTrans adj.counit ≫
        eqToHom (mapPseudo_id (C := D)) := by
  have := adj.isRightAdjoint
  apply LaxTightTrans.ext_toPrelax
  rw [mapPseudoAdjunction, DblCat.adjunctionOfOplaxLax_counit,
    OplaxLaxAdjunction.pseudoCounit_toPrelaxTightTrans]
  refine (eq_of_heq (mapPseudoOplaxLax_proj_heq adj (fun A ↦ A.counit))).trans ?_
  rw [mapPrelaxAdjunction_counit]
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).trans
    (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

@[simp]
theorem toTight_mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).toTight = (mapPrelaxAdjunction adj).adj₀ := by
  have := adj.isRightAdjoint
  rw [mapPseudoAdjunction, DblCat.toTight_adjunctionOfOplaxLax]
  exact eq_of_heq (mapPseudoOplaxLax_proj_heq adj (fun A ↦ A.adj₀))

@[simp]
theorem toLooseArrow_mapPseudoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    (mapPseudoAdjunction adj).toLooseArrow = (mapPrelaxAdjunction adj).adj₁ := by
  have := adj.isRightAdjoint
  rw [mapPseudoAdjunction, DblCat.toLooseArrow_adjunctionOfOplaxLax]
  exact eq_of_heq (mapPseudoOplaxLax_proj_heq adj (fun A ↦ A.adj₁))

/-- The oplax–lax adjunction underlying `mapPseudoAdjunction adj` agrees heterogeneously with
`mapOplaxLaxAdjunction adj`. -/
theorem toOplaxLax_mapPseudoAdjunction_heq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    HEq (mapPseudoAdjunction adj).toOplaxLax (mapOplaxLaxAdjunction adj) := by
  have := adj.isRightAdjoint
  rw [mapPseudoAdjunction]
  let A : OplaxLaxAdjunction (mapPseudo L).toOplax (mapPseudo R).toLax :=
    (mapPseudo_toOplax L).symm ▸ mapOplaxLaxAdjunction adj
  have h := (DblCat.oplaxLaxAdjunctionEquiv
    (D := DblCat.of (SpanDbl C)) (E := DblCat.of (SpanDbl D))
    (mapPseudo L) (mapPseudo R)).symm_apply_apply A
  rw [DblCat.oplaxLaxAdjunctionEquiv_apply, DblCat.oplaxLaxAdjunctionEquiv_symm_apply] at h
  dsimp only [A] at h
  have hcast : ∀ {F₁ F₂ : OplaxDoubleFunctor (SpanDbl C) (SpanDbl D)} (hF : F₁ = F₂)
      (B : OplaxLaxAdjunction F₁ (mapPseudo R).toLax), HEq (hF ▸ B) B := by
    rintro _ _ rfl _; exact HEq.rfl
  exact (heq_of_eq h).trans (hcast (mapPseudo_toOplax L).symm (mapOplaxLaxAdjunction adj))

/-- Viewing `mapPseudoAdjunction adj` in `DblCatOplax` via `DblCat.toOplax` agrees
heterogeneously with `mapOplaxAdjunction adj`. -/
theorem toOplax_mapAdjunction_mapPseudoAdjunction_heq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    HEq (DblCat.toOplax.mapAdjunction (mapPseudoAdjunction adj))
      (mapOplaxAdjunction adj) := by
  have := adj.isRightAdjoint
  have hAdj : ∀ {f₁ f₂ : DblCatOplax.of (SpanDbl C) ⟶ DblCatOplax.of (SpanDbl D)}
      {g₁ g₂ : DblCatOplax.of (SpanDbl D) ⟶ DblCatOplax.of (SpanDbl C)}
      (_ : f₁ = f₂) (_ : g₁ = g₂)
      {A₁ : Bicategory.Adjunction f₁ g₁} {A₂ : Bicategory.Adjunction f₂ g₂},
      HEq A₁.unit A₂.unit → HEq A₁ A₂ := by
    rintro _ _ _ _ rfl rfl A₁ A₂ hu
    exact heq_of_eq (Bicategory.Adjunction.ext_of_unit (eq_of_heq hu))
  have hToOplax : ∀ {D' E' : DblCat.{u, v, max u v, v}} {F₁ F₂ G₁ G₂ : D' ⟶ E'}
      (_ : F₁ = F₂) (_ : G₁ = G₂) {τ : F₁ ⟶ G₁} {σ : F₂ ⟶ G₂},
      HEq τ σ → HEq (PseudoDoubleFunctor.tightTransToOplax τ)
        (PseudoDoubleFunctor.tightTransToOplax σ) := by
    rintro D' E' _ _ _ _ rfl rfl τ σ h; cases eq_of_heq h; exact HEq.rfl
  refine hAdj (mapPseudo_toOplax L) (mapPseudo_toOplax R) ?_
  have h1 : HEq (DblCat.toOplax.mapAdjunction (mapPseudoAdjunction adj)).unit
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

end PseudoAdjunction

end TauCeti.SpanDbl
