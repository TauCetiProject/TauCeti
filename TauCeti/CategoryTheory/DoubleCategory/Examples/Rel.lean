/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.Logic.Relation
public import TauCeti.CategoryTheory.Bicategory.Truncation
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightBicat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Inclusion

/-!
# The pseudo double category of types, functions, and relations

This module constructs `TauCeti.RelDbl`, the flat pseudo double category whose objects are types
`Type u`, whose tight arrows are functions, whose loose arrows are binary relations
`X.obj → Y.obj → Prop`, and whose cells `Cell R S f g` witness the implication
`∀ x y, R x y → S (f x) (g y)`.

Main constructions and results:
* `TauCeti.RelDbl` with its `Category`, `PseudoDoubleCategoryStruct`, `IsFlat`, and
  `PseudoDoubleCategory` instances, and `Bicategory.Strict (LooseBicat RelDbl)`.
* `TauCeti.RelDbl.truncationEquivRelCat`: an equivalence (in fact strict isomorphism) of categories
  between the 1-truncation `TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl)` and
  Mathlib's `CategoryTheory.RelCat`.
* `TauCeti.RelDbl.graphRel`, `TauCeti.RelDbl.converseGraphRel`, their binding cells, functoriality
  on the nose (`graphRel_comp`, `converseGraphRel_comp`), the compatibility of `graphRel` with
  `RelCat.graphFunctor`, the bicategorical adjunction `graphRelAdjunction`,
  `hasCompanions`, `hasConjoints`, `isEquipment`, kernel/cokernel formulas, characterizations of
  inclusions (`isInclusion_iff_injective`) and covers (`isCover_iff_surjective`).
* Local discreteness of `TightBicat RelDbl` (`instIsLocallyDiscreteTightBicat`) and fullness
  of the unit functor (`full_unit`).
* Restriction (`Function.bicompl S f g`) and extension (`Relation.Map R f g`) in `RelDbl`:
  their equipment formulas (`graphRel_looseComp_looseComp_converseGraphRel`,
  `converseGraphRel_looseComp_looseComp_graphRel`), identification with the general equipment
  operations (`restrict_eq`, `extend_eq`, `restrictFunctor_eq`, `extendFunctor_eq`), universal
  properties (`restrictRelEquiv`, `extendRelEquiv`), and the adjunction
  `extendRelFunctor f g ⊣ restrictRelFunctor f g`.
* Characterization of cells between unit or graph relations (`nonempty_cell_looseId_iff`,
  `nonempty_globular_graphRel_iff`) and transposition of cells by `Function.swap`
  (`swapCellEquiv`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Example 2.2 and §4–§5.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), §2.
-/

public section

universe u

namespace TauCeti

open _root_.CategoryTheory PseudoDoubleCategoryStruct
open TauCeti.CategoryTheory.Bicategory (Truncation)
open scoped PseudoDoubleCategoryStruct

/-- Wrapper around `Type u` carrying the pseudo double category structure of functions and binary
relations. -/
@[ext]
structure RelDbl : Type (u + 1) where
  /-- Construct an object of `RelDbl` from a type. -/
  of ::
  /-- The underlying type of an object of `RelDbl`. -/
  obj : Type u

namespace RelDbl

@[implicit_reducible]
instance : Category.{u} RelDbl.{u} where
  Hom X Y := X.obj → Y.obj
  id _ := _root_.id
  comp f g := g ∘ f

@[simp]
theorem id_apply (X : RelDbl.{u}) (x : X.obj) : (𝟙 X) x = x := (rfl)

@[simp]
theorem comp_apply {X Y Z : RelDbl.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj) :
    (f ≫ g) x = g (f x) := (rfl)

@[ext]
theorem hom_ext {X Y : RelDbl.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  funext h

/-- The canonical functor from `Type u` to `RelDbl.{u}`. -/
-- Exposed so `ofFunctor.obj` and `ofFunctor.map` unfold in `ofFunctor_map` and functor equalities.
@[expose]
def ofFunctor : Type u ⥤ RelDbl.{u} where
  obj X := .of X
  map f := fun x => f x

@[simp]
theorem ofFunctor_obj (X : Type u) : ofFunctor.obj X = .of X := (rfl)

@[simp]
theorem ofFunctor_map {X Y : Type u} (f : X ⟶ Y) (x : X) : ofFunctor.map f x = f x := (rfl)

/-- The forgetful functor from `RelDbl.{u}` to `Type u`. -/
-- Exposed so `objFunctor.obj` and `objFunctor.map` unfold in `objFunctor_map` and functor
-- equalities.
@[expose]
def objFunctor : RelDbl.{u} ⥤ Type u where
  obj X := X.obj
  map f := ↾f

@[simp]
theorem objFunctor_obj (X : RelDbl.{u}) : objFunctor.obj X = X.obj := (rfl)

@[simp]
theorem objFunctor_map {X Y : RelDbl.{u}} (f : X ⟶ Y) (x : X.obj) :
    objFunctor.map f x = f x := (rfl)

/-- `ofFunctor` followed by `objFunctor` is the identity functor on `Type u`. -/
theorem ofFunctor_comp_objFunctor : ofFunctor.{u} ⋙ objFunctor.{u} = 𝟭 (Type u) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext x; rfl)

/-- `objFunctor` followed by `ofFunctor` is the identity functor on `RelDbl.{u}`. -/
theorem objFunctor_comp_ofFunctor : objFunctor.{u} ⋙ ofFunctor.{u} = 𝟭 RelDbl.{u} :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext x; rfl)

/-- Strict isomorphism of categories between `RelDbl.{u}` and `Type u`. -/
def isoType : IsoCat RelDbl.{u} (Type u) where
  functor := objFunctor
  inverse := ofFunctor
  unit_eq := objFunctor_comp_ofFunctor.symm
  counit_eq := ofFunctor_comp_objFunctor

@[simp]
theorem isoType_functor : isoType.{u}.functor = objFunctor.{u} := (rfl)

@[simp]
theorem isoType_inverse : isoType.{u}.inverse = ofFunctor.{u} := (rfl)

/-- The tight category `RelDbl.{u}` is equivalent to `Type u`. -/
def equivType : RelDbl.{u} ≌ Type u :=
  isoType.toEquivalence

@[simp]
theorem equivType_functor : equivType.{u}.functor = objFunctor.{u} := (rfl)

@[simp]
theorem equivType_inverse : equivType.{u}.inverse = ofFunctor.{u} := (rfl)

/-- Isomorphisms in `RelDbl.{u}` correspond to equivalences between the underlying types. -/
def isoEquiv {X Y : RelDbl.{u}} : (X ≅ Y) ≃ (X.obj ≃ Y.obj) :=
  equivType.fullyFaithfulFunctor.isoEquiv.trans equivEquivIso.symm

@[simp]
theorem isoEquiv_apply {X Y : RelDbl.{u}} (e : X ≅ Y) (x : X.obj) :
    isoEquiv e x = e.hom x := (rfl)

@[simp]
theorem isoEquiv_symm_apply {X Y : RelDbl.{u}} (e : X ≅ Y) (y : Y.obj) :
    (isoEquiv e).symm y = e.inv y := (rfl)

@[simp]
theorem isoEquiv_symm_hom_apply {X Y : RelDbl.{u}} (e : X.obj ≃ Y.obj) (x : X.obj) :
    (isoEquiv.symm e).hom x = e x := (rfl)

@[simp]
theorem isoEquiv_symm_inv_apply {X Y : RelDbl.{u}} (e : X.obj ≃ Y.obj) (y : Y.obj) :
    (isoEquiv.symm e).inv y = e.symm y := (rfl)

end RelDbl

/-! ### Pseudo double category structure and flatness -/

@[implicit_reducible]
instance : PseudoDoubleCategoryStruct.{u + 1, u, u, 0} RelDbl.{u} where
  Loose X Y := X.obj → Y.obj → Prop
  Cell R S f g := PLift (∀ x y, R x y → S (f x) (g y))
  looseId _ := Eq
  looseComp R S := Relation.Comp R S
  cellId _ := ⟨fun _ _ h => h⟩
  vcomp α β hf hg := ⟨fun x y h => hf ▸ hg ▸ β.down _ _ (α.down x y h)⟩
  unitCell f := ⟨fun _ _ h => congrArg f h⟩
  hcomp α β := ⟨fun _ _ ⟨_, h1, h2⟩ => ⟨_, α.down _ _ h1, β.down _ _ h2⟩⟩
  leftUnitor _ := ⟨fun _ _ ⟨_, rfl, h⟩ => h⟩
  leftUnitorInv _ := ⟨fun x _ h => ⟨x, rfl, h⟩⟩
  rightUnitor _ := ⟨fun _ _ ⟨_, h, rfl⟩ => h⟩
  rightUnitorInv _ := ⟨fun _ y h => ⟨y, h, rfl⟩⟩
  associator _ _ _ := ⟨fun _ _ ⟨c, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, c, h2, h3⟩⟩
  associatorInv _ _ _ := ⟨fun _ _ ⟨b, h1, c, h2, h3⟩ => ⟨c, ⟨b, h1, h2⟩, h3⟩⟩

instance : IsFlat RelDbl.{u} :=
  ⟨fun {_ _ _ _ _ _ _ _} => inferInstanceAs (Subsingleton (PLift _))⟩

@[instance_reducible]
instance : PseudoDoubleCategory.{u + 1, u, u, 0} RelDbl.{u} :=
  PseudoDoubleCategory.ofFlat RelDbl.{u}

namespace RelDbl

@[simp]
theorem looseId_apply {X : RelDbl.{u}} (x x' : X.obj) : looseId X x x' ↔ x = x' :=
  Iff.rfl

@[simp]
theorem looseComp_apply {X Y Z : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z)
    (x : X.obj) (z : Z.obj) :
    (R ⊙ S) x z ↔ ∃ y, R x y ∧ S y z :=
  Iff.rfl

@[ext]
theorem loose_ext {X Y : RelDbl.{u}} {R S : Loose X Y} (h : ∀ x y, R x y ↔ S x y) :
    R = S :=
  funext fun x => funext fun y => propext (h x y)

/-- Construct a cell in `RelDbl` from a proof that `f` and `g` preserve the relation. -/
def cellMk {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    (h : ∀ x y, R x y → S (f x) (g y)) : Cell R S f g :=
  ⟨h⟩

/-- Extract the underlying implication of a cell in `RelDbl`. -/
theorem cell_apply {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    (α : Cell R S f g) {x : X.obj} {y : Y.obj} (h : R x y) : S (f x) (g y) :=
  α.down x y h

/-- A cell `Cell R S f g` in `RelDbl` exists iff `(f, g)` maps `R` into `S`. -/
theorem nonempty_cell_iff {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W}
    {f : X ⟶ Z} {g : Y ⟶ W} :
    Nonempty (Cell R S f g) ↔ ∀ x y, R x y → S (f x) (g y) :=
  ⟨fun ⟨α⟩ => α.down, fun h => ⟨⟨h⟩⟩⟩

/-- A globular cell `Globular R S` in `RelDbl` exists iff `R` implies `S` pointwise. -/
theorem nonempty_globular_iff {X Y : RelDbl.{u}} {R S : Loose X Y} :
    Nonempty (Globular R S) ↔ ∀ x y, R x y → S x y :=
  nonempty_cell_iff

/-- A morphism `R ⟶ S` in `LooseHom X Y` exists iff `R` implies `S` pointwise. -/
theorem nonempty_hom_iff {X Y : RelDbl.{u}} {R S : LooseHom X Y} :
    Nonempty (R ⟶ S) ↔ ∀ x y, R x y → S x y :=
  nonempty_globular_iff

/-- In `RelDbl`, the scoped preorder from `IsFlat` coincides with pointwise implication of
relations. -/
theorem flat_le_iff {X Y : RelDbl.{u}} {R S : LooseHom X Y} :
    @LE.le (LooseHom X Y) IsFlat.preorderLooseHom.toLE R S ↔ ∀ x y, R x y → S x y :=
  nonempty_globular_iff

/-- Isomorphic relations in `LooseHom X Y` are equal. -/
theorem eq_of_iso {X Y : RelDbl.{u}} {R S : LooseHom X Y} (e : R ≅ S) : R = S :=
  loose_ext fun _ _ => ⟨fun h => cell_apply e.hom h, fun h => cell_apply e.inv h⟩

/-- Two relations in `LooseHom X Y` are isomorphic iff they are equal. -/
theorem nonempty_iso_iff_eq {X Y : RelDbl.{u}} {R S : LooseHom X Y} :
    Nonempty (R ≅ S) ↔ R = S :=
  ⟨fun ⟨e⟩ => eq_of_iso e, fun h => ⟨eqToIso h⟩⟩

/-- Globularly isomorphic relations in `RelDbl` are equal. -/
theorem eq_of_globularIso {X Y : RelDbl.{u}} {R S : Loose X Y} (e : GlobularIso R S) : R = S :=
  eq_of_iso e.toIso

/-- Two relations in `RelDbl` are globularly isomorphic iff they are equal. -/
theorem nonempty_globularIso_iff_eq {X Y : RelDbl.{u}} {R S : Loose X Y} :
    Nonempty (GlobularIso R S) ↔ R = S :=
  ⟨fun ⟨e⟩ => eq_of_globularIso e, fun h => ⟨CellIso.ofFlat (cellMk (h ▸ fun _ _ => id))
    (cellMk (h ▸ fun _ _ => id))⟩⟩

/-- Left unit law for loose composition in `RelDbl` on the nose. -/
@[simp]
theorem looseId_looseComp {X Y : RelDbl.{u}} (R : Loose X Y) : looseId X ⊙ R = R :=
  Relation.eq_comp

/-- Right unit law for loose composition in `RelDbl` on the nose. -/
@[simp]
theorem looseComp_looseId {X Y : RelDbl.{u}} (R : Loose X Y) : R ⊙ looseId Y = R :=
  Relation.comp_eq

/-- Strict associativity of loose composition in `RelDbl`. -/
@[simp]
theorem looseComp_assoc {X Y Z W : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z) (T : Loose Z W) :
    (R ⊙ S) ⊙ T = R ⊙ (S ⊙ T) :=
  Relation.comp_assoc

instance : Bicategory.Strict (LooseBicat RelDbl.{u}) where
  id_comp := looseId_looseComp
  comp_id := looseComp_looseId
  assoc := looseComp_assoc
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)

/-- Nontriviality witness for `LooseHom` in `RelDbl`: the empty relation and the universal
relation on `PUnit` are distinct. -/
theorem nontrivial_looseHom_punit : Nontrivial (LooseHom (of PUnit.{u + 1}) (of PUnit.{u + 1})) :=
  ⟨⟨fun _ _ => False, fun _ _ => True, fun h => by simpa using congrFun₂ h ⟨⟩ ⟨⟩⟩⟩

/-! ### Comparison with `RelCat` -/

section

open TauCeti.CategoryTheory.Bicategory.Truncation

private theorem homMk_looseId {X : RelDbl.{u}} :
    homMk (B := LooseBicat RelDbl.{u}) (a := ⟨X⟩) (b := ⟨X⟩) (looseId X) =
      𝟙 (⟨⟨X⟩⟩ : Truncation (LooseBicat RelDbl.{u})) :=
  homMk_id (⟨X⟩ : LooseBicat RelDbl.{u})

private theorem homMk_looseComp {X Y Z : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z) :
    homMk (B := LooseBicat RelDbl.{u}) (a := ⟨X⟩) (b := ⟨Z⟩) (R ⊙ S) =
      homMk (B := LooseBicat RelDbl.{u}) (a := ⟨X⟩) (b := ⟨Y⟩) R ≫
        homMk (B := LooseBicat RelDbl.{u}) (a := ⟨Y⟩) (b := ⟨Z⟩) S :=
  homMk_comp (B := LooseBicat RelDbl.{u}) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) R S

/-- The canonical functor from the 1-truncation of `LooseBicat RelDbl.{u}` to
`CategoryTheory.RelCat.{u}`. -/
-- Exposed so functor composition equalities with `relCatToTruncation` and `graphTruncationFunctor`
-- typecheck.
@[expose]
def truncationToRelCat :
    Truncation (LooseBicat RelDbl.{u}) ⥤ RelCat.{u} where
  obj X := X.as.obj.obj
  map {X Y} := homLift
    (fun R => RelCat.Hom.ofRel {p | R p.1 p.2})
    (fun _ _ e => by rw [eq_of_iso e])
  map_id X := by
    rw [← homMk_id, homLift_homMk]
    ext ⟨a, b⟩
    exact (RelCat.Hom.rel_id_apply₂ a b).symm
  map_comp {X Y Z} φ ψ := by
    induction φ using hom_induction with
    | h R =>
      induction ψ using hom_induction with
      | h S =>
        simp only [← homMk_comp, homLift_homMk]
        ext ⟨a, c⟩
        exact (RelCat.Hom.rel_comp_apply₂
          (RelCat.Hom.ofRel {p | R p.1 p.2}) (RelCat.Hom.ofRel {p | S p.1 p.2}) a c).symm

@[simp]
theorem truncationToRelCat_obj (X : Truncation (LooseBicat RelDbl.{u})) :
    truncationToRelCat.obj X = X.as.obj.obj := (rfl)

@[simp]
theorem truncationToRelCat_map_homMk {X Y : LooseBicat RelDbl.{u}} (R : X ⟶ Y) :
    truncationToRelCat.map (homMk R) = RelCat.Hom.ofRel {p | R p.1 p.2} :=
  homLift_homMk _ _ R

/-- The canonical functor from `CategoryTheory.RelCat.{u}` to the 1-truncation of
`LooseBicat RelDbl.{u}`. -/
-- Exposed so functor composition equalities with `truncationToRelCat` typecheck.
@[expose]
def relCatToTruncation :
    RelCat.{u} ⥤ Truncation (LooseBicat RelDbl.{u}) where
  obj X := ⟨⟨of X⟩⟩
  map {X Y} r := homMk (fun x y => (x, y) ∈ r.rel)
  map_id X := by
    have h : (fun x y => (x, y) ∈ (𝟙 X : X ⟶ X).rel) = looseId (of X) := by
      ext x y
      exact RelCat.Hom.rel_id_apply₂ x y
    rw [h, homMk_looseId]
  map_comp {X Y Z} r s := by
    let R : Loose (of X) (of Y) := fun x y => (x, y) ∈ r.rel
    let S : Loose (of Y) (of Z) := fun y z => (y, z) ∈ s.rel
    have h : (fun x z => (x, z) ∈ (r ≫ s).rel) = R ⊙ S := by
      ext x z
      exact RelCat.Hom.rel_comp_apply₂ r s x z
    rw [h, homMk_looseComp]

@[simp]
theorem relCatToTruncation_obj (X : RelCat.{u}) :
    relCatToTruncation.obj X = ⟨⟨of X⟩⟩ := (rfl)

@[simp]
theorem relCatToTruncation_map {X Y : RelCat.{u}} (r : X ⟶ Y) :
    relCatToTruncation.map r = homMk (fun x y => (x, y) ∈ r.rel) :=
  (rfl)

/-- `truncationToRelCat` followed by `relCatToTruncation` is the identity functor. -/
theorem truncationToRelCat_comp_relCatToTruncation :
    truncationToRelCat.{u} ⋙ relCatToTruncation.{u} = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ φ => ?_)
  induction φ using hom_induction with
  | h R =>
    exact heq_of_eq ((congrArg relCatToTruncation.map (truncationToRelCat_map_homMk R)).trans
      (relCatToTruncation_map (RelCat.Hom.ofRel {p | R p.1 p.2})))

/-- `relCatToTruncation` followed by `truncationToRelCat` is the identity functor. -/
theorem relCatToTruncation_comp_truncationToRelCat :
    relCatToTruncation.{u} ⋙ truncationToRelCat.{u} = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y r => ?_)
  exact heq_of_eq ((congrArg truncationToRelCat.map (relCatToTruncation_map r)).trans
    ((truncationToRelCat_map_homMk (X := ⟨of X⟩) (Y := ⟨of Y⟩)
      (fun x y => (x, y) ∈ r.rel)).trans (by ext ⟨a, b⟩; rfl)))

/-- Strict isomorphism of categories between the 1-truncation of `LooseBicat RelDbl.{u}` and
`CategoryTheory.RelCat.{u}`. -/
def truncationIsoRelCat :
    IsoCat (Truncation (LooseBicat RelDbl.{u})) RelCat.{u} where
  functor := truncationToRelCat
  inverse := relCatToTruncation
  unit_eq := truncationToRelCat_comp_relCatToTruncation.symm
  counit_eq := relCatToTruncation_comp_truncationToRelCat

@[simp]
theorem truncationIsoRelCat_functor :
    truncationIsoRelCat.{u}.functor = truncationToRelCat.{u} := (rfl)

@[simp]
theorem truncationIsoRelCat_inverse :
    truncationIsoRelCat.{u}.inverse = relCatToTruncation.{u} := (rfl)

/-- The 1-truncation of `LooseBicat RelDbl.{u}` is equivalent to `CategoryTheory.RelCat.{u}`. -/
def truncationEquivRelCat :
    Truncation (LooseBicat RelDbl.{u}) ≌ RelCat.{u} :=
  truncationIsoRelCat.toEquivalence

@[simp]
theorem truncationEquivRelCat_functor :
    truncationEquivRelCat.{u}.functor = truncationToRelCat.{u} := (rfl)

@[simp]
theorem truncationEquivRelCat_inverse :
    truncationEquivRelCat.{u}.inverse = relCatToTruncation.{u} := (rfl)

/-! ### Graphs, companions, conjoints, kernels, and cokernels -/

/-- The graph relation of a tight arrow `f : X ⟶ Y`, serving as its companion `f_!`. -/
def graphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) : Loose X Y :=
  fun x y => f x = y

@[simp]
theorem graphRel_apply {X Y : RelDbl.{u}} (f : X ⟶ Y) (x : X.obj) (y : Y.obj) :
    graphRel f x y ↔ f x = y :=
  Iff.rfl

/-- The converse graph relation of a tight arrow `f : X ⟶ Y`, serving as its conjoint `f^*`. -/
def converseGraphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) : Loose Y X :=
  fun y x => f x = y

@[simp]
theorem converseGraphRel_apply {X Y : RelDbl.{u}} (f : X ⟶ Y) (y : Y.obj) (x : X.obj) :
    converseGraphRel f y x ↔ f x = y :=
  Iff.rfl

/-- The companion unit cell `U_X ⇒ f_!` with frames `(𝟙 X, f)`. -/
def graphRelUnit {X Y : RelDbl.{u}} (f : X ⟶ Y) : Cell (looseId X) (graphRel f) (𝟙 X) f :=
  cellMk fun _ _ h => congrArg f h

/-- The companion counit cell `f_! ⇒ U_Y` with frames `(f, 𝟙 Y)`. -/
def graphRelCounit {X Y : RelDbl.{u}} (f : X ⟶ Y) : Cell (graphRel f) (looseId Y) f (𝟙 Y) :=
  cellMk fun _ _ h => h

/-- The conjoint unit cell `U_X ⇒ f^*` with frames `(f, 𝟙 X)`. -/
def converseGraphRelUnit {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    Cell (looseId X) (converseGraphRel f) f (𝟙 X) :=
  cellMk fun _ _ h => congrArg f h.symm

/-- The conjoint counit cell `f^* ⇒ U_Y` with frames `(𝟙 Y, f)`. -/
def converseGraphRelCounit {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    Cell (converseGraphRel f) (looseId Y) (𝟙 Y) f :=
  cellMk fun _ _ h => h.symm

/-- The graph of the identity tight arrow is the unit relation (`(𝟙 X)_! = U_X`). -/
@[simp]
theorem graphRel_id (X : RelDbl.{u}) : graphRel (𝟙 X) = looseId X := by
  ext x y
  simp

/-- The graph of a composite is the loose composite of the graphs (`(f ≫ g)_! = f_! ⊙ g_!`). -/
@[simp]
theorem graphRel_comp {X Y Z : RelDbl.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    graphRel (f ≫ g) = graphRel f ⊙ graphRel g := by
  ext x z
  simp

/-- The converse graph of the identity tight arrow is the unit relation (`(𝟙 X)^* = U_X`). -/
@[simp]
theorem converseGraphRel_id (X : RelDbl.{u}) : converseGraphRel (𝟙 X) = looseId X := by
  ext x y
  exact eq_comm

/-- Converse graphs compose contravariantly: `(f ≫ g)^* = g^* ⊙ f^*`. -/
@[simp]
theorem converseGraphRel_comp {X Y Z : RelDbl.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    converseGraphRel (f ≫ g) = converseGraphRel g ⊙ converseGraphRel f := by
  ext z x
  simp [eq_comm]

/-- The functor from `Type u` to `Truncation (LooseBicat RelDbl.{u})` sending each function to the
isomorphism class of its graph relation. -/
-- Exposed so `graphTruncationFunctor ⋙ truncationToRelCat = RelCat.graphFunctor` typechecks.
@[expose]
def graphTruncationFunctor :
    Type u ⥤ Truncation (LooseBicat RelDbl.{u}) where
  obj X := ⟨⟨ofFunctor.obj X⟩⟩
  map f := homMk (graphRel (ofFunctor.map f))
  map_id X := by rw [ofFunctor.map_id, graphRel_id, homMk_looseId]
  map_comp _ _ := by rw [ofFunctor.map_comp, graphRel_comp, homMk_looseComp]

@[simp]
theorem graphTruncationFunctor_obj (X : Type u) :
    graphTruncationFunctor.{u}.obj X = ⟨⟨of X⟩⟩ := (rfl)

@[simp]
theorem graphTruncationFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    graphTruncationFunctor.{u}.map f =
      homMk (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Y⟩) (graphRel (fun x => f x)) :=
  (rfl)

/-- Under the equivalence between `Truncation (LooseBicat RelDbl.{u})` and `RelCat.{u}`,
`graphTruncationFunctor` recovers `RelCat.graphFunctor` on the nose. -/
theorem graphTruncationFunctor_comp_truncationToRelCat :
    graphTruncationFunctor.{u} ⋙ truncationToRelCat.{u} = RelCat.graphFunctor.{u} := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y f => ?_)
  exact heq_of_eq ((congrArg truncationToRelCat.map (graphTruncationFunctor_map f)).trans
    ((truncationToRelCat_map_homMk (X := ⟨of X⟩) (Y := ⟨of Y⟩)
      (graphRel (fun x => f x))).trans
      (by ext ⟨a, b⟩; exact (graphRel_apply _ a b).trans (Function.mem_graph).symm)))

end

private def graphRelCompanion {X Y : RelDbl.{u}} (f : X ⟶ Y) : Companion f where
  loose := graphRel f
  unit := graphRelUnit f
  counit := graphRelCounit f
  unit_vcomp_counit := Subsingleton.elim _ _
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := Subsingleton.elim _ _

private def converseGraphRelConjoint {X Y : RelDbl.{u}} (f : X ⟶ Y) : Conjoint f where
  loose := converseGraphRel f
  unit := converseGraphRelUnit f
  counit := converseGraphRelCounit f
  unit_vcomp_counit := Subsingleton.elim _ _
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := Subsingleton.elim _ _

/-- In `LooseBicat RelDbl.{u}`, the graph relation `f_!` is left adjoint to the converse graph
relation `f^*`. -/
def graphRelAdjunction {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    Bicategory.Adjunction (a := (⟨X⟩ : LooseBicat RelDbl.{u})) (b := ⟨Y⟩)
      (graphRel f) (converseGraphRel f) :=
  (graphRelCompanion f).adjunction (converseGraphRelConjoint f)

/-- The kernel relation `f_! ⊙ f^*` is kernel-pair equality `f x = f x'`. -/
theorem graphRel_looseComp_converseGraphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    graphRel f ⊙ converseGraphRel f = fun x x' => f x = f x' := by
  ext x x'
  exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨f x, rfl, h.symm⟩⟩

/-- The cokernel relation `f^* ⊙ f_!` is equality restricted to `Set.range f`. -/
theorem converseGraphRel_looseComp_graphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    converseGraphRel f ⊙ graphRel f = fun y y' => y = y' ∧ y ∈ Set.range f := by
  ext y y'
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨h1.symm.trans h2, x, h1⟩, fun ⟨hy, x, hx⟩ => ⟨x, hx, hx.trans hy⟩⟩

/-- A tight arrow in `RelDbl` is an inclusion (the unit `U_X ⇒ f_! ⊙ f^*` is invertible) iff it
is injective. -/
theorem isIso_graphRelAdjunction_unit_iff {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsIso (graphRelAdjunction f).unit ↔ Function.Injective f := by
  rw [IsFlat.isIso_iff_le, IsFlat.le_iff_nonempty_globular, nonempty_globular_iff]
  simp only [LooseBicat.id_def, LooseBicat.comp_def,
    graphRel_looseComp_converseGraphRel, looseId_apply]
  exact ⟨fun h _ _ hxy => h _ _ hxy, fun h _ _ hxy => h hxy⟩

/-- A tight arrow in `RelDbl` is a cover (the counit `f^* ⊙ f_! ⇒ U_Y` is invertible) iff it is
surjective. -/
theorem isIso_graphRelAdjunction_counit_iff {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsIso (graphRelAdjunction f).counit ↔ Function.Surjective f := by
  rw [IsFlat.isIso_iff_le, IsFlat.le_iff_nonempty_globular, nonempty_globular_iff]
  simp only [LooseBicat.id_def, LooseBicat.comp_def,
    converseGraphRel_looseComp_graphRel, looseId_apply]
  exact ⟨fun h y => (h y y rfl).2, fun h _ _ hy => ⟨hy, by subst hy; exact h _⟩⟩

instance hasCompanions : HasCompanions RelDbl.{u} :=
  HasCompanions.mk fun f => ⟨graphRelCompanion f⟩

instance hasConjoints : HasConjoints RelDbl.{u} :=
  HasConjoints.mk fun f => ⟨converseGraphRelConjoint f⟩

instance isEquipment : IsEquipment RelDbl.{u} := ⟨⟩

/-- A tight arrow in `RelDbl` is an equipment inclusion iff it is injective. -/
theorem isInclusion_iff_injective {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsInclusion f ↔ Function.Injective f :=
  (TauCeti.isInclusion_iff_isIso_adjunction_unit (graphRelCompanion f)
    (converseGraphRelConjoint f)).trans (isIso_graphRelAdjunction_unit_iff f)

/-- A tight arrow in `RelDbl` is an equipment cover iff it is surjective. -/
theorem isCover_iff_surjective {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsCover f ↔ Function.Surjective f :=
  (TauCeti.isCover_iff_isIso_adjunction_counit (graphRelCompanion f)
    (converseGraphRelConjoint f)).trans (isIso_graphRelAdjunction_counit_iff f)

/-! ### Restriction and extension -/

/-- The equipment formula `(f_! ⊙ S) ⊙ g^* = (f, g)^* S` in `RelDbl`, where restriction is
`Function.bicompl S f g`. -/
theorem graphRel_looseComp_looseComp_converseGraphRel {X Y Z W : RelDbl.{u}}
    (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) :
    (graphRel f ⊙ S) ⊙ converseGraphRel g = Function.bicompl S f g := by
  ext x y
  simp [Function.bicompl]

/-- The cartesian cell witnessing `Function.bicompl S f g` as the restriction of `S` along
`(f, g)`. -/
def restrictRelCell {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) :
    Cell (Function.bicompl S f g) S f g :=
  cellMk fun _ _ h => h

/-- Universal property of `restrictRelCell`: cells into `S` over `(h ≫ f, k ≫ g)` correspond
bijectively to cells into `Function.bicompl S f g` over `(h, k)`. -/
def restrictRelEquiv {X' Y' X Y Z W : RelDbl.{u}}
    {R : Loose X' Y'} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : X' ⟶ X} {k : Y' ⟶ Y} {f' : X' ⟶ Z} {g' : Y' ⟶ W}
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    Cell R (Function.bicompl S f g) h k ≃ Cell R S f' g' where
  toFun φ := vcomp φ (restrictRelCell f S g) hf hg
  invFun ψ := cellMk fun x' y' hr => by
    have hψ := cell_apply ψ hr
    rw [← hf, ← hg] at hψ
    exact hψ
  left_inv _ := IsFlat.subsingleton_cell.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem restrictRelEquiv_apply {X' Y' X Y Z W : RelDbl.{u}}
    {R : Loose X' Y'} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : X' ⟶ X} {k : Y' ⟶ Y} {f' : X' ⟶ Z} {g' : Y' ⟶ W}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (φ : Cell R (Function.bicompl S f g) h k) :
    restrictRelEquiv hf hg φ = vcomp φ (restrictRelCell f S g) hf hg := (rfl)

/-- The equipment formula `(f^* ⊙ R) ⊙ g_! = ∐_{f,g} R` in `RelDbl`, where extension is
`Relation.Map R f g`. -/
theorem converseGraphRel_looseComp_looseComp_graphRel {X Y Z W : RelDbl.{u}}
    (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) :
    (converseGraphRel f ⊙ R) ⊙ graphRel g = Relation.Map R f g := by
  ext z w
  constructor
  · rintro ⟨y, ⟨x, hfx, hR⟩, hgy⟩
    exact ⟨x, y, hR, hfx, hgy⟩
  · rintro ⟨x, y, hR, hfx, hgy⟩
    exact ⟨y, ⟨x, hfx, hR⟩, hgy⟩

/-- The opcartesian cell witnessing `Relation.Map R f g` as the extension of `R` along
`(f, g)`. -/
def extendRelCell {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) :
    Cell R (Relation.Map R f g) f g :=
  cellMk (Relation.le_bicompl_map R)

/-- Universal property of `extendRelCell`: cells out of `R` over `(f ≫ h, g ≫ k)` correspond
bijectively to cells out of `Relation.Map R f g` over `(h, k)`. -/
def extendRelEquiv {X Y Z W Z' W' : RelDbl.{u}}
    {R : Loose X Y} {T : Loose Z' W'} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : Z ⟶ Z'} {k : W ⟶ W'} {f' : X ⟶ Z'} {g' : Y ⟶ W'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    Cell (Relation.Map R f g) T h k ≃ Cell R T f' g' where
  toFun φ := vcomp (extendRelCell f R g) φ hf hg
  invFun ψ := by
    subst hf hg
    exact cellMk (Relation.map_le_iff_le_bicompl (s := Function.bicompl T h k).2 ψ.down)
  left_inv _ := IsFlat.subsingleton_cell.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem extendRelEquiv_apply {X Y Z W Z' W' : RelDbl.{u}}
    {R : Loose X Y} {T : Loose Z' W'} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : Z ⟶ Z'} {k : W ⟶ W'} {f' : X ⟶ Z'} {g' : Y ⟶ W'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (φ : Cell (Relation.Map R f g) T h k) :
    extendRelEquiv hf hg φ = vcomp (extendRelCell f R g) φ hf hg := (rfl)

/-- Restriction along `(f, g)` as a functor `LooseHom Z W ⥤ LooseHom X Y`. -/
def restrictRelFunctor {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    LooseHom Z W ⥤ LooseHom X Y where
  obj S := Function.bicompl S f g
  map α := cellMk fun x y h => cell_apply α h

@[simp]
theorem restrictRelFunctor_obj {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W)
    (S : LooseHom Z W) :
    (restrictRelFunctor f g).obj S = Function.bicompl S f g := (rfl)

/-- Extension along `(f, g)` as a functor `LooseHom X Y ⥤ LooseHom Z W`. -/
def extendRelFunctor {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    LooseHom X Y ⥤ LooseHom Z W where
  obj R := Relation.Map R f g
  map α := cellMk (Relation.map_mono (fun _ _ h => cell_apply α h))

@[simp]
theorem extendRelFunctor_obj {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W)
    (R : LooseHom X Y) :
    (extendRelFunctor f g).obj R = Relation.Map R f g := (rfl)

/-- Extension is left adjoint to restriction between the hom-categories of `RelDbl`. -/
def extendRelAdjunction {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    extendRelFunctor f g ⊣ restrictRelFunctor f g :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun R => cellMk (Relation.le_bicompl_map R)
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit :=
        { app := fun S => cellMk (Relation.map_bicompl_le S f g)
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }

private theorem companion_choose_loose_eq {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Companion.choose f).loose = graphRel f := by
  let iso := (Restriction.ofCompanion (Companion.choose f)).uniqueUpToIso
    (Restriction.ofCompanion (graphRelCompanion f))
  ext x y
  exact ⟨fun h => cell_apply iso.hom h, fun h => cell_apply iso.inv h⟩

private theorem conjoint_choose_loose_eq {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Conjoint.choose f).loose = converseGraphRel f := by
  let iso := (Restriction.ofConjoint (Conjoint.choose f)).uniqueUpToIso
    (Restriction.ofConjoint (converseGraphRelConjoint f))
  ext x y
  exact ⟨fun h => cell_apply iso.hom h, fun h => cell_apply iso.inv h⟩

/-- In `RelDbl`, equipment restriction along `(f, g)` equals `Function.bicompl · f g`. -/
theorem restrict_eq {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) :
    IsEquipment.restrict f S g = Function.bicompl S f g := by
  rw [IsEquipment.restrict, companion_choose_loose_eq, conjoint_choose_loose_eq,
    graphRel_looseComp_looseComp_converseGraphRel]

/-- In `RelDbl`, equipment extension along `(f, g)` equals `Relation.Map · f g`. -/
theorem extend_eq {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) :
    IsEquipment.extend f R g = Relation.Map R f g := by
  rw [IsEquipment.extend, conjoint_choose_loose_eq, companion_choose_loose_eq,
    converseGraphRel_looseComp_looseComp_graphRel]

/-- In `RelDbl`, the equipment restriction functor `IsEquipment.restrictFunctor f g` equals the
explicit functor `restrictRelFunctor f g`. -/
theorem restrictFunctor_eq {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    IsEquipment.restrictFunctor f g = restrictRelFunctor f g :=
  CategoryTheory.Functor.ext (fun S => restrict_eq f S g) (fun _ _ _ => Subsingleton.elim _ _)

/-- In `RelDbl`, the equipment extension functor `IsEquipment.extendFunctor f g` equals the
explicit functor `extendRelFunctor f g`. -/
theorem extendFunctor_eq {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    IsEquipment.extendFunctor f g = extendRelFunctor f g :=
  CategoryTheory.Functor.ext (fun R => extend_eq f R g) (fun _ _ _ => Subsingleton.elim _ _)

/-! ### Tight 2-cells and duality -/

/-- A cell between unit relations `U_X` and `U_Y` with frames `(f, g)` exists iff `f = g`, so
the tight 2-category of `RelDbl` is locally discrete. -/
theorem nonempty_cell_looseId_iff {X Y : RelDbl.{u}} {f g : X ⟶ Y} :
    Nonempty (Cell (looseId X) (looseId Y) f g) ↔ f = g := by
  rw [nonempty_cell_iff]
  constructor
  · intro h
    ext x
    exact h x x rfl
  · rintro rfl x y h
    exact congrArg f h

/-- The tight `2`-category `TightBicat RelDbl.{u}` is locally discrete. -/
instance instIsLocallyDiscreteTightBicat :
    Bicategory.IsLocallyDiscrete (TightBicat RelDbl.{u}) :=
  fun _ _ =>
    { eq_of_hom := fun α => TightBicat.hom_ext (nonempty_cell_looseId_iff.mp ⟨α⟩).symm
      subsingleton := fun _ _ => IsFlat.subsingleton_cell }

/-- The unit functor `PseudoDoubleCategory.unit RelDbl.{u}` is full, matching local
discreteness of `TightBicat RelDbl.{u}`. -/
instance full_unit : (PseudoDoubleCategory.unit RelDbl.{u}).Full :=
  (TightBicat.isLocallyDiscrete_iff_full_unit (D := RelDbl.{u})).mp inferInstance

/-- A globular cell between graph relations `f_!` and `g_!` exists iff `f = g`. -/
theorem nonempty_globular_graphRel_iff {X Y : RelDbl.{u}} {f g : X ⟶ Y} :
    Nonempty (Globular (graphRel f) (graphRel g)) ↔ f = g := by
  rw [nonempty_globular_iff]
  constructor
  · intro h
    ext x
    exact ((graphRel_apply g x (f x)).1 (h x (f x) ((graphRel_apply f x (f x)).2 rfl))).symm
  · rintro rfl x y h
    exact h

/-- The unit relation is symmetric under `Function.swap`. -/
@[simp]
theorem swap_looseId (X : RelDbl.{u}) :
    (Function.swap (looseId X) : Loose X X) = looseId X :=
  Std.Symm.swap_eq (r := @Eq X.obj)

/-- Transposing relations by `Function.swap` reverses loose composition. -/
@[simp]
theorem swap_looseComp {X Y Z : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z) :
    (Function.swap (R ⊙ S) : Loose Z X) =
      looseComp (a := Z) (b := Y) (c := X) (Function.swap S) (Function.swap R) :=
  Relation.flip_comp

/-- The transpose of a graph relation is the converse graph relation. -/
@[simp]
theorem swap_graphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Function.swap (graphRel f) : Loose Y X) = converseGraphRel f := by
  ext y x
  simp

/-- The transpose of a converse graph relation is the graph relation. -/
@[simp]
theorem swap_converseGraphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Function.swap (converseGraphRel f) : Loose X Y) = graphRel f := by
  ext x y
  simp

/-- Transposing relations by `Function.swap` gives an equivalence between cells
`Cell R S f g` and cells `Cell (Function.swap R) (Function.swap S) g f`. -/
def swapCellEquiv {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W}
    {f : X ⟶ Z} {g : Y ⟶ W} :
    Cell R S f g ≃ Cell (Function.swap R : Loose Y X) (Function.swap S : Loose W Z) g f where
  toFun α := cellMk (X := Y) (Y := X) (Z := W) (W := Z) fun _ _ h => cell_apply α h
  invFun β := cellMk (X := X) (Y := Y) (Z := Z) (W := W) fun _ _ h => cell_apply β h
  left_inv _ := IsFlat.subsingleton_cell.elim _ _
  right_inv _ := IsFlat.subsingleton_cell.elim _ _

@[simp]
theorem swapCellEquiv_apply {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W}
    {f : X ⟶ Z} {g : Y ⟶ W} (α : Cell R S f g) :
    swapCellEquiv α =
      cellMk (X := Y) (Y := X) (Z := W) (W := Z)
        (R := (Function.swap R : Loose Y X)) (S := (Function.swap S : Loose W Z))
        fun _ _ h => cell_apply α h := (rfl)

@[simp]
theorem swapCellEquiv_symm_apply {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W}
    {f : X ⟶ Z} {g : Y ⟶ W}
    (β : Cell (Function.swap R : Loose Y X) (Function.swap S : Loose W Z) g f) :
    swapCellEquiv.symm β =
      cellMk (X := X) (Y := Y) (Z := Z) (W := W) (R := R) (S := S)
        fun _ _ h => cell_apply β h := (rfl)

end RelDbl

end TauCeti
