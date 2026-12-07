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
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat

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
  `RelCat.graphFunctor`, the bicategorical adjunction `graphRelAdjunction`, kernel/cokernel
  formulas, and characterizations of inclusions (`Function.Injective`) and covers
  (`Function.Surjective`).
* `TauCeti.RelDbl.restrictRel` and `TauCeti.RelDbl.extendRel`: explicit formulas for restriction
  and extension in `RelDbl`, their universal properties (`restrictRelEquiv`, `extendRelEquiv`),
  and the adjunction `extendRelFunctor f g ⊣ restrictRelFunctor f g`.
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
def isoEquiv {X Y : RelDbl.{u}} : (X ≅ Y) ≃ (X.obj ≃ Y.obj) where
  toFun e :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := congr_fun e.hom_inv_id
      right_inv := congr_fun e.inv_hom_id }
  invFun e :=
    { hom := fun x => e x
      inv := fun y => e.symm y
      hom_inv_id := funext e.left_inv
      inv_hom_id := funext e.right_inv }
  left_inv e := by ext; rfl
  right_inv e := by ext; rfl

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
theorem looseId_comp {X Y : RelDbl.{u}} (R : Loose X Y) : looseId X ⊙ R = R :=
  Relation.eq_comp

/-- Right unit law for loose composition in `RelDbl` on the nose. -/
@[simp]
theorem comp_looseId {X Y : RelDbl.{u}} (R : Loose X Y) : R ⊙ looseId Y = R :=
  Relation.comp_eq

/-- Strict associativity of loose composition in `RelDbl`. -/
@[simp]
theorem looseComp_assoc {X Y Z W : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z) (T : Loose Z W) :
    (R ⊙ S) ⊙ T = R ⊙ (S ⊙ T) :=
  Relation.comp_assoc

instance : Bicategory.Strict (LooseBicat RelDbl.{u}) where
  id_comp := looseId_comp
  comp_id := comp_looseId
  assoc := looseComp_assoc
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)

/-- Nontriviality witness for `LooseHom` in `RelDbl`: the empty relation and the universal
relation on `PUnit` are distinct. -/
theorem looseHom_nontrivial : Nontrivial (LooseHom (of PUnit.{u + 1}) (of PUnit.{u + 1})) :=
  ⟨⟨fun _ _ => False, fun _ _ => True, fun h => by
    have := congrFun (congrFun h PUnit.unit) PUnit.unit
    exact false_ne_true (eq_true trivial ▸ this)⟩⟩

/-! ### Comparison with `RelCat` -/

/-- The canonical functor from the 1-truncation of `LooseBicat RelDbl.{u}` to
`CategoryTheory.RelCat.{u}`. -/
-- Exposed so functor composition equalities with `relCatToTruncation` and `graphTruncationFunctor`
-- typecheck.
@[expose]
def truncationToRelCat :
    TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u}) ⥤ RelCat.{u} where
  obj X := X.as.obj.obj
  map {X Y} := TauCeti.CategoryTheory.Bicategory.Truncation.homLift
    (fun R => RelCat.Hom.ofRel {p | R p.1 p.2})
    (fun _ _ e => by rw [eq_of_iso e])
  map_id X := by
    rw [← TauCeti.CategoryTheory.Bicategory.Truncation.homMk_id,
      TauCeti.CategoryTheory.Bicategory.Truncation.homLift_homMk]
    ext ⟨a, b⟩
    exact (RelCat.Hom.rel_id_apply₂ a b).symm
  map_comp {X Y Z} φ ψ := by
    induction φ using TauCeti.CategoryTheory.Bicategory.Truncation.hom_induction with
    | h R =>
      induction ψ using TauCeti.CategoryTheory.Bicategory.Truncation.hom_induction with
      | h S =>
        rw [← TauCeti.CategoryTheory.Bicategory.Truncation.homMk_comp,
          TauCeti.CategoryTheory.Bicategory.Truncation.homLift_homMk,
          TauCeti.CategoryTheory.Bicategory.Truncation.homLift_homMk,
          TauCeti.CategoryTheory.Bicategory.Truncation.homLift_homMk]
        ext ⟨a, c⟩
        exact (RelCat.Hom.rel_comp_apply₂
          (RelCat.Hom.ofRel {p | R p.1 p.2}) (RelCat.Hom.ofRel {p | S p.1 p.2}) a c).symm

@[simp]
theorem truncationToRelCat_obj
    (X : TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u})) :
    truncationToRelCat.obj X = X.as.obj.obj := (rfl)

@[simp]
theorem truncationToRelCat_map_homMk {X Y : LooseBicat RelDbl.{u}} (R : X ⟶ Y) :
    truncationToRelCat.map (TauCeti.CategoryTheory.Bicategory.Truncation.homMk R) =
      RelCat.Hom.ofRel {p | R p.1 p.2} :=
  TauCeti.CategoryTheory.Bicategory.Truncation.homLift_homMk _ _ R

/-- The canonical functor from `CategoryTheory.RelCat.{u}` to the 1-truncation of
`LooseBicat RelDbl.{u}`. -/
-- Exposed so functor composition equalities with `truncationToRelCat` typecheck.
@[expose]
def relCatToTruncation :
    RelCat.{u} ⥤ TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u}) where
  obj X := ⟨⟨of X⟩⟩
  map {X Y} r := TauCeti.CategoryTheory.Bicategory.Truncation.homMk (fun x y => (x, y) ∈ r.rel)
  map_id X := by
    have h : (fun x y => (x, y) ∈ (𝟙 X : X ⟶ X).rel) =
        (𝟙 (⟨of X⟩ : LooseBicat RelDbl.{u}) : Loose (of X) (of X)) :=
      loose_ext (X := of X) (Y := of X) fun x y => by
        rw [LooseBicat.id_def]
        exact RelCat.Hom.rel_id_apply₂ x y
    exact (congrArg (TauCeti.CategoryTheory.Bicategory.Truncation.homMk
      (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of X⟩)) h).trans
      (TauCeti.CategoryTheory.Bicategory.Truncation.homMk_id (⟨of X⟩ : LooseBicat RelDbl.{u}))
  map_comp {X Y Z} r s := by
    have h1 : (fun x z => (x, z) ∈ (r ≫ s).rel) =
        looseComp (a := of X) (b := of Y) (c := of Z)
          (fun x y => (x, y) ∈ r.rel) (fun y z => (y, z) ∈ s.rel) := by
      apply loose_ext (X := of X) (Y := of Z)
      intro x z
      exact (RelCat.Hom.rel_comp_apply₂ r s x z).trans
        (looseComp_apply (X := of X) (Y := of Y) (Z := of Z)
          (fun x y => (x, y) ∈ r.rel) (fun y z => (y, z) ∈ s.rel) x z).symm
    have h : @Eq ((⟨of X⟩ : LooseBicat RelDbl.{u}) ⟶ ⟨of Z⟩)
        (fun x z => (x, z) ∈ (r ≫ s).rel)
        ((fun x y => (x, y) ∈ r.rel : (⟨of X⟩ : LooseBicat RelDbl.{u}) ⟶ ⟨of Y⟩) ≫
          (fun y z => (y, z) ∈ s.rel)) :=
      h1.trans (LooseBicat.comp_def (a := ⟨of X⟩) (b := ⟨of Y⟩) (c := ⟨of Z⟩)
        (fun x y => (x, y) ∈ r.rel) (fun y z => (y, z) ∈ s.rel)).symm
    exact (congrArg (TauCeti.CategoryTheory.Bicategory.Truncation.homMk
      (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Z⟩)) h).trans
      (TauCeti.CategoryTheory.Bicategory.Truncation.homMk_comp
        (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Y⟩) (c := ⟨of Z⟩)
        (fun x y => (x, y) ∈ r.rel) (fun y z => (y, z) ∈ s.rel))

@[simp]
theorem relCatToTruncation_obj (X : RelCat.{u}) :
    relCatToTruncation.obj X = ⟨⟨of X⟩⟩ := (rfl)

@[simp]
theorem relCatToTruncation_map {X Y : RelCat.{u}} (r : X ⟶ Y) :
    relCatToTruncation.map r =
      TauCeti.CategoryTheory.Bicategory.Truncation.homMk (fun x y => (x, y) ∈ r.rel) :=
  (rfl)

/-- `truncationToRelCat` followed by `relCatToTruncation` is the identity functor. -/
theorem truncationToRelCat_comp_relCatToTruncation :
    truncationToRelCat.{u} ⋙ relCatToTruncation.{u} = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ φ => ?_)
  induction φ using TauCeti.CategoryTheory.Bicategory.Truncation.hom_induction with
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
    IsoCat (TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u})) RelCat.{u} where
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
    TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u}) ≌ RelCat.{u} :=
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

@[simp]
theorem graphRel_id (X : RelDbl.{u}) : graphRel (𝟙 X) = looseId X := by
  ext x y
  simp

@[simp]
theorem graphRel_comp {X Y Z : RelDbl.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    graphRel (f ≫ g) = graphRel f ⊙ graphRel g := by
  ext x z
  simp

@[simp]
theorem converseGraphRel_id (X : RelDbl.{u}) : converseGraphRel (𝟙 X) = looseId X := by
  ext x y
  exact eq_comm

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
    Type u ⥤ TauCeti.CategoryTheory.Bicategory.Truncation (LooseBicat RelDbl.{u}) where
  obj X := ⟨⟨of X⟩⟩
  map f := TauCeti.CategoryTheory.Bicategory.Truncation.homMk (graphRel (fun x => f x))
  map_id X :=
    (congrArg (TauCeti.CategoryTheory.Bicategory.Truncation.homMk
      (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of X⟩)) (graphRel_id (of X))).trans
      (TauCeti.CategoryTheory.Bicategory.Truncation.homMk_id (⟨of X⟩ : LooseBicat RelDbl.{u}))
  map_comp {X Y Z} f g := by
    have h1 : graphRel (X := of X) (Y := of Z) (fun x => (f ≫ g) x) =
        graphRel (X := of X) (Y := of Y) (fun x => f x) ⊙
          graphRel (X := of Y) (Y := of Z) (fun y => g y) :=
      graphRel_comp (X := of X) (Y := of Y) (Z := of Z) (fun x => f x) (fun y => g y)
    have h : @Eq ((⟨of X⟩ : LooseBicat RelDbl.{u}) ⟶ ⟨of Z⟩)
        (graphRel (X := of X) (Y := of Z) (fun x => (f ≫ g) x))
        ((graphRel (X := of X) (Y := of Y) (fun x => f x) :
          (⟨of X⟩ : LooseBicat RelDbl.{u}) ⟶ ⟨of Y⟩) ≫
          graphRel (X := of Y) (Y := of Z) (fun y => g y)) :=
      h1.trans (LooseBicat.comp_def (a := ⟨of X⟩) (b := ⟨of Y⟩) (c := ⟨of Z⟩)
        (graphRel (fun x => f x)) (graphRel (fun y => g y))).symm
    exact (congrArg (TauCeti.CategoryTheory.Bicategory.Truncation.homMk
      (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Z⟩)) h).trans
      (TauCeti.CategoryTheory.Bicategory.Truncation.homMk_comp
        (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Y⟩) (c := ⟨of Z⟩)
        (graphRel (fun x => f x)) (graphRel (fun y => g y)))

@[simp]
theorem graphTruncationFunctor_obj (X : Type u) :
    graphTruncationFunctor.{u}.obj X = ⟨⟨of X⟩⟩ := (rfl)

@[simp]
theorem graphTruncationFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    graphTruncationFunctor.{u}.map f =
      TauCeti.CategoryTheory.Bicategory.Truncation.homMk
        (B := LooseBicat RelDbl.{u}) (a := ⟨of X⟩) (b := ⟨of Y⟩) (graphRel (fun x => f x)) :=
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

/-- In `LooseBicat RelDbl.{u}`, the graph relation `f_!` is left adjoint to the converse graph
relation `f^*`. -/
def graphRelAdjunction {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    Bicategory.Adjunction (a := (⟨X⟩ : LooseBicat RelDbl.{u})) (b := ⟨Y⟩)
      (graphRel f) (converseGraphRel f) where
  unit := cellMk fun _ _ h => ⟨f _, rfl, h ▸ rfl⟩
  counit := cellMk fun _ _ ⟨_, hy1, hy2⟩ => hy1.symm.trans hy2
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- The kernel relation `f_! ⊙ f^*` is kernel-pair equality `f x = f x'`. -/
theorem graphRel_comp_converseGraphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    graphRel f ⊙ converseGraphRel f = fun x x' => f x = f x' := by
  ext x x'
  exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨f x, rfl, h.symm⟩⟩

/-- The cokernel relation `f^* ⊙ f_!` is equality restricted to `Set.range f`. -/
theorem converseGraphRel_comp_graphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    converseGraphRel f ⊙ graphRel f = fun y y' => y = y' ∧ y ∈ Set.range f := by
  ext y y'
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨h1.symm.trans h2, x, h1⟩, fun ⟨hy, x, hx⟩ => ⟨x, hx, hx.trans hy⟩⟩

/-- A tight arrow in `RelDbl` is an inclusion (the unit `U_X ⇒ f_! ⊙ f^*` is invertible) iff it
is injective. -/
theorem isIso_graphRelAdjunction_unit_iff {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsIso (graphRelAdjunction f).unit ↔ Function.Injective f := by
  rw [IsFlat.isIso_iff_nonempty_inv, IsFlat.le_iff_nonempty_globular, nonempty_globular_iff]
  simp only [LooseBicat.id_def, LooseBicat.comp_def,
    graphRel_comp_converseGraphRel, looseId_apply]
  exact ⟨fun h _ _ hxy => h _ _ hxy, fun h _ _ hxy => h hxy⟩

/-- A tight arrow in `RelDbl` is a cover (the counit `f^* ⊙ f_! ⇒ U_Y` is invertible) iff it is
surjective. -/
theorem isIso_graphRelAdjunction_counit_iff {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    IsIso (graphRelAdjunction f).counit ↔ Function.Surjective f := by
  rw [IsFlat.isIso_iff_nonempty_inv, IsFlat.le_iff_nonempty_globular, nonempty_globular_iff]
  simp only [LooseBicat.id_def, LooseBicat.comp_def,
    converseGraphRel_comp_graphRel, looseId_apply]
  exact ⟨fun h y => (h y y rfl).2, fun h _ _ hy => ⟨hy, by subst hy; exact h _⟩⟩

/-! ### Restriction and extension -/

/-- The restriction `(f, g)^* S` of a relation `S : Loose Z W` along `(f : X ⟶ Z, g : Y ⟶ W)`. -/
def restrictRel {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) : Loose X Y :=
  fun x y => S (f x) (g y)

@[simp]
theorem restrictRel_apply {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W)
    (x : X.obj) (y : Y.obj) :
    restrictRel f S g x y ↔ S (f x) (g y) :=
  Iff.rfl

/-- The equipment formula `(f_! ⊙ S) ⊙ g^* = (f, g)^* S` in `RelDbl`. -/
theorem graphRel_comp_looseComp_converseGraphRel {X Y Z W : RelDbl.{u}}
    (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) :
    (graphRel f ⊙ S) ⊙ converseGraphRel g = restrictRel f S g := by
  ext x y
  simp

/-- The cartesian cell witnessing `restrictRel f S g` as the restriction of `S` along `(f, g)`. -/
def restrictRelCell {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (S : Loose Z W) (g : Y ⟶ W) :
    Cell (restrictRel f S g) S f g :=
  cellMk fun _ _ h => h

/-- Universal property of `restrictRelCell`: cells into `S` over `(h ≫ f, k ≫ g)` correspond
bijectively to cells into `restrictRel f S g` over `(h, k)`. -/
def restrictRelEquiv {X' Y' X Y Z W : RelDbl.{u}}
    {R : Loose X' Y'} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : X' ⟶ X} {k : Y' ⟶ Y} {f' : X' ⟶ Z} {g' : Y' ⟶ W}
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    Cell R (restrictRel f S g) h k ≃ Cell R S f' g' where
  toFun φ := vcomp φ (restrictRelCell f S g) hf hg
  invFun ψ := cellMk fun x' y' hr => by
    have hψ := cell_apply ψ hr
    rw [← hf, ← hg] at hψ
    exact hψ
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem restrictRelEquiv_apply {X' Y' X Y Z W : RelDbl.{u}}
    {R : Loose X' Y'} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : X' ⟶ X} {k : Y' ⟶ Y} {f' : X' ⟶ Z} {g' : Y' ⟶ W}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (φ : Cell R (restrictRel f S g) h k) :
    restrictRelEquiv hf hg φ = vcomp φ (restrictRelCell f S g) hf hg := (rfl)

/-- The extension `∐_{f,g} R` of a relation `R : Loose X Y` along `(f : X ⟶ Z, g : Y ⟶ W)`. -/
def extendRel {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) : Loose Z W :=
  fun z w => ∃ x y, f x = z ∧ g y = w ∧ R x y

@[simp]
theorem extendRel_apply {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W)
    (z : Z.obj) (w : W.obj) :
    extendRel f R g z w ↔ ∃ x y, f x = z ∧ g y = w ∧ R x y :=
  Iff.rfl

/-- The equipment formula `(f^* ⊙ R) ⊙ g_! = ∐_{f,g} R` in `RelDbl`. -/
theorem converseGraphRel_comp_looseComp_graphRel {X Y Z W : RelDbl.{u}}
    (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) :
    (converseGraphRel f ⊙ R) ⊙ graphRel g = extendRel f R g := by
  ext z w
  constructor
  · rintro ⟨y, ⟨x, hfx, hR⟩, hgy⟩
    exact ⟨x, y, hfx, hgy, hR⟩
  · rintro ⟨x, y, hfx, hgy, hR⟩
    exact ⟨y, ⟨x, hfx, hR⟩, hgy⟩

/-- The opcartesian cell witnessing `extendRel f R g` as the extension of `R` along `(f, g)`. -/
def extendRelCell {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (R : Loose X Y) (g : Y ⟶ W) :
    Cell R (extendRel f R g) f g :=
  cellMk fun x y h => ⟨x, y, rfl, rfl, h⟩

/-- Universal property of `extendRelCell`: cells out of `R` over `(f ≫ h, g ≫ k)` correspond
bijectively to cells out of `extendRel f R g` over `(h, k)`. -/
def extendRelEquiv {X Y Z W Z' W' : RelDbl.{u}}
    {R : Loose X Y} {T : Loose Z' W'} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : Z ⟶ Z'} {k : W ⟶ W'} {f' : X ⟶ Z'} {g' : Y ⟶ W'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    Cell (extendRel f R g) T h k ≃ Cell R T f' g' where
  toFun φ := vcomp (extendRelCell f R g) φ hf hg
  invFun ψ := cellMk fun _ _ ⟨x, y, hx, hy, hR⟩ => by
    have hψ := cell_apply ψ hR
    rw [← hf, ← hg] at hψ
    exact hx ▸ hy ▸ hψ
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem extendRelEquiv_apply {X Y Z W Z' W' : RelDbl.{u}}
    {R : Loose X Y} {T : Loose Z' W'} {f : X ⟶ Z} {g : Y ⟶ W}
    {h : Z ⟶ Z'} {k : W ⟶ W'} {f' : X ⟶ Z'} {g' : Y ⟶ W'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (φ : Cell (extendRel f R g) T h k) :
    extendRelEquiv hf hg φ = vcomp (extendRelCell f R g) φ hf hg := (rfl)

@[simp]
theorem restrictRel_id_id {X Y : RelDbl.{u}} (R : Loose X Y) :
    restrictRel (𝟙 X) R (𝟙 Y) = R := by
  ext x y
  simp

@[simp]
theorem extendRel_id_id {X Y : RelDbl.{u}} (R : Loose X Y) :
    extendRel (𝟙 X) R (𝟙 Y) = R := by
  ext x y
  simp

/-- Restriction along `(f, g)` as a functor `LooseHom Z W ⥤ LooseHom X Y`. -/
def restrictRelFunctor {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    LooseHom Z W ⥤ LooseHom X Y where
  obj S := restrictRel f S g
  map α := cellMk fun x y h => cell_apply α h

@[simp]
theorem restrictRelFunctor_obj {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W)
    (S : LooseHom Z W) :
    (restrictRelFunctor f g).obj S = restrictRel f S g := (rfl)

/-- Extension along `(f, g)` as a functor `LooseHom X Y ⥤ LooseHom Z W`. -/
def extendRelFunctor {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    LooseHom X Y ⥤ LooseHom Z W where
  obj R := extendRel f R g
  map α := cellMk fun _ _ ⟨x, y, hx, hy, hR⟩ => ⟨x, y, hx, hy, cell_apply α hR⟩

@[simp]
theorem extendRelFunctor_obj {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W)
    (R : LooseHom X Y) :
    (extendRelFunctor f g).obj R = extendRel f R g := (rfl)

/-- Extension is left adjoint to restriction between the hom-categories of `RelDbl`. -/
def extendRelAdjunction {X Y Z W : RelDbl.{u}} (f : X ⟶ Z) (g : Y ⟶ W) :
    extendRelFunctor f g ⊣ restrictRelFunctor f g :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun _ => cellMk fun x y h => ⟨x, y, rfl, rfl, h⟩
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit :=
        { app := fun _ => cellMk fun _ _ ⟨_, _, hx, hy, h⟩ => hx ▸ hy ▸ h
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }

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

@[simp]
theorem swap_looseId (X : RelDbl.{u}) :
    (Function.swap (looseId X) : Loose X X) = looseId X := by
  ext x y
  exact eq_comm

@[simp]
theorem swap_looseComp {X Y Z : RelDbl.{u}} (R : Loose X Y) (S : Loose Y Z) :
    (Function.swap (R ⊙ S) : Loose Z X) =
      looseComp (a := Z) (b := Y) (c := X) (Function.swap S) (Function.swap R) := by
  ext z x
  simp only [Function.swap, looseComp_apply]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h2, h1⟩ => ⟨y, h1, h2⟩⟩

@[simp]
theorem swap_graphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Function.swap (graphRel f) : Loose Y X) = converseGraphRel f := by
  ext y x
  simp

@[simp]
theorem swap_converseGraphRel {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    (Function.swap (converseGraphRel f) : Loose X Y) = graphRel f := by
  ext x y
  simp

/-- Argument-swapping gives a canonical equivalence on cells of `RelDbl`, corresponding to the
self-duality `RelDblˡᵒᵖ ≅ RelDbl`. -/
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
