/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment

/-!
# Sharpness of the hom-category equivalence criterion for equipments

Shulman's Corollary 7.9 states that a pseudo double functor `F : D ⟶ E` between equipments is part
of an equivalence in `DblCat` iff its tight functor and every globular hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` are equivalences. Neither implication holds for
arbitrary pseudo double categories, and both equipment assumptions are necessary:

1. **Forward direction without `IsEquipment D`**: in `NonEquipment.terminalEquivalence`, the
   collapse `NonEquipment.TwoObjects ⟶ Discrete PUnit` is an equivalence in `DblCat` into an
   equipment, yet the hom-category functor from the empty category `LooseHom left right` to the
   nonempty terminal hom-category is not essentially surjective.
2. **Backward direction without `IsEquipment E`**: `ExtraLoose` adds a non-unit endoloose arrow at
   one of two isomorphic objects of `Codiscrete Bool` with no cells to or from unit loose arrows.
   The inclusion `includeLeft` from the terminal equipment is an equivalence on tight categories
   and on every globular hom-category, yet fails to be essentially surjective on `LooseArrow`.
3. **Backward direction without `IsEquipment D`**: `DiagonalCells` and `ChaoticArrow` both live
   on the poset `Bool` with a unique loose arrow between every pair of objects; `DiagonalCells`
   allows a cell with frames `(f, g)` only when `f` and `g` are both identities or both
   non-identities, while `ChaoticArrow` allows all cells. The identity-on-objects functor
   `forgetDiagonal` is an equivalence on tight categories and on all globular hom-categories into
   an equipment, yet fails to be full on non-globular cells.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 7.8 and Corollary 7.9.
-/

public section

namespace TauCeti.HomEquivalenceCriterion

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Forward implication fails without `IsEquipment D` -/

/-- The equivalence `NonEquipment.terminalEquivalence` fails to be essentially surjective on the
hom-category between the two distinct objects of `NonEquipment.TwoObjects`. -/
theorem not_isEquivalence_mapHomFunctor_toTerminal :
    ¬ (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
        NonEquipment.left NonEquipment.right).IsEquivalence := by
  intro h
  rw [NonEquipment.terminalEquivalence_hom] at h
  let F := (StrictPseudoDoubleFunctor.toTerminal NonEquipment.TwoObjects).toPseudoDoubleFunctor
  have hobj : F.obj NonEquipment.left = F.obj NonEquipment.right :=
    Subsingleton.elim (α := Discrete PUnit.{1}) _ _
  let y : LooseHom (F.obj NonEquipment.left) (F.obj NonEquipment.right) :=
    hobj ▸ looseId.{0, 0, 0, 0} (F.obj NonEquipment.left)
  let x := (F.toPrelaxDoubleFunctor.mapHomFunctor
    NonEquipment.left NonEquipment.right).objPreimage y
  exact NonEquipment.left_ne_right x.down

/-- An equivalence in `DblCat` into an equipment need not induce equivalences on all globular
hom-categories when the domain is not an equipment. -/
theorem exists_equivalence_not_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E) (a b : D),
      IsEquipment E ∧ ¬ IsEquipment D ∧
        ¬ (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal, NonEquipment.terminalEquivalence,
    NonEquipment.left, NonEquipment.right, isEquipment_discretePUnit,
    NonEquipment.not_isEquipment, not_isEquivalence_mapHomFunctor_toTerminal⟩

/-! ### Backward implication fails without `IsEquipment E` -/

/-- Two isomorphic objects with an extra non-unit endoloose arrow at `right`, isolated from all
unit loose arrows. The alias separates this pseudo double category from other structures on
`Codiscrete Bool`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def ExtraLoose := Codiscrete Bool

instance : Category ExtraLoose := Codiscrete.instCategory Bool

instance (a b : ExtraLoose) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- The object of `ExtraLoose` whose endoloose category has only the identity loose arrow. -/
def extraLeft : ExtraLoose := Codiscrete.mk false

/-- The object of `ExtraLoose` carrying an additional non-unit endoloose arrow. -/
def extraRight : ExtraLoose := Codiscrete.mk true

theorem extraLeft_ne_extraRight : extraLeft ≠ extraRight := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows of `ExtraLoose` exist only between equal objects; the extra arrow `true` exists
only at `extraRight`, and cells preserve the Boolean tag. -/
instance : PseudoDoubleCategoryStruct.{0, 0, 0, 0} ExtraLoose where
  Loose a b := { p : Bool // a = b ∧ (p = true → a = extraRight) }
  Cell m n _ _ := PLift (m.val = n.val)
  looseId _ := ⟨false, rfl, by simp⟩
  looseComp m n := ⟨m.val || n.val, m.property.1.trans n.property.1, fun h => by
    cases Bool.or_eq_true _ _ |>.mp h with
    | inl hm => exact m.property.2 hm
    | inr hn => exact m.property.1.trans (n.property.2 hn)⟩
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨by dsimp only; rw [α.down, β.down]⟩
  leftUnitor m := ⟨Bool.false_or m.val⟩
  leftUnitorInv m := ⟨(Bool.false_or m.val).symm⟩
  rightUnitor m := ⟨Bool.or_false m.val⟩
  rightUnitorInv m := ⟨(Bool.or_false m.val).symm⟩
  associator m n p := ⟨Bool.or_assoc m.val n.val p.val⟩
  associatorInv m n p := ⟨(Bool.or_assoc m.val n.val p.val).symm⟩

instance : PseudoDoubleCategory.{0, 0, 0, 0} ExtraLoose where
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := rfl
  hcomp_cellId _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl
  leftUnitor_vcomp_inv _ := rfl
  leftUnitorInv_vcomp _ := rfl
  rightUnitor_vcomp_inv _ := rfl
  rightUnitorInv_vcomp _ := rfl
  associator_vcomp_inv _ _ _ := rfl
  associatorInv_vcomp _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  associator_naturality _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance {a b c d : ExtraLoose} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (m.val = n.val)))

/-- The extra non-unit endoloose arrow at `extraRight`. -/
def extraLoop : Loose extraRight extraRight :=
  ⟨true, rfl, fun _ => rfl⟩

/-- `srcTgt ExtraLoose` is not an isofibration: the isomorphism `(extraLeft, extraLeft) ≅
(extraRight, extraRight)` has no lift into `extraLoop`. -/
theorem not_isIsofibration_srcTgt_extraLoose :
    ¬ (PseudoDoubleCategory.srcTgt ExtraLoose).IsIsofibration := by
  intro h
  let a : LooseArrow ExtraLoose := ⟨extraRight, extraRight, extraLoop⟩
  let e : (extraLeft, extraLeft) ≅ (PseudoDoubleCategory.srcTgt ExtraLoose).obj a :=
    (Codiscrete.iso extraLeft extraRight).prod (Codiscrete.iso extraLeft extraRight)
  obtain ⟨b, φ, hφ⟩ := Functor.IsIsofibration.exists_iso_lift'
    (p := PseudoDoubleCategory.srcTgt ExtraLoose) e
  have hdom : (b.src, b.tgt) = (extraLeft, extraLeft) :=
    CategoryTheory.IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt ExtraLoose) e.hom φ.hom
  have hbsrc : b.src = extraLeft := congrArg Prod.fst hdom
  have htag : b.loose.val = true := φ.hom.cell.down
  exact extraLeft_ne_extraRight (hbsrc.symm.trans (b.loose.property.2 htag))

/-- `ExtraLoose` is not an equipment because its source–target functor is not an isofibration. -/
theorem not_isEquipment_extraLoose : ¬ IsEquipment ExtraLoose := by
  intro _
  exact not_isIsofibration_srcTgt_extraLoose inferInstance

/-- Inclusion of the terminal double category at `extraLeft`. -/
def includeLeft : PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraLoose where
  toFunctor := Functor.fromPUnit.{0, 0} extraLeft
  mapLoose _ := looseId extraLeft
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := rfl
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem includeLeft_toFunctor : includeLeft.toFunctor = Functor.fromPUnit.{0, 0} extraLeft :=
  (rfl)

/-- The tight functor of `includeLeft` is an equivalence of categories. -/
theorem isEquivalence_includeLeft_toFunctor : includeLeft.toFunctor.IsEquivalence :=
  ({ functor := includeLeft.toFunctor
     inverse := { obj _ := Discrete.mk PUnit.unit, map _ := 𝟙 _ }
     unitIso := NatIso.ofComponents fun _ => Discrete.eqToIso (Subsingleton.elim _ _)
     counitIso := Codiscrete.natIso } :
    Discrete PUnit.{1} ≌ ExtraLoose).isEquivalence_functor

/-- Every globular hom-category functor induced by `includeLeft` is an equivalence. -/
theorem isEquivalence_includeLeft_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (includeLeft.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have huniq : ∀ m : Loose (includeLeft.obj a) (includeLeft.obj b),
      m = looseId extraLeft := fun m => by
    apply Subtype.ext
    cases hm : m.val with
    | false => rfl
    | true => exact (extraLeft_ne_extraRight (m.property.2 hm)).elim
  have hsub : ∀ m n : LooseHom (includeLeft.obj a) (includeLeft.obj b),
      ∀ α β : m ⟶ n, α = β := fun _ _ α β => PLift.ext_iff.mpr rfl
  exact
    ({ functor := includeLeft.toPrelaxDoubleFunctor.mapHomFunctor a b
       inverse :=
         { obj _ := (Subsingleton.elim a b ▸ looseId.{0, 0, 0, 0} a : LooseHom a b)
           map _ := 𝟙 _ }
       unitIso := NatIso.ofComponents fun _ =>
         eqToIso (by exact @Subsingleton.elim (Loose.{0, 0, 0, 0} a b) _ _ _)
       counitIso := NatIso.ofComponents (fun y => eqToIso (huniq y).symm)
         fun _ => hsub _ _ _ _ } :
      LooseHom a b ≌ LooseHom (includeLeft.obj a) (includeLeft.obj b)).isEquivalence_functor

/-- `includeLeft` is not part of an equivalence in `DblCat` because `extraLoop` is not in the
essential image on `LooseArrow`. -/
theorem not_exists_equivalence_includeLeft :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal (DblCat.of ExtraLoose),
        e.hom = includeLeft := by
  rintro ⟨e, he⟩
  have : includeLeft.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
    rw [← he, ← e.toLooseArrow_functor]
    infer_instance
  let y : LooseArrow ExtraLoose := ⟨extraRight, extraRight, extraLoop⟩
  let iso := includeLeft.toPrelaxDoubleFunctor.mapLooseArrow.objObjPreimageIso y
  have htag : (false : Bool) = true := iso.hom.cell.down
  exact Bool.false_ne_true htag

/-- A pseudo double functor from an equipment into a non-equipment can be an equivalence on tight
categories and on all globular hom-categories without being an equivalence in `DblCat`. -/
theorem exists_isEquivalence_tight_and_hom_not_equivalence_of_not_isEquipment_cod :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧ ¬ IsEquipment E ∧
        F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of ExtraLoose, includeLeft, isEquipment_discretePUnit,
    not_isEquipment_extraLoose, isEquivalence_includeLeft_toFunctor,
    isEquivalence_includeLeft_mapHomFunctor, not_exists_equivalence_includeLeft⟩

/-! ### Backward implication fails without `IsEquipment D` -/

/-- The poset `Bool` equipped with a unique loose arrow between any two objects and a cell with
frames `(f, g)` iff `f` and `g` are either both identities or both non-identities. -/
-- Exposed to reuse the `Preorder` category instance on `Bool`.
@[expose]
def DiagonalCells := Bool

instance : PartialOrder DiagonalCells := inferInstanceAs (PartialOrder Bool)

instance : Category DiagonalCells := Preorder.smallCategory DiagonalCells

/-- The poset `Bool` equipped with a unique loose arrow between any two objects and a unique cell
for every boundary. -/
-- Exposed to reuse the `Preorder` category instance on `Bool`.
@[expose]
def ChaoticArrow := Bool

instance : PartialOrder ChaoticArrow := inferInstanceAs (PartialOrder Bool)

instance : Category ChaoticArrow := Preorder.smallCategory ChaoticArrow

instance : PseudoDoubleCategoryStruct.{0, 0, 0, 0} DiagonalCells where
  Loose _ _ := PUnit.{1}
  Cell {a b c d} _ _ _ _ := PLift (a = c ↔ b = d)
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
  cellId _ := ⟨by simp⟩
  vcomp {a b c d e e' _ _ _ f g f' g' _ _} α β _ _ :=
    ⟨by
      have hac : a ≤ c := leOfHom f
      have hbd : b ≤ d := leOfHom g
      have hce : c ≤ e := leOfHom f'
      have hde : d ≤ e' := leOfHom g'
      exact ⟨fun h => by
          subst h
          have : a = c := le_antisymm hac hce
          subst this
          exact (α.down.mp rfl).trans (β.down.mp rfl),
        fun h => by
          subst h
          have : b = d := le_antisymm hbd hde
          subst this
          exact (α.down.mpr rfl).trans (β.down.mpr rfl)⟩⟩
  unitCell _ := ⟨Iff.rfl⟩
  hcomp α β := ⟨α.down.trans β.down⟩
  leftUnitor _ := ⟨by simp⟩
  leftUnitorInv _ := ⟨by simp⟩
  rightUnitor _ := ⟨by simp⟩
  rightUnitorInv _ := ⟨by simp⟩
  associator _ _ _ := ⟨by simp⟩
  associatorInv _ _ _ := ⟨by simp⟩

instance : PseudoDoubleCategory.{0, 0, 0, 0} DiagonalCells where
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := rfl
  hcomp_cellId _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl
  leftUnitor_vcomp_inv _ := rfl
  leftUnitorInv_vcomp _ := rfl
  rightUnitor_vcomp_inv _ := rfl
  rightUnitorInv_vcomp _ := rfl
  associator_vcomp_inv _ _ _ := rfl
  associatorInv_vcomp _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  associator_naturality _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : PseudoDoubleCategoryStruct.{0, 0, 0, 0} ChaoticArrow where
  Loose _ _ := PUnit.{1}
  Cell _ _ _ _ := PUnit.{1}
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
  cellId _ := PUnit.unit
  vcomp _ _ _ _ := PUnit.unit
  unitCell _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  leftUnitor _ := PUnit.unit
  leftUnitorInv _ := PUnit.unit
  rightUnitor _ := PUnit.unit
  rightUnitorInv _ := PUnit.unit
  associator _ _ _ := PUnit.unit
  associatorInv _ _ _ := PUnit.unit

instance : PseudoDoubleCategory.{0, 0, 0, 0} ChaoticArrow where
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := rfl
  hcomp_cellId _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl
  leftUnitor_vcomp_inv _ := rfl
  leftUnitorInv_vcomp _ := rfl
  rightUnitor_vcomp_inv _ := rfl
  rightUnitorInv_vcomp _ := rfl
  associator_vcomp_inv _ _ _ := rfl
  associatorInv_vcomp _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  associator_naturality _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (a b : DiagonalCells) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton PUnit.{1})

instance {a b c d : DiagonalCells} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (a = c ↔ b = d)))

instance (a b : ChaoticArrow) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton PUnit.{1})

instance {a b c d : ChaoticArrow} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton PUnit.{1})

/-- `ChaoticArrow` is an equipment since every boundary has a unique cell. -/
instance isEquipment_chaoticArrow : IsEquipment ChaoticArrow where
  nonempty_companion _ :=
    ⟨{ loose := PUnit.unit
       counit := PUnit.unit
       unit := PUnit.unit
       unit_vcomp_counit := rfl
       leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := rfl }⟩
  nonempty_conjoint _ :=
    ⟨{ loose := PUnit.unit
       counit := PUnit.unit
       unit := PUnit.unit
       unit_vcomp_counit := rfl
       rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := rfl }⟩

/-- The unique non-identity tight arrow `false ⟶ true` in `DiagonalCells`. -/
def step : (false : DiagonalCells) ⟶ true :=
  homOfLE (Bool.false_le true)

/-- `DiagonalCells` is not an equipment because `step : false ⟶ true` has no companion. -/
theorem not_isEquipment_diagonalCells : ¬ IsEquipment DiagonalCells := by
  intro h
  obtain ⟨F⟩ := h.nonempty_companion step
  exact Bool.false_ne_true ((PLift.down F.counit).mpr rfl)

/-- The identity-on-tight-arrows pseudo double functor `DiagonalCells → ChaoticArrow`. -/
def forgetDiagonal : PseudoDoubleFunctor DiagonalCells ChaoticArrow where
  toFunctor := 𝟭 Bool
  mapLoose _ := PUnit.unit
  mapCell _ := PUnit.unit
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := rfl
  mapComp_assoc _ _ _ := rfl
  mapUnit_left _ := rfl
  mapUnit_right _ := rfl

@[simp]
theorem forgetDiagonal_toFunctor : forgetDiagonal.toFunctor = 𝟭 Bool := (rfl)

/-- The tight functor of `forgetDiagonal` is an equivalence (it is the identity). -/
theorem isEquivalence_forgetDiagonal_toFunctor : forgetDiagonal.toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 Bool).IsEquivalence

/-- Every globular hom-category functor induced by `forgetDiagonal` is an equivalence. -/
theorem isEquivalence_forgetDiagonal_mapHomFunctor (a b : DiagonalCells) :
    (forgetDiagonal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ({ functor := forgetDiagonal.toPrelaxDoubleFunctor.mapHomFunctor a b
     inverse := { obj _ := (PUnit.unit : LooseHom a b), map _ := ⟨by simp⟩ }
     unitIso := NatIso.ofComponents fun _ =>
       eqToIso (@Subsingleton.elim (Loose a b) _ _ _)
     counitIso := NatIso.ofComponents fun _ =>
       eqToIso (@Subsingleton.elim (Loose (forgetDiagonal.obj a) (forgetDiagonal.obj b)) _ _ _) } :
    LooseHom a b ≌ LooseHom (forgetDiagonal.obj a) (forgetDiagonal.obj b)).isEquivalence_functor

/-- `forgetDiagonal` is not part of an equivalence in `DblCat` because it is not full on
non-globular cells. -/
theorem not_exists_equivalence_forgetDiagonal :
    ¬ ∃ e : Bicategory.Equivalence (DblCat.of DiagonalCells) (DblCat.of ChaoticArrow),
        e.hom = forgetDiagonal := by
  rintro ⟨e, he⟩
  have : forgetDiagonal.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
    rw [← he, ← e.toLooseArrow_functor]
    infer_instance
  let X : LooseArrow DiagonalCells := ⟨false, true, PUnit.unit⟩
  let Y : LooseArrow DiagonalCells := ⟨true, true, PUnit.unit⟩
  let ψ : forgetDiagonal.toPrelaxDoubleFunctor.mapLooseArrow.obj X ⟶
      forgetDiagonal.toPrelaxDoubleFunctor.mapLooseArrow.obj Y :=
    ⟨step, 𝟙 true, PUnit.unit⟩
  obtain ⟨φ, _⟩ := forgetDiagonal.toPrelaxDoubleFunctor.mapLooseArrow.map_surjective ψ
  exact Bool.false_ne_true (φ.cell.down.mpr rfl)

/-- A pseudo double functor from a non-equipment into an equipment can be an equivalence on tight
categories and on all globular hom-categories without being an equivalence in `DblCat`. -/
theorem exists_isEquivalence_tight_and_hom_not_equivalence_of_not_isEquipment_dom :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      ¬ IsEquipment D ∧ IsEquipment E ∧
        F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.of DiagonalCells, DblCat.of ChaoticArrow, forgetDiagonal,
    not_isEquipment_diagonalCells, isEquipment_chaoticArrow,
    isEquivalence_forgetDiagonal_toFunctor, isEquivalence_forgetDiagonal_mapHomFunctor,
    not_exists_equivalence_forgetDiagonal⟩

end TauCeti.HomEquivalenceCriterion
