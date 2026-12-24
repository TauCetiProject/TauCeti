/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence

/-!
# Failure of the hom-category equivalence criterion for general pseudo double categories

For pseudo double categories that are not equipments, neither implication of Shulman's Corollary 7.9
holds:

1. **Forward direction fails**: collapsing `NonEquipment.TwoObjects` to the terminal double category
   is an equivalence in `DblCat`, yet its induced functor on `LooseHom left right` maps the empty
   category to the terminal category and is not an equivalence.
2. **Converse direction fails**: on `OrderedBool`, two objects have a unique tight arrow between
   each pair, a unique loose arrow `Loose a b` iff `a.as ≤ b.as`, and a unique cell with boundary
   `(m, n, f, g)` iff `(a = b) ↔ (c = d)`. The inclusion from the terminal double category sending
   the unique object to `left` is an equivalence on tight categories and on every globular
   hom-category, yet is not an equivalence in `DblCat` because `Loose left right` is not in its
   essential image in `LooseArrow OrderedBool`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Corollary 7.9.
-/

public section

namespace TauCeti.Examples.LocalEquivalence

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Failure of the forward direction -/

/-- The collapse from `NonEquipment.TwoObjects` to the terminal double category is not an
equivalence on `LooseHom left right`, since the domain is empty and the codomain is inhabited. -/
theorem not_isEquivalence_toTerminal_mapHomFunctor_left_right :
    ¬ ((StrictPseudoDoubleFunctor.toTerminal NonEquipment.TwoObjects).toPseudoDoubleFunctor
        |>.toPrelaxDoubleFunctor.mapHomFunctor
        NonEquipment.left NonEquipment.right).IsEquivalence := by
  intro _
  let G :=
    (StrictPseudoDoubleFunctor.toTerminal NonEquipment.TwoObjects).toPseudoDoubleFunctor
  let F := G.toPrelaxDoubleFunctor.mapHomFunctor NonEquipment.left NonEquipment.right
  let m : LooseHom (G.obj NonEquipment.left) (G.obj NonEquipment.right) := PUnit.unit
  exact NonEquipment.left_ne_right (F.objPreimage m).down

/-- An equivalence in `DblCat` need not induce equivalences on all globular hom-categories when
the source is not an equipment. -/
theorem exists_equivalence_not_forall_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      (∃ e : Bicategory.Equivalence D E, e.hom = F) ∧
        ¬ ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal,
    NonEquipment.terminalEquivalence.hom,
    ⟨NonEquipment.terminalEquivalence, rfl⟩,
    fun h => by
      have h' := h NonEquipment.left NonEquipment.right
      rw [NonEquipment.terminalEquivalence_hom] at h'
      exact not_isEquivalence_toTerminal_mapHomFunctor_left_right h'⟩

/-! ### Failure of the converse direction -/

/-- Two objects with a unique tight arrow between every pair, carrying a unique loose arrow
`Loose a b` when `a.as ≤ b.as` and a unique cell when top and bottom agree on endpoint equality. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def OrderedBool := Codiscrete Bool

instance : Category OrderedBool := Codiscrete.instCategory Bool

instance (a b : OrderedBool) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- The object corresponding to `false`. -/
def left : OrderedBool := Codiscrete.mk false

/-- The object corresponding to `true`. -/
def right : OrderedBool := Codiscrete.mk true

@[simp]
theorem left_as : left.as = false := (rfl)

@[simp]
theorem right_as : right.as = true := (rfl)

theorem left_ne_right : left ≠ right := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows are lifted inequalities `a.as ≤ b.as`; cells witness that top and bottom are
either both identities or both non-identity loose arrows. -/
instance : PseudoDoubleCategoryStruct OrderedBool where
  Loose a b := PLift (a.as ≤ b.as)
  Cell {a b c d} _ _ _ _ := PLift ((a = b) ↔ (c = d))
  looseId _ := ⟨le_rfl⟩
  looseComp m n := ⟨m.down.trans n.down⟩
  cellId _ := ⟨Iff.rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨by simp⟩
  hcomp {a b c a' b' c'} {m m' n n'} _ _ _ α β :=
    have eq_iff : ∀ {x y z : OrderedBool}, x.as ≤ y.as → y.as ≤ z.as → (x = z ↔ x = y ∧ y = z) :=
      fun hxy hyz =>
        ⟨fun hxz =>
          ⟨Codiscrete.ext (le_antisymm hxy (hyz.trans (by rw [hxz]))),
           Codiscrete.ext (le_antisymm hyz ((by rw [hxz] : _ ≤ _).trans hxy))⟩,
         fun ⟨h1, h2⟩ => h1.trans h2⟩
    ⟨(eq_iff m.down m'.down).trans
      ((and_congr α.down β.down).trans (eq_iff n.down n'.down).symm)⟩
  leftUnitor _ := ⟨Iff.rfl⟩
  leftUnitorInv _ := ⟨Iff.rfl⟩
  rightUnitor _ := ⟨Iff.rfl⟩
  rightUnitorInv _ := ⟨Iff.rfl⟩
  associator _ _ _ := ⟨Iff.rfl⟩
  associatorInv _ _ _ := ⟨Iff.rfl⟩

instance (a b : OrderedBool) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton (PLift (a.as ≤ b.as)))

instance {a b c d : OrderedBool} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift ((a = b) ↔ (c = d))))

/-- The pseudo double category on `OrderedBool`. -/
instance : PseudoDoubleCategory OrderedBool where
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  unitCell_id _ := Subsingleton.elim _ _
  unitCell_comp _ _ _ := Subsingleton.elim _ _
  hcomp_cellId _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_vcomp_inv _ := Subsingleton.elim _ _
  leftUnitorInv_vcomp _ := Subsingleton.elim _ _
  rightUnitor_vcomp_inv _ := Subsingleton.elim _ _
  rightUnitorInv_vcomp _ := Subsingleton.elim _ _
  associator_vcomp_inv _ _ _ := Subsingleton.elim _ _
  associatorInv_vcomp _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- `OrderedBool` is a strict pseudo double category. -/
instance : PseudoDoubleCategory.Strict OrderedBool where
  looseId_looseComp _ := Subsingleton.elim _ _
  looseComp_looseId _ := Subsingleton.elim _ _
  looseComp_assoc _ _ _ := Subsingleton.elim _ _
  leftUnitor_eqToHom _ := Subsingleton.elim _ _
  rightUnitor_eqToHom _ := Subsingleton.elim _ _
  associator_eqToHom _ _ _ := Subsingleton.elim _ _

/-- There is a loose arrow `Loose a b` in `OrderedBool` iff `a.as ≤ b.as`. -/
@[simp]
theorem nonempty_loose_iff (a b : OrderedBool) : Nonempty (Loose a b) ↔ a.as ≤ b.as :=
  ⟨fun ⟨m⟩ => m.down, fun h => ⟨⟨h⟩⟩⟩

/-- There is a cell in `OrderedBool` with boundary `(m, n, f, g)` iff `a = b ↔ c = d`. -/
@[simp]
theorem nonempty_cell_iff {a b c d : OrderedBool} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Nonempty (Cell m n f g) ↔ (a = b ↔ c = d) :=
  ⟨fun ⟨α⟩ => α.down, fun h => ⟨⟨h⟩⟩⟩

/-- The pseudo double functor from the terminal double category picking `left`, with identity
comparisons. -/
def fromTerminal : DblCat.terminal ⟶ DblCat.of OrderedBool where
  toFunctor := Functor.fromPUnit left
  mapLoose _ := ⟨le_rfl⟩
  mapCell _ := ⟨by simp⟩
  mapCell_id _ := @Subsingleton.elim (PLift _) _ _ _
  mapCell_vcomp _ _ _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := @Subsingleton.elim (PLift _) _ _ _
  mapComp_naturality _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapComp_assoc _ _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit_left _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit_right _ := @Subsingleton.elim (PLift _) _ _ _

@[simp]
theorem fromTerminal_toFunctor : fromTerminal.toFunctor = Functor.fromPUnit left := (rfl)

/-- The tight functor of `fromTerminal` is an equivalence of categories. -/
theorem isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence :=
  let inv : OrderedBool ⥤ Discrete PUnit := (Functor.const OrderedBool).obj ⟨PUnit.unit⟩
  let e : Discrete PUnit ≌ OrderedBool :=
    CategoryTheory.Equivalence.mk fromTerminal.toFunctor inv
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)
      (NatIso.ofComponents (fun a => Codiscrete.iso left a) fun _ => Subsingleton.elim _ _)
  e.isEquivalence_functor

/-- Every globular hom-category functor of `fromTerminal` is an equivalence. -/
theorem isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  let F := fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b
  let inv : LooseHom (fromTerminal.obj a) (fromTerminal.obj b) ⥤ LooseHom a b :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let e : LooseHom a b ≌ LooseHom (fromTerminal.obj a) (fromTerminal.obj b) :=
    CategoryTheory.Equivalence.mk F inv
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
      (NatIso.ofComponents (fun n => eqToIso (@Subsingleton.elim (PLift _) _ (F.obj (inv.obj n)) n))
        fun _ => @Subsingleton.elim (PLift _) _ _ _)
  e.isEquivalence_functor

/-- `fromTerminal` is not part of an equivalence in `DblCat`, since `Loose left right` is not in
the essential image of `fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow`. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal (DblCat.of OrderedBool),
        e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  have hEq : fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
    rw [← he, ← e.toLooseArrow_functor]
    infer_instance
  let X : LooseArrow OrderedBool := ⟨left, right, ⟨Bool.false_le true⟩⟩
  let Y : LooseArrow (Discrete PUnit) :=
    fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objPreimage X
  let i : fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.obj Y ≅ X :=
    fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objObjPreimageIso X
  exact left_ne_right (i.hom.cell.down.mp rfl)

/-- A pseudo double functor that is an equivalence on tight categories and on every globular
hom-category need not be an equivalence in `DblCat` when the target is not an equipment. -/
theorem exists_isEquivalence_tight_mapHomFunctor_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of OrderedBool, fromTerminal,
    isEquivalence_fromTerminal_toFunctor,
    isEquivalence_fromTerminal_mapHomFunctor,
    not_exists_equivalence_fromTerminal⟩

end TauCeti.Examples.LocalEquivalence
