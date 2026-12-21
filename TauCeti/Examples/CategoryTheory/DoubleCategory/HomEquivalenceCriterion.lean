/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence

/-!
# Sharpness of the hom-category equivalence criterion

For pseudo double functors between equipments, being part of an equivalence in `DblCat` is
equivalent to inducing an equivalence on the tight category and on every globular hom-category
(Shulman, Corollary 7.9). Neither implication holds for arbitrary pseudo double categories without
restrictions along isomorphisms:

* **Forward direction fails.** The collapse `NonEquipment.terminalEquivalence.hom` from
  `NonEquipment.TwoObjects` to the terminal double category is an equivalence in `DblCat`, yet its
  hom-category functor on `(NonEquipment.left, NonEquipment.right)` has empty domain and nonempty
  codomain, so it is not an equivalence.
* **Backward direction fails.** `IsolatedArrow` has two objects with a unique tight arrow between
  every pair, a single loose arrow in `Loose a b` whenever `a.as ≤ b.as` (in particular, one
  non-identity loose arrow in `Loose left right`), and a cell `PLift (a = b ↔ c = d)` for each
  admissible boundary. The inclusion `IsolatedArrow.fromTerminal` from the terminal double category
  picking `false` is an equivalence on tight categories and on every globular hom-category, yet it
  is not part of any equivalence in `DblCat` because `mapLooseArrow` is not essentially surjective
  at the loose arrow in `Loose left right`.

## Main declarations

* `TauCeti.HomEquivalenceCriterion.not_isEquivalence_terminalEquivalence_hom_mapHomFunctor` and
  `TauCeti.HomEquivalenceCriterion.exists_equivalence_not_isEquivalence_mapHomFunctor`:
  counterexample to the forward implication without equipments.
* `TauCeti.HomEquivalenceCriterion.IsolatedArrow`,
  `TauCeti.HomEquivalenceCriterion.IsolatedArrow.fromTerminal`,
  `TauCeti.HomEquivalenceCriterion.IsolatedArrow.not_exists_equivalence_fromTerminal`, and
  `TauCeti.HomEquivalenceCriterion.exists_isEquivalence_toFunctor_mapHomFunctor_not_equivalence`:
  counterexample to the backward implication without equipments.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  §7, especially Theorem 7.8 and Corollary 7.9.
-/

public section

namespace TauCeti.HomEquivalenceCriterion

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Forward direction fails without equipments -/

/-- The collapse equivalence from `NonEquipment.TwoObjects` to the terminal double category fails
to be an equivalence on the globular hom-category between its two distinct objects. -/
theorem not_isEquivalence_terminalEquivalence_hom_mapHomFunctor :
    ¬ (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
        NonEquipment.left NonEquipment.right).IsEquivalence := by
  intro h
  have : (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right).EssSurj := h.essSurj
  let target : LooseHom (NonEquipment.terminalEquivalence.hom.obj NonEquipment.left)
      (NonEquipment.terminalEquivalence.hom.obj NonEquipment.right) :=
    looseId.{0, 0, 0, 0} (Discrete.mk PUnit.unit)
  let m : Loose.{0, 0, 0, 0} NonEquipment.left NonEquipment.right :=
    (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right).objPreimage target
  exact NonEquipment.left_ne_right ((NonEquipment.nonempty_loose_iff.{0} _ _).mp ⟨m⟩)

/-- An equivalence in `DblCat` need not induce equivalences on all globular hom-categories when
the source is not an equipment. -/
theorem exists_equivalence_not_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      (∃ e : Bicategory.Equivalence D E, e.hom = F) ∧
        ¬ ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal, NonEquipment.terminalEquivalence.hom,
    ⟨NonEquipment.terminalEquivalence, rfl⟩,
    fun h => not_isEquivalence_terminalEquivalence_hom_mapHomFunctor
      (h NonEquipment.left NonEquipment.right)⟩

/-! ### Backward direction fails without equipments -/

/-- Two objects with a unique tight arrow between every pair, loose arrows given by `a.as ≤ b.as`
on `Bool`, and cells `PLift (a = b ↔ c = d)`. The type alias separates this double category from
other structures on `Codiscrete Bool`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def IsolatedArrow := Codiscrete Bool

namespace IsolatedArrow

instance : Category IsolatedArrow := Codiscrete.instCategory Bool

instance (a b : IsolatedArrow) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- The object corresponding to `false : Bool`. -/
def left : IsolatedArrow := Codiscrete.mk false

/-- The object corresponding to `true : Bool`. -/
def right : IsolatedArrow := Codiscrete.mk true

/-- Loose arrows record `a.as ≤ b.as` in `Bool`; cells exist iff the top and bottom are either
both identity-endpoint arrows or both non-identity arrows. -/
instance : PseudoDoubleCategoryStruct IsolatedArrow where
  Loose a b := PLift (a.as ≤ b.as)
  Cell {a b c d} _ _ _ _ := PLift (a = b ↔ c = d)
  looseId _ := ⟨le_rfl⟩
  looseComp m n := ⟨m.down.trans n.down⟩
  cellId _ := ⟨Iff.rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨iff_of_true rfl rfl⟩
  hcomp {a b c a' b' c'} {m m' n n'} {_ _ _} α β :=
    ⟨by
      have htop : a = c ↔ a = b ∧ b = c :=
        ⟨fun h => by
          have hab : a.as = b.as := le_antisymm m.down (h ▸ m'.down)
          exact ⟨Codiscrete.ext hab, Codiscrete.ext (hab.symm.trans (congrArg Codiscrete.as h))⟩,
          fun ⟨h1, h2⟩ => h1.trans h2⟩
      have hbot : a' = c' ↔ a' = b' ∧ b' = c' :=
        ⟨fun h => by
          have hab : a'.as = b'.as := le_antisymm n.down (h ▸ n'.down)
          exact ⟨Codiscrete.ext hab, Codiscrete.ext (hab.symm.trans (congrArg Codiscrete.as h))⟩,
          fun ⟨h1, h2⟩ => h1.trans h2⟩
      exact htop.trans ((and_congr α.down β.down).trans hbot.symm)⟩
  leftUnitor _ := ⟨Iff.rfl⟩
  leftUnitorInv _ := ⟨Iff.rfl⟩
  rightUnitor _ := ⟨Iff.rfl⟩
  rightUnitorInv _ := ⟨Iff.rfl⟩
  associator _ _ _ := ⟨Iff.rfl⟩
  associatorInv _ _ _ := ⟨Iff.rfl⟩

/-- The pseudo double category structure on `IsolatedArrow`. All axioms hold by proof
irrelevance on `PLift`. -/
instance : PseudoDoubleCategory IsolatedArrow where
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

instance (a b : IsolatedArrow) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton (PLift (a.as ≤ b.as)))

instance {a b c d : IsolatedArrow} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (a = b ↔ c = d)))

/-- The inclusion of the terminal double category picking `left`. -/
def fromTerminal : DblCat.terminal ⟶ DblCat.of IsolatedArrow where
  toFunctor := Functor.fromPUnit left
  mapLoose _ := ⟨le_rfl⟩
  mapCell _ := ⟨Iff.rfl⟩
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := Subsingleton.elim (α := PLift _) _ _
  mapComp_naturality _ _ := Subsingleton.elim (α := PLift _) _ _
  mapComp_assoc _ _ _ := Subsingleton.elim (α := PLift _) _ _
  mapUnit_left _ := Subsingleton.elim (α := PLift _) _ _
  mapUnit_right _ := Subsingleton.elim (α := PLift _) _ _

theorem fromTerminal_obj (a : Discrete PUnit) : fromTerminal.obj a = left := by
  rfl

@[simp]
theorem fromTerminal_toFunctor : fromTerminal.toFunctor = Functor.fromPUnit left := by
  rfl

/-- The tight functor of `fromTerminal` is an equivalence because `IsolatedArrow` is a nonempty
codiscrete category. -/
instance isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence := by
  refine
    { faithful := ⟨fun _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _⟩
      full := ⟨fun {X Y} f => ⟨Discrete.eqToHom (Subsingleton.elim X.as Y.as),
        ((Codiscrete.uniqueHom _ _).uniq _).trans ((Codiscrete.uniqueHom _ _).uniq f).symm⟩⟩
      essSurj := ⟨fun a => ⟨⟨PUnit.unit⟩, ⟨by
        rw [fromTerminal_obj]
        exact Codiscrete.iso left a⟩⟩⟩ }

/-- Every globular hom-category functor induced by `fromTerminal` is an equivalence between
terminal categories. -/
theorem isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  refine
    { faithful := ⟨fun _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _⟩
      full := ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim (α := PLift _) _ _⟩⟩
      essSurj := ⟨fun m =>
        ⟨PUnit.unit, ⟨{
          hom := ⟨Iff.rfl⟩
          inv := ⟨Iff.rfl⟩
          hom_inv_id := Subsingleton.elim (α := PLift _) _ _
          inv_hom_id := Subsingleton.elim (α := PLift _) _ _ }⟩⟩⟩ }

/-- `fromTerminal` is not part of an equivalence in `DblCat`: its loose-arrow functor cannot
essentially hit the isolated non-identity loose arrow in `Loose left right`. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal (DblCat.of IsolatedArrow),
      e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  have : fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.EssSurj := by
    have hE : e.toLooseArrow.functor.IsEquivalence := e.toLooseArrow.isEquivalence_functor
    rw [e.toLooseArrow_functor, he] at hE
    exact hE.essSurj
  let Y : LooseArrow IsolatedArrow := ⟨left, right, ⟨Bool.false_le true⟩⟩
  let φ := (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objObjPreimageIso Y).hom
  have h : left = right := by
    have hsrc : (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.obj
        (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objPreimage Y)).src = left := by
      simp
    have htgt : (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.obj
        (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objPreimage Y)).tgt = left := by
      simp
    exact φ.cell.down.mp (hsrc.trans htgt.symm)
  exact Bool.false_ne_true (congrArg Codiscrete.as h)

end IsolatedArrow

/-- A pseudo double functor can be an equivalence on the tight category and on every globular
hom-category without being part of an equivalence in `DblCat`. -/
theorem exists_isEquivalence_toFunctor_mapHomFunctor_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of IsolatedArrow, IsolatedArrow.fromTerminal,
    IsolatedArrow.isEquivalence_fromTerminal_toFunctor,
    IsolatedArrow.isEquivalence_fromTerminal_mapHomFunctor,
    IsolatedArrow.not_exists_equivalence_fromTerminal⟩

end TauCeti.HomEquivalenceCriterion
