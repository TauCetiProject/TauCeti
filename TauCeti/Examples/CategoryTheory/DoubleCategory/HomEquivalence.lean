/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment

/-!
# Sharpness counterexamples for the hom-category equivalence criterion

Between equipments, a pseudo double functor is part of an equivalence in `DblCat` iff its tight
functor and every induced functor on globular hom-categories are equivalences. Neither implication
holds for arbitrary pseudo double categories, even when one side is an equipment:

1. **Failure of the forward implication**: collapsing `NonEquipment.TwoObjects` to the terminal
   double category is an equivalence in `DblCat`, yet its hom-category functor between the two
   distinct objects maps an empty category to a nonempty one and is therefore not an equivalence.
2. **Failure of the backward implication**: `HomEquivalence.ExtraTrueLoose` is a strict pseudo
   double category on `Codiscrete Bool` with subsingleton cells that adjoins one extra idempotent
   loose endomorphism on `Codiscrete.mk true`, with a cell whenever both loose arrows agree on
   whether they are this extra arrow. The inclusion `fromTerminal` from the terminal double category
   at `Codiscrete.mk false` is an equivalence on tight categories, an equivalence on all globular
   hom-categories, and preserves cartesian morphisms, yet it cannot be part of an equivalence in
   `DblCat` because `extra` is not in the essential image of the loose-arrow functor.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §7, Theorem 7.8 and Corollary 7.9.
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Failure of the forward implication -/

namespace NonEquipment

/-- The source–target functor of `NonEquipment.TwoObjects` is not an isofibration, since the
crossing tight isomorphism has no companion. -/
theorem not_isIsofibration_srcTgt :
    ¬ (PseudoDoubleCategory.srcTgt.{0, 0, 0, 0} TwoObjects).IsIsofibration := by
  intro h
  obtain ⟨R⟩ := (isIsofibration_srcTgt_iff_nonempty_restriction_iso TwoObjects).mp h
    crossing (Iso.refl right) (looseId.{0, 0, 0, 0} right)
  exact left_ne_right R.loose.down

/-- Collapsing `TwoObjects` to the terminal double category fails to be an equivalence on the
hom-category from `left` to `right`: the domain is empty while the codomain is inhabited. -/
theorem not_isEquivalence_terminalEquivalence_mapHomFunctor :
    ¬ (terminalEquivalence.{0}.hom.toPrelaxDoubleFunctor.mapHomFunctor
        left right).IsEquivalence := by
  intro h
  obtain ⟨m, _⟩ := h.essSurj.mem_essImage (looseId.{0, 0, 0, 0} (⟨PUnit.unit⟩ : Discrete PUnit))
  exact left_ne_right m.down

end NonEquipment

/-- There is an equivalence `D ≃ E` in `DblCat` with `E` an equipment whose induced functor on
some globular hom-category is not an equivalence. -/
theorem DblCat.exists_equivalence_not_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E) (a b : D),
      IsEquipment E ∧ ¬ (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal, NonEquipment.terminalEquivalence,
    NonEquipment.left, NonEquipment.right, isEquipment_discretePUnit,
    NonEquipment.not_isEquivalence_terminalEquivalence_mapHomFunctor⟩

/-! ### Failure of the backward implication -/

namespace HomEquivalence

/-- The codiscrete category on `Bool`, equipped with one extra loose endomorphism on `true`. -/
-- Exposed so the underlying codiscrete category and object constructors are transparent.
@[expose]
def ExtraTrueLoose : Type := Codiscrete Bool

instance : Category.{0} ExtraTrueLoose := Codiscrete.instCategory Bool

instance (a b : ExtraTrueLoose) : Unique (a ⟶ b) := Codiscrete.uniqueHom a b

/-- The object `false` of `ExtraTrueLoose`. -/
def falseObj : ExtraTrueLoose := Codiscrete.mk false

/-- The object `true` of `ExtraTrueLoose`. -/
def trueObj : ExtraTrueLoose := Codiscrete.mk true

theorem falseObj_ne_trueObj : falseObj ≠ trueObj := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

namespace ExtraTrueLoose

/-- Loose arrows of `ExtraTrueLoose`: one identity arrow on each object, plus one extra
endomorphism on `trueObj`. -/
inductive Arrow : ExtraTrueLoose → ExtraTrueLoose → Type
  | id (a : ExtraTrueLoose) : Arrow a a
  | extra : Arrow trueObj trueObj

/-- Distinguishes the extra loose endomorphism from identity loose arrows. -/
def Arrow.isExtra : ∀ {a b : ExtraTrueLoose}, Arrow a b → Bool
  | _, _, .id _ => false
  | _, _, .extra => true

/-- Loose composition of arrows: identities are strict units and `extra` is idempotent. -/
def Arrow.comp : ∀ {a b c : ExtraTrueLoose}, Arrow a b → Arrow b c → Arrow a c
  | _, _, _, .id _, n => n
  | _, _, _, .extra, .id _ => .extra
  | _, _, _, .extra, .extra => .extra

@[simp]
theorem Arrow.isExtra_id (a : ExtraTrueLoose) : (Arrow.id a).isExtra = false := (rfl)

@[simp]
theorem Arrow.isExtra_extra : Arrow.extra.isExtra = true := (rfl)

@[simp]
theorem Arrow.id_comp {a b : ExtraTrueLoose} (m : Arrow a b) :
    Arrow.comp (.id a) m = m := (rfl)

@[simp]
theorem Arrow.comp_id {a b : ExtraTrueLoose} (m : Arrow a b) :
    Arrow.comp m (.id b) = m := by
  cases m <;> rfl

theorem Arrow.comp_assoc {a b c d : ExtraTrueLoose}
    (m : Arrow a b) (n : Arrow b c) (p : Arrow c d) :
    Arrow.comp (Arrow.comp m n) p = Arrow.comp m (Arrow.comp n p) := by
  cases m <;> cases n <;> cases p <;> rfl

@[simp]
theorem Arrow.isExtra_comp {a b c : ExtraTrueLoose} (m : Arrow a b) (n : Arrow b c) :
    (Arrow.comp m n).isExtra = (m.isExtra || n.isExtra) := by
  cases m <;> cases n <;> rfl

/-- The pseudo double category structure on `ExtraTrueLoose`. A cell exists precisely when its
top and bottom loose arrows have the same `isExtra` value. -/
instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{0, 0, 0, 0} ExtraTrueLoose where
  Loose := Arrow
  Cell m n _ _ := PLift (m.isExtra = n.isExtra)
  looseId a := .id a
  looseComp m n := Arrow.comp m n
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨by simp⟩
  hcomp α β := ⟨by simp [α.down, β.down]⟩
  leftUnitor m := ⟨by simp⟩
  leftUnitorInv m := ⟨by simp⟩
  rightUnitor m := ⟨by simp⟩
  rightUnitorInv m := ⟨by simp⟩
  associator m n p := ⟨by simp [Arrow.comp_assoc]⟩
  associatorInv m n p := ⟨by simp [Arrow.comp_assoc]⟩

instance {a b c d : ExtraTrueLoose} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (m.isExtra = n.isExtra)))

/-- `ExtraTrueLoose` is a pseudo double category. -/
instance instPseudoDoubleCategory :
    PseudoDoubleCategory.{0, 0, 0, 0} ExtraTrueLoose where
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
  triangle _ _ := Subsingleton.elim _ _

/-- `ExtraTrueLoose` is a strict pseudo double category. -/
instance : PseudoDoubleCategory.Strict ExtraTrueLoose where
  looseId_looseComp m := Arrow.id_comp m
  looseComp_looseId m := Arrow.comp_id m
  looseComp_assoc m n p := Arrow.comp_assoc m n p
  leftUnitor_eqToHom _ := Subsingleton.elim _ _
  rightUnitor_eqToHom _ := Subsingleton.elim _ _
  associator_eqToHom _ _ _ := Subsingleton.elim _ _

/-- The inclusion of the terminal double category into `ExtraTrueLoose` at `falseObj`. -/
-- Exposed so `fromTerminal.obj` and `fromTerminal.mapLoose` compute in the counterexample proofs.
@[expose]
def fromTerminal :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraTrueLoose where
  toFunctor := Functor.fromPUnit falseObj
  mapLoose _ := Arrow.id falseObj
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := GlobularIso.eqToIso (Arrow.id_comp (Arrow.id falseObj))
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem fromTerminal_obj (a : Discrete PUnit.{1}) : fromTerminal.obj a = falseObj := (rfl)

@[simp]
theorem fromTerminal_mapLoose {a b : Discrete PUnit.{1}} (m : Loose a b) :
    fromTerminal.mapLoose m = Arrow.id falseObj := (rfl)

/-- The tight functor underlying `fromTerminal` is an equivalence of categories. -/
instance isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence :=
  ({ functor := fromTerminal.toFunctor
     inverse := (Functor.const ExtraTrueLoose).obj ⟨PUnit.unit⟩
     unitIso := NatIso.ofComponents (fun _ => Discrete.eqToIso rfl)
     counitIso := NatIso.ofComponents (fun a => Codiscrete.iso _ a)
       (fun _ => Subsingleton.elim _ _) } :
    Discrete PUnit.{1} ≌ ExtraTrueLoose).isEquivalence_functor

private theorem eq_id_falseObj (m : Arrow falseObj falseObj) : m = Arrow.id falseObj := by
  cases m with
  | id _ => rfl

/-- Every induced functor on globular hom-categories of `fromTerminal` is an equivalence. -/
theorem isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let F := fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b
  let inv : LooseHom (fromTerminal.obj a) (fromTerminal.obj b) ⥤ LooseHom a b :=
    { obj _ := looseId.{0, 0, 0, 0} a
      map _ := cellId.{0, 0, 0, 0} (looseId.{0, 0, 0, 0} a) }
  exact ({ functor := F
           inverse := inv
           unitIso := NatIso.ofComponents
             (fun m => (GlobularIso.eqToIso (Subsingleton.elim _ _)).toIso)
             (fun _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
           counitIso := NatIso.ofComponents
             (fun m => (GlobularIso.eqToIso (eq_id_falseObj m).symm).toIso)
             (fun _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PLift _))) _ _)
           functor_unitIso_comp := fun _ =>
             @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PLift _))) _ _ } :
    LooseHom a b ≌ LooseHom (fromTerminal.obj a) (fromTerminal.obj b)).isEquivalence_functor

/-- `fromTerminal` preserves cartesian morphisms for `srcTgt`, because every morphism in the
terminal loose-arrow category is an isomorphism. -/
theorem isCartesian_fromTerminal_mapLooseArrow
    {R S : Discrete PUnit.{1} × Discrete PUnit.{1}} {X Y : LooseArrow (Discrete PUnit.{1})}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt (Discrete PUnit.{1})).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt ExtraTrueLoose).IsCartesian
      ((fromTerminal.toFunctor.prod fromTerminal.toFunctor).map u)
      (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have : IsIso u := by
    rcases R with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩
    rcases S with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩
    have : u = 𝟙 _ := CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [this]
    infer_instance
  have : IsIsoCell φ.cell := PseudoDoubleCategory.Terminal.isIsoCell φ.cell
  have : IsIso φ := LooseArrow.isIso_of_isIsoCell φ
  have : (PseudoDoubleCategory.srcTgt ExtraTrueLoose).IsHomLift
      ((fromTerminal.toFunctor.prod fromTerminal.toFunctor).map u)
      (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    IsHomLift.map_of_comp_eq fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      u φ
  have : (PseudoDoubleCategory.srcTgt ExtraTrueLoose).IsStronglyCartesian
      ((fromTerminal.toFunctor.prod fromTerminal.toFunctor).map u)
      (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    Functor.IsStronglyCartesian.of_isIso _ _ _
  exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _

/-- `srcTgt ExtraTrueLoose` is not an isofibration: `Arrow.extra` has no restriction along the
crossing tight isomorphism from `falseObj` to `trueObj`. -/
theorem not_isIsofibration_srcTgt :
    ¬ (PseudoDoubleCategory.srcTgt.{0, 0, 0, 0} ExtraTrueLoose).IsIsofibration := by
  intro h
  let e : falseObj ≅ trueObj := Codiscrete.iso falseObj trueObj
  obtain ⟨R⟩ := (isIsofibration_srcTgt_iff_nonempty_restriction_iso ExtraTrueLoose).mp h
    e e Arrow.extra
  have hcell : R.loose.isExtra = true := R.cell.down
  rw [eq_id_falseObj R.loose] at hcell
  cases hcell

/-- `ExtraTrueLoose` is not an equipment. -/
theorem not_isEquipment : ¬ IsEquipment.{0, 0, 0, 0} ExtraTrueLoose := fun _ =>
  not_isIsofibration_srcTgt inferInstance

/-- `fromTerminal` cannot be the forward functor of an equivalence in `DblCat`, since `extra` is
not isomorphic to any loose arrow in its image. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal.{0, 0, 0} (DblCat.of ExtraTrueLoose),
        e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  have hle := e.toLooseArrow.isEquivalence_functor
  rw [Bicategory.Equivalence.toLooseArrow_functor, he] at hle
  obtain ⟨X, ⟨iso⟩⟩ := hle.essSurj.mem_essImage (⟨trueObj, trueObj, Arrow.extra⟩ : LooseArrow _)
  have hcell : (fromTerminal.mapLoose X.loose).isExtra = Arrow.extra.isExtra := iso.hom.cell.down
  rw [fromTerminal_mapLoose] at hcell
  cases hcell

end ExtraTrueLoose

end HomEquivalence

/-- There is a pseudo double functor `F : D ⟶ E` with `D` an equipment whose tight functor and
globular hom-category functors are equivalences and which preserves cartesian morphisms for
`srcTgt`, yet is not part of an equivalence in `DblCat`. -/
theorem DblCat.exists_isEquivalence_tight_and_mapHomFunctor_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧ F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        (∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of HomEquivalence.ExtraTrueLoose,
    HomEquivalence.ExtraTrueLoose.fromTerminal,
    isEquipment_discretePUnit,
    HomEquivalence.ExtraTrueLoose.isEquivalence_fromTerminal_toFunctor,
    HomEquivalence.ExtraTrueLoose.isEquivalence_fromTerminal_mapHomFunctor,
    HomEquivalence.ExtraTrueLoose.isCartesian_fromTerminal_mapLooseArrow,
    HomEquivalence.ExtraTrueLoose.not_exists_equivalence_fromTerminal⟩

end TauCeti
