/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence

/-!
# Local equivalences and equivalences of non-equipments

Between equipments, a pseudo double functor is part of an equivalence in `DblCat` iff it is an
equivalence on tight categories and on every globular hom-category. Neither implication holds for
arbitrary pseudo double categories:

1. **Failure of the forward implication.** The collapse
   `NonEquipment.terminalEquivalence : NonEquipment.TwoObjects ≃ DblCat.terminal` is an equivalence
   in `DblCat`, yet its hom-category functor on `(NonEquipment.left, NonEquipment.right)` maps the
   empty category into the terminal category and is therefore not an equivalence.
2. **Failure of the converse implication.** `ExtraLooseDouble` has tight category
   `Codiscrete Bool`, identity loose arrows on both objects, and a single non-identity idempotent
   loose endomorphism `ExtraLoose.extra` on `Codiscrete.mk true`, with unique cells between loose
   arrows of the same extra-ness. The inclusion `fromTerminal : Discrete PUnit ⥤ ExtraLooseDouble`
   at `Codiscrete.mk false` is an equivalence on tight categories and on every globular
   hom-category, yet it is not part of an equivalence in `DblCat` because `ExtraLoose.extra` lies
   outside the essential image of `mapLooseArrow`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Theorem 7.8 and Corollary 7.9.
-/

public section

namespace TauCeti.LocalEquivalenceExamples

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Failure of the forward implication -/

/-- The equivalence `NonEquipment.terminalEquivalence` fails to induce an equivalence on the
globular hom-category between the two distinct objects of `NonEquipment.TwoObjects`, since that
hom-category is empty while the target hom-category is inhabited. -/
theorem not_isEquivalence_mapHomFunctor_terminalEquivalence :
    ¬ (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
        NonEquipment.left NonEquipment.right).IsEquivalence := by
  intro h
  have : (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right).EssSurj := h.essSurj
  obtain ⟨m, _⟩ := Functor.EssSurj.mem_essImage
    (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right)
    (looseId.{0, 0, 0, 0} (D := Discrete PUnit.{1}) (Discrete.mk PUnit.unit))
  exact NonEquipment.left_ne_right ((NonEquipment.nonempty_loose_iff.{0} _ _).mp ⟨m⟩)

/-- An equivalence of pseudo double categories need not induce equivalences on all globular
hom-categories. -/
theorem exists_equivalence_not_forall_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E),
      ¬ IsEquipment D ∧ IsEquipment E ∧
        ¬ ∀ a b : D, (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal, NonEquipment.terminalEquivalence,
    NonEquipment.not_isEquipment, isEquipment_discretePUnit,
    fun h => not_isEquivalence_mapHomFunctor_terminalEquivalence (h _ _)⟩

/-! ### Failure of the converse implication -/

/-- Two objects with a unique tight arrow between every pair, carrying identity loose arrows on
both objects and one extra idempotent loose endomorphism on `Codiscrete.mk true`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def ExtraLooseDouble : Type := Codiscrete Bool

instance : Category.{0} ExtraLooseDouble := Codiscrete.instCategory Bool

instance (a b : ExtraLooseDouble) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- The object `false` of `ExtraLooseDouble`. -/
def base : ExtraLooseDouble := Codiscrete.mk false

/-- The object `true` of `ExtraLooseDouble`. -/
def top : ExtraLooseDouble := Codiscrete.mk true

/-- Loose arrows of `ExtraLooseDouble`: identity arrows at both objects, plus a single extra
endomorphism at `top`. -/
inductive ExtraLoose : ExtraLooseDouble → ExtraLooseDouble → Type
  | id (a : ExtraLooseDouble) : ExtraLoose a a
  | extra : ExtraLoose top top

namespace ExtraLoose

/-- Indicator distinguishing the extra loose arrow from loose identities. -/
-- Exposed so cell types and `rfl` lemmas compute across module boundaries.
@[expose]
def isExtra : ∀ {a b : ExtraLooseDouble}, ExtraLoose a b → Bool
  | _, _, .id _ => false
  | _, _, .extra => true

/-- Loose composition: identities act strictly, and `extra ⊙ extra = extra`. -/
-- Exposed so loose-composition equations and cell types compute across module boundaries.
@[expose]
def comp : ∀ {a b c : ExtraLooseDouble}, ExtraLoose a b → ExtraLoose b c → ExtraLoose a c
  | _, _, _, .id _, n => n
  | _, _, _, m, .id _ => m
  | _, _, _, .extra, .extra => .extra

@[simp]
theorem isExtra_id (a : ExtraLooseDouble) : (id a).isExtra = false := (rfl)

@[simp]
theorem isExtra_extra : extra.isExtra = true := (rfl)

@[simp]
theorem isExtra_comp {a b c : ExtraLooseDouble} (m : ExtraLoose a b) (n : ExtraLoose b c) :
    (m.comp n).isExtra = (m.isExtra || n.isExtra) := by
  cases m <;> cases n <;> rfl

@[simp]
theorem id_comp {a b : ExtraLooseDouble} (m : ExtraLoose a b) : (id a).comp m = m := (rfl)

@[simp]
theorem comp_id {a b : ExtraLooseDouble} (m : ExtraLoose a b) : m.comp (id b) = m := by
  cases m <;> rfl

@[simp]
theorem comp_assoc {a b c d : ExtraLooseDouble}
    (m : ExtraLoose a b) (n : ExtraLoose b c) (p : ExtraLoose c d) :
    (m.comp n).comp p = m.comp (n.comp p) := by
  cases m <;> cases n <;> cases p <;> rfl

end ExtraLoose

/-- Pseudo double category structure on `ExtraLooseDouble`, with a unique cell between any two
loose arrows having the same `isExtra` tag. -/
instance : PseudoDoubleCategoryStruct.{0, 0, 0, 0} ExtraLooseDouble where
  Loose := ExtraLoose
  Cell m n _ _ := PLift (m.isExtra = n.isExtra)
  looseId := ExtraLoose.id
  looseComp := ExtraLoose.comp
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨by simp [α.down, β.down]⟩
  leftUnitor m := ⟨by simp [ExtraLoose.id_comp]⟩
  leftUnitorInv m := ⟨by simp [ExtraLoose.id_comp]⟩
  rightUnitor m := ⟨by simp [ExtraLoose.comp_id]⟩
  rightUnitorInv m := ⟨by simp [ExtraLoose.comp_id]⟩
  associator m n p := ⟨by simp [ExtraLoose.comp_assoc]⟩
  associatorInv m n p := ⟨by simp [ExtraLoose.comp_assoc]⟩

instance {a b c d : ExtraLooseDouble} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (m.isExtra = n.isExtra)))

instance : PseudoDoubleCategory.{0, 0, 0, 0} ExtraLooseDouble where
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

/-- `ExtraLooseDouble` is not an equipment: there is no loose arrow from `base` to `top`, so the
tight isomorphism between them has no companion. -/
theorem not_isEquipment_extraLooseDouble : ¬ IsEquipment ExtraLooseDouble := by
  intro h
  obtain ⟨F⟩ := h.nonempty_companion (Codiscrete.iso base top).hom
  have hne : ∀ _ : ExtraLoose base top, False := fun m => by cases m
  exact hne F.loose

/-- Strict inclusion of the terminal double category at `base`. -/
-- Exposed so `fromTerminal.obj` and `fromTerminal.mapLoose` compute in dependent cell types.
@[expose]
def fromTerminal :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraLooseDouble where
  toFunctor := Functor.fromPUnit base
  mapLoose _ := ExtraLoose.id base
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := Subsingleton.elim _ _
  mapCell_vcomp _ _ _ _ := Subsingleton.elim _ _
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem fromTerminal_obj (x : Discrete PUnit.{1}) : fromTerminal.obj x = base := (rfl)

@[simp]
theorem fromTerminal_mapLoose {x y : Discrete PUnit.{1}} (m : Loose x y) :
    fromTerminal.mapLoose m = ExtraLoose.id base := (rfl)

/-- The tight functor of `fromTerminal` is an equivalence of categories. -/
theorem isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence :=
  ({ functor := fromTerminal.toFunctor
     inverse :=
       { obj := fun _ => Discrete.mk PUnit.unit
         map := fun _ => 𝟙 _ }
     unitIso := NatIso.ofComponents (fun _ => Discrete.eqToIso rfl)
       (fun _ => Subsingleton.elim _ _)
     counitIso := Codiscrete.natIso } :
    Discrete PUnit.{1} ≌ ExtraLooseDouble).isEquivalence_functor

private theorem extraLoose_base_unique (m : ExtraLoose base base) : m = ExtraLoose.id base := by
  cases m
  rfl

/-- Every globular hom-category functor induced by `fromTerminal` is an equivalence. -/
theorem isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hsub : ∀ {x y : Discrete PUnit.{1}} {m n : LooseHom x y}, Subsingleton (m ⟶ n) :=
    fun {_ _ _ _} => inferInstanceAs (Subsingleton PUnit)
  have hsubE : ∀ {m n : LooseHom base base}, Subsingleton (m ⟶ n) :=
    fun {_ _} => inferInstanceAs (Subsingleton (PLift _))
  refine ({ functor := fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b
            inverse :=
              { obj := fun _ => (looseId a).cast rfl (Subsingleton.elim a b)
                map := fun _ => 𝟙 _
                map_id := fun _ => hsub.elim _ _
                map_comp := fun _ _ => hsub.elim _ _ }
            unitIso := NatIso.ofComponents (fun m =>
              eqToIso (by
                cases a; cases b
                exact @Subsingleton.elim PUnit.{1} inferInstance _ _))
              (fun _ => hsub.elim _ _)
            counitIso := NatIso.ofComponents (fun m =>
              eqToIso (extraLoose_base_unique m).symm)
              (fun _ => hsubE.elim _ _)
            functor_unitIso_comp := fun _ => hsubE.elim _ _ } :
    LooseHom a b ≌ LooseHom (fromTerminal.obj a) (fromTerminal.obj b)).isEquivalence_functor

/-- `fromTerminal` is not part of an equivalence in `DblCat`: `ExtraLoose.extra` is not isomorphic
in `LooseArrow ExtraLooseDouble` to any loose identity in the image of `fromTerminal`. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal.{0, 0, 0} (DblCat.of ExtraLooseDouble),
      e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  have : fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
    rw [← he]
    exact e.toLooseArrow.isEquivalence_functor
  let X : LooseArrow ExtraLooseDouble := ⟨top, top, ExtraLoose.extra⟩
  obtain ⟨Y, ⟨φ⟩⟩ :=
    Functor.EssSurj.mem_essImage fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow X
  exact Bool.false_ne_true φ.hom.cell.down

/-- A pseudo double functor between non-equipments can be an equivalence on tight categories and
on every globular hom-category without being part of an equivalence in `DblCat`. -/
theorem exists_localEquivalence_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧ ¬ IsEquipment E ∧ F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of ExtraLooseDouble, fromTerminal,
    isEquipment_discretePUnit, not_isEquipment_extraLooseDouble,
    isEquivalence_fromTerminal_toFunctor, isEquivalence_fromTerminal_mapHomFunctor,
    not_exists_equivalence_fromTerminal⟩

end TauCeti.LocalEquivalenceExamples
