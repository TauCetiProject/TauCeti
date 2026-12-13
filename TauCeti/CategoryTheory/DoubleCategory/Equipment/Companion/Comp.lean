/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Composition and isomorphism inversion for companions and conjoints

This file supplies the composition of companions and conjoints along composable tight arrows,
together with the correspondence between companions of an isomorphism `e : a ≅ b` and conjoints of
`e.inv`. It also proves that canonical comparisons preserve composition and identifies their
unitor and associator comparisons.

## Main declarations

* `TauCeti.Companion.comp` and `TauCeti.Conjoint.comp`: composition of companions and conjoints of
  composable tight arrows `f` and `g`.
* `TauCeti.Companion.compIso` and `TauCeti.Conjoint.compIso`: canonical comparisons from a
  companion or conjoint of a composite to the composite of specified companions or conjoints.
* `TauCeti.Companion.commSqCompIso`: canonical globular isomorphism comparing composite
  companions around a commutative square.
* `TauCeti.Companion.toConjointInv` and `TauCeti.Conjoint.toCompanionInv`: mutually inverse
  conversions between companions of `e.hom` and conjoints of `e.inv` for a tight isomorphism `e`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4:
  composition of companions and companions of isomorphisms.
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

-- Normalize bicategorical expressions with the public composition and whiskering lemmas.
attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

namespace Companion

/-! ### Composition of companions -/

private theorem comp_binding_pasting {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    vcomp (vcomp
        (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
        (vcomp
          (vcomp (hcomp F.counit (cellId (looseId b)))
            (hcomp (cellId (looseId b)) G.unit) (Category.comp_id _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) rfl)
      G.counit rfl (Category.comp_id _) = vcomp (unitCell f) (unitCell g) rfl rfl := by
  -- Slide the two binding cells past the unitors, then cancel their vertical zigzags.
  conv_lhs =>
    pattern vcomp (vcomp (hcomp F.counit _) _) (leftUnitor G.loose) _ _
    rw [vcomp_vcomp_globular, ← PseudoDoubleCategory.unitCell_id b,
      PseudoDoubleCategory.leftUnitor_naturality G.unit, ← vcomp_globular_vcomp]
  conv_lhs =>
    pattern vcomp (vcomp F.unit _) _ _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (vcomp F.unit _ _ _) _ G.unit
      (Category.id_comp f) (Category.comp_id f)]
    -- Isolate the binding pasting before the unitor, then use the named slide identity.
    pattern vcomp (vcomp F.unit _) _ _ _
    rw [← vcomp_vcomp_globular, PseudoDoubleCategory.unitCell_id,
      unit_vcomp_rightUnitorInv_vcomp_hcomp_counit]
  conv_lhs =>
    pattern vcomp (vcomp (unitCell f) _) _ _ _
    rw [vcomp_vcomp_globular, ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ G.counit _ _
      (Category.id_comp g) (Category.comp_id g), G.unit_vcomp_counit]

private theorem comp_unit_vcomp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    vcomp
      (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl)
      (vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c)))
        G.counit rfl (Category.comp_id (𝟙 c)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (f ≫ g) := by
  -- Isolate middle interchange, then expose the two vertical zigzags.
  calc
    _ = vcomp (vcomp
              (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
              (vcomp
                (vcomp (hcomp F.counit (cellId (looseId b)))
                  (hcomp (cellId (looseId b)) G.unit) (Category.comp_id _) (Category.id_comp _))
                (leftUnitor G.loose) (Category.comp_id _) (Category.comp_id _))
              (Category.id_comp _) rfl)
            G.counit rfl (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ _ G.counit
          (Category.id_comp f) (Category.comp_id (f ≫ g)) rfl (Category.comp_id (𝟙 c))]
        conv_lhs =>
          -- Match the pasted units and counits by their cells, independently of argument positions.
          pattern vcomp (vcomp (vcomp F.unit _) _) _ _ _
          rw [PseudoDoubleCategory.vcomp_assoc _ _
              (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose) _ _) _ _
              (Category.id_comp f) (Category.comp_id g)]
          pattern vcomp (hcomp (cellId F.loose) G.unit) _ _ _
          rw [← PseudoDoubleCategory.vcomp_assoc _ _ (leftUnitor G.loose)
            (Category.id_comp f) (Category.comp_id g)]
          pattern vcomp (hcomp (cellId F.loose) G.unit) (hcomp F.counit _) _ _
          rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
            (Category.comp_id _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp G.unit,
            PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
              (hh := Category.id_comp _)]
    _ = vcomp (unitCell f) (unitCell g) rfl rfl := comp_binding_pasting F G
    _ = unitCell (f ≫ g) := PseudoDoubleCategory.unitCell_comp f g

private theorem comp_hcomp_aux {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    hcomp
      (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl)
      (vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c)))
        G.counit rfl (Category.comp_id (𝟙 c))) =
      vcomp
        (vcomp
          (vcomp (vcomp (associatorInv (looseId a) F.loose G.loose)
              (hcomp (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
                  (Category.id_comp _) (Category.id_comp _)) (cellId G.loose))
              (Category.id_comp _) (Category.id_comp _))
            (associator F.loose (looseId b) G.loose) (Category.id_comp _) (Category.id_comp _))
          (hcomp (rightUnitorInv F.loose) (leftUnitor G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (vcomp (associator F.loose (looseId b) G.loose)
            (hcomp (cellId F.loose) (vcomp (leftUnitor G.loose) (rightUnitorInv G.loose)
              (Category.id_comp _) (Category.id_comp _)))
            (Category.id_comp _) (Category.id_comp _))
          (associatorInv F.loose G.loose (looseId c)) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _)]
  have hleft : hcomp F.unit (hcomp F.counit (cellId G.loose)) =
      vcomp (vcomp (associatorInv (looseId a) F.loose G.loose)
          (hcomp (hcomp F.unit F.counit) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (associator F.loose (looseId b) G.loose) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associatorInv_vcomp _ _ _
  have hright : hcomp (hcomp (cellId F.loose) G.unit) G.counit =
      vcomp (vcomp (associator F.loose (looseId b) G.loose)
          (hcomp (cellId F.loose) (hcomp G.unit G.counit))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv F.loose G.loose (looseId c)) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associator_vcomp _ _ _
  rw [hleft, F.hcomp_unit_counit, hright, G.hcomp_unit_counit]

private theorem comp_unit_hcomp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    vcomp (vcomp (leftUnitorInv (F.loose ⊙ G.loose))
        (hcomp
          (vcomp (vcomp F.unit (rightUnitorInv F.loose)
              (Category.comp_id (𝟙 a)) (Category.comp_id f))
            (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl)
          (vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
              (Category.comp_id f) (Category.comp_id (𝟙 c)))
            G.counit rfl (Category.comp_id (𝟙 c))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (F.loose ⊙ G.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.loose ⊙ G.loose) := by
  rw [comp_hcomp_aux, Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := rightUnitorInv F.loose)
      (β := leftUnitor G.loose), Globular.comp_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : a' ⟶ b' := F.loose; let g' : b' ⟶ c' := G.loose
  have hbicat : ((λ_ (f' ≫ g')).inv ≫
      ((((α_ (𝟙 a') f' g').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ g') ≫
          (α_ f' (𝟙 b') g').hom) ≫
        (f' ◁ (λ_ g').hom ≫ (ρ_ f').inv ▷ g')) ≫
      (((α_ f' (𝟙 b') g').hom ≫ f' ◁ ((λ_ g').hom ≫ (ρ_ g').inv)) ≫
        (α_ f' g' (𝟙 c')).inv)) ≫
      (ρ_ (f' ≫ g')).hom = 𝟙 (f' ≫ g') := by bicategory
  simp only [a', b', c', f', g',
    LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

/-- Composite of companions of composable tight arrows `f` and `g`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.comp G).loose`.
@[expose] def comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) : Companion (f ≫ g) where
  loose := F.loose ⊙ G.loose
  counit :=
    vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
        (Category.comp_id f) (Category.comp_id (𝟙 c)))
      G.counit rfl (Category.comp_id (𝟙 c))
  unit :=
    vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f))
      (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl
  unit_vcomp_counit := by exact comp_unit_vcomp_counit F G
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by exact comp_unit_hcomp_counit F G

@[simp]
theorem comp_loose {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Companion f) (G : Companion g) :
    (F.comp G).loose = F.loose ⊙ G.loose := rfl

@[simp]
theorem comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Companion f) (G : Companion g) :
    (F.comp G).unit =
      vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl := (rfl)

@[simp]
theorem comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Companion f) (G : Companion g) :
    (F.comp G).counit =
      vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c)))
        G.counit rfl (Category.comp_id (𝟙 c)) := (rfl)

end Companion

namespace Conjoint

/-! ### Composition of conjoints -/

private theorem comp_binding_pasting {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    vcomp (vcomp
        (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
        (vcomp
          (vcomp (hcomp (cellId (looseId b)) F.counit)
            (hcomp G.unit (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
          (rightUnitor G.loose) (Category.comp_id _) (Category.comp_id _))
        rfl (Category.id_comp _))
      G.counit (Category.comp_id _) rfl = vcomp (unitCell f) (unitCell g) rfl rfl := by
  -- Slide the two binding cells past the unitors, then cancel their vertical zigzags.
  conv_lhs =>
    pattern vcomp (vcomp (hcomp _ F.counit) _) (rightUnitor G.loose) _ _
    rw [vcomp_vcomp_globular, ← PseudoDoubleCategory.unitCell_id b,
      PseudoDoubleCategory.rightUnitor_naturality G.unit, ← vcomp_globular_vcomp]
  conv_lhs =>
    pattern vcomp (vcomp F.unit _) _ _ _
    rw [← PseudoDoubleCategory.vcomp_assoc (vcomp F.unit _ _ _) _ G.unit
      (Category.comp_id f) (Category.id_comp f)]
    -- Isolate the binding pasting before the unitor, then use the named slide identity.
    pattern vcomp (vcomp F.unit _) _ _ _
    rw [← vcomp_vcomp_globular, PseudoDoubleCategory.unitCell_id,
      unit_vcomp_leftUnitorInv_vcomp_hcomp_counit]
  conv_lhs =>
    pattern vcomp (vcomp (unitCell f) _) _ _ _
    rw [vcomp_vcomp_globular, leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]
  rw [PseudoDoubleCategory.vcomp_assoc _ _ G.counit _ _
      (Category.comp_id g) (Category.id_comp g), G.unit_vcomp_counit]

private theorem comp_unit_vcomp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    vcomp
      (vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a)))
      (vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
          (Category.comp_id (𝟙 c)) (Category.comp_id f))
        G.counit (Category.comp_id (𝟙 c)) rfl)
      (Category.comp_id _) (Category.id_comp _) = unitCell (f ≫ g) := by
  -- Isolate middle interchange, then expose the two vertical zigzags.
  calc
    _ = vcomp (vcomp
              (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
              (vcomp
                (vcomp (hcomp (cellId (looseId b)) F.counit)
                  (hcomp G.unit (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _))
                (rightUnitor G.loose) (Category.comp_id _) (Category.comp_id _))
              rfl (Category.id_comp _))
            G.counit (Category.comp_id _) rfl := by
        rw [← PseudoDoubleCategory.vcomp_assoc _ _ G.counit
          (Category.comp_id (f ≫ g)) (Category.id_comp f) (Category.comp_id (𝟙 c)) rfl]
        conv_lhs =>
          -- Match the pasted units and counits by their cells, independently of argument positions.
          pattern vcomp (vcomp (vcomp F.unit _) _) _ _ _
          rw [PseudoDoubleCategory.vcomp_assoc _ _
              (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose) _ _) _ _
              (Category.comp_id g) (Category.id_comp f)]
          pattern vcomp (hcomp G.unit (cellId F.loose)) _ _ _
          rw [← PseudoDoubleCategory.vcomp_assoc _ _ (rightUnitor G.loose)
            (Category.comp_id g) (Category.id_comp f)]
          pattern vcomp (hcomp G.unit (cellId F.loose)) (hcomp _ F.counit) _ _
          rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
            (Category.id_comp _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.id_vcomp G.unit, ← PseudoDoubleCategory.vcomp_id F.counit,
            PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
              (hh := Category.comp_id _)]
    _ = vcomp (unitCell f) (unitCell g) rfl rfl := comp_binding_pasting F G
    _ = unitCell (f ≫ g) := PseudoDoubleCategory.unitCell_comp f g

private theorem comp_hcomp_aux {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    hcomp
      (vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
          (Category.comp_id (𝟙 c)) (Category.comp_id f))
        G.counit (Category.comp_id (𝟙 c)) rfl)
      (vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a))) =
      vcomp
        (vcomp
          (vcomp (vcomp (associator G.loose F.loose (looseId a))
              (hcomp (cellId G.loose) (vcomp (rightUnitor F.loose) (leftUnitorInv F.loose)
                (Category.id_comp _) (Category.id_comp _)))
              (Category.id_comp _) (Category.id_comp _))
            (associatorInv G.loose (looseId b) F.loose) (Category.id_comp _) (Category.id_comp _))
          (hcomp (rightUnitor G.loose) (leftUnitorInv F.loose))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (vcomp (associatorInv G.loose (looseId b) F.loose)
            (hcomp (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
                (Category.id_comp _) (Category.id_comp _)) (cellId F.loose))
            (Category.id_comp _) (Category.id_comp _))
          (associator (looseId c) G.loose F.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := rfl)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _)]
  have hleft : hcomp (hcomp (cellId G.loose) F.counit) F.unit =
      vcomp (vcomp (associator G.loose F.loose (looseId a))
          (hcomp (cellId G.loose) (hcomp F.counit F.unit))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv G.loose (looseId b) F.loose) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associator_vcomp _ _ _
  have hright : hcomp G.counit (hcomp G.unit (cellId F.loose)) =
      vcomp (vcomp (associatorInv G.loose (looseId b) F.loose)
          (hcomp (hcomp G.counit G.unit) (cellId F.loose))
          (Category.id_comp _) (Category.id_comp _))
        (associator (looseId c) G.loose F.loose) (Category.id_comp _) (Category.id_comp _) :=
    hcomp_hcomp_eq_associatorInv_vcomp _ _ _
  rw [hleft, F.hcomp_counit_unit, hright, G.hcomp_counit_unit]

private theorem comp_counit_hcomp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    vcomp (vcomp (rightUnitorInv (G.loose ⊙ F.loose))
        (hcomp
          (vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
              (Category.comp_id (𝟙 c)) (Category.comp_id f))
            G.counit (Category.comp_id (𝟙 c)) rfl)
          (vcomp (vcomp F.unit (leftUnitorInv F.loose)
              (Category.comp_id f) (Category.comp_id (𝟙 a)))
            (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (G.loose ⊙ F.loose)) (Category.id_comp _) (Category.id_comp _) =
      cellId (G.loose ⊙ F.loose) := by
  rw [comp_hcomp_aux, Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := rightUnitor G.loose)
      (β := leftUnitorInv F.loose), Globular.comp_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let g' : c' ⟶ b' := G.loose; let f' : b' ⟶ a' := F.loose
  have hbicat : ((ρ_ (g' ≫ f')).inv ≫
      ((((α_ g' f' (𝟙 a')).hom ≫ g' ◁ ((ρ_ f').hom ≫ (λ_ f').inv)) ≫
          (α_ g' (𝟙 b') f').inv) ≫
        ((g' ≫ 𝟙 b') ◁ (λ_ f').inv ≫ (ρ_ g').hom ▷ (𝟙 b' ≫ f'))) ≫
      (((α_ g' (𝟙 b') f').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ f') ≫
        (α_ (𝟙 c') g' f').hom)) ≫
      (λ_ (g' ≫ f')).hom = 𝟙 (g' ≫ f') := by bicategory
  simp only [a', b', c', g', f',
    LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

/-- Composite of conjoints of composable tight arrows `f` and `g`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.comp G).loose`.
@[expose] def comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) : Conjoint (f ≫ g) where
  loose := G.loose ⊙ F.loose
  counit :=
    vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
        (Category.comp_id (𝟙 c)) (Category.comp_id f))
      G.counit (Category.comp_id (𝟙 c)) rfl
  unit :=
    vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)))
      (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a))
  unit_vcomp_counit := by exact comp_unit_vcomp_counit F G
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by exact comp_counit_hcomp_unit F G

@[simp]
theorem comp_loose {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Conjoint f) (G : Conjoint g) :
    (F.comp G).loose = G.loose ⊙ F.loose := rfl

@[simp]
theorem comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Conjoint f) (G : Conjoint g) :
    (F.comp G).unit =
      vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a)) := (rfl)

@[simp]
theorem comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Conjoint f) (G : Conjoint g) :
    (F.comp G).counit =
      vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
          (Category.comp_id (𝟙 c)) (Category.comp_id f))
        G.counit (Category.comp_id (𝟙 c)) rfl := (rfl)

end Conjoint

/-! ### Companions and conjoints of tight isomorphisms -/

private theorem Companion.toConjointInv_unit_vcomp_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) :
    vcomp (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id)
      (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv))
      (Category.comp_id _) (Category.id_comp _) = unitCell e.inv := by
  rw [PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ (Category.id_comp _) e.hom_inv_id]
  simp

private theorem Companion.toConjointInv_counit_hcomp_unit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) :
    vcomp (vcomp (rightUnitorInv F.loose)
        (hcomp (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv))
          (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor F.loose) (Category.id_comp _) (Category.id_comp _) = cellId F.loose := by
  -- Move the inverse-frame unit cells across the unitors by naturality,
  -- then apply the companion horizontal zigzag.
  refine Companion.eq_uniqueUpToIso_hom_of_unit F F _ ?_ |>.trans
    (by simp [Companion.uniqueUpToIso_self, CellIso.refl_hom])
  calc
    vcomp F.unit
        (vcomp (vcomp (rightUnitorInv F.loose)
            (hcomp (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv))
              (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id))
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor F.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _)
      = vcomp (vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp F.unit (unitCell e.hom))
            (hcomp (vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv))
              (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
          PseudoDoubleCategory.rightUnitorInv_naturality, globular_vcomp_vcomp]
    _ = vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (unitCell (𝟙 a)) F.unit)
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) e.hom_inv_id
          (Category.comp_id _),
          Companion.unit_vcomp_counit_assoc,
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          ← PseudoDoubleCategory.vcomp_assoc (unitCell e.hom) (unitCell e.inv) F.unit
            e.hom_inv_id e.hom_inv_id (Category.comp_id _) e.inv_hom_id,
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]
    _ = F.unit := by
        rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- A companion of `e.hom` for an isomorphism `e : a ≅ b` gives a conjoint of `e.inv`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.toConjointInv e).loose`.
@[expose] def Companion.toConjointInv {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    Conjoint e.inv where
  loose := F.loose
  counit := vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv)
  unit := vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id
  unit_vcomp_counit := by exact Companion.toConjointInv_unit_vcomp_counit e F
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact Companion.toConjointInv_counit_hcomp_unit e F

@[simp]
theorem Companion.toConjointInv_loose {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).loose = F.loose := rfl

@[simp]
theorem Companion.toConjointInv_unit {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).unit =
      vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id := (rfl)

@[simp]
theorem Companion.toConjointInv_counit {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).counit =
      vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv) := (rfl)

private theorem Conjoint.toCompanionInv_unit_vcomp_counit {a b : D} (e : a ≅ b)
    (G : Conjoint e.hom) :
    vcomp (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
      (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id)
      (Category.id_comp _) (Category.comp_id _) = unitCell e.inv := by
  rw [PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ e.hom_inv_id (Category.id_comp _)]
  simp

private theorem Conjoint.toCompanionInv_unit_hcomp_counit {a b : D} (e : a ≅ b)
    (G : Conjoint e.hom) :
    vcomp (vcomp (leftUnitorInv G.loose)
        (hcomp (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
          (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor G.loose) (Category.id_comp _) (Category.id_comp _) = cellId G.loose := by
  -- Move the inverse-frame unit cells across the unitors by naturality,
  -- then apply the conjoint horizontal zigzag.
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit G G _ ?_ |>.trans
    (by simp [Conjoint.uniqueUpToIso_self, CellIso.refl_hom])
  calc
    vcomp G.unit
        (vcomp (vcomp (leftUnitorInv G.loose)
            (hcomp (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
              (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id))
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _)
      = vcomp (vcomp (leftUnitorInv (looseId a))
          (vcomp (hcomp (unitCell e.hom) G.unit)
            (hcomp (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
              (vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor G.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
          PseudoDoubleCategory.leftUnitorInv_naturality, globular_vcomp_vcomp]
    _ = vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp G.unit (unitCell (𝟙 a)))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor G.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) e.hom_inv_id
          (Category.id_comp _),
          ← PseudoDoubleCategory.vcomp_assoc (unitCell e.hom) (unitCell e.inv) G.unit
            e.hom_inv_id e.hom_inv_id,
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
          Conjoint.unit_vcomp_counit_assoc,
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          PseudoDoubleCategory.unitCell_id]
    _ = G.unit := by
        rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

/-- A conjoint of `e.hom` for an isomorphism `e : a ≅ b` gives a companion of `e.inv`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(G.toCompanionInv e).loose`.
@[expose] def Conjoint.toCompanionInv {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    Companion e.inv where
  loose := G.loose
  counit := vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id
  unit := vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv)
  unit_vcomp_counit := by exact Conjoint.toCompanionInv_unit_vcomp_counit e G
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact Conjoint.toCompanionInv_unit_hcomp_counit e G

@[simp]
theorem Conjoint.toCompanionInv_loose {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).loose = G.loose := rfl

@[simp]
theorem Conjoint.toCompanionInv_unit {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).unit =
      vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv) := (rfl)

@[simp]
theorem Conjoint.toCompanionInv_counit {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).counit =
      vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id := (rfl)

/-- Reverse conversion with `e.symm` recovers the original companion and its binding cells. -/
@[simp]
theorem Companion.toCompanionInv_toConjointInv {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).toCompanionInv e.symm = F := by
  refine Companion.ext_of_unit rfl ?_
  simp only [Conjoint.toCompanionInv_unit, Companion.toConjointInv_unit, Iso.symm_inv]
  have h : vcomp (unitCell e.hom)
      (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id)
      e.hom_inv_id (Category.comp_id e.hom) = F.unit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (unitCell e.hom) (unitCell e.inv) F.unit
        e.hom_inv_id e.hom_inv_id,
      PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
      PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ e.hom_inv_id (Category.comp_id e.hom)).trans
    (heq_of_eq h)

/-- Reverse conversion with `e.symm` recovers the original conjoint and its binding cells. -/
@[simp]
theorem Conjoint.toConjointInv_toCompanionInv {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).toConjointInv e.symm = G := by
  refine Conjoint.ext_of_unit rfl ?_
  simp only [Companion.toConjointInv_unit, Conjoint.toCompanionInv_unit, Iso.symm_inv]
  have h : vcomp (unitCell e.hom)
      (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
      (Category.comp_id e.hom) e.hom_inv_id = G.unit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (unitCell e.hom) (unitCell e.inv) G.unit
        e.hom_inv_id e.hom_inv_id,
      PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
      PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ (Category.comp_id e.hom) e.hom_inv_id).trans
    (heq_of_eq h)

namespace Companion

/-! ### Functoriality of canonical isomorphisms for companions -/

/-- Canonical isomorphism between composites of companions is the horizontal composite of
canonical isomorphisms. -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Companion f) (G₁ G₂ : Companion g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (F₁.uniqueUpToIso F₂).hcomp (G₁.uniqueUpToIso G₂) := by
  -- Use uniqueness on units; interchange combines the two canonical comparisons.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.comp G₁) (F₂.comp G₂) _ ?_).symm
  simp only [comp_loose, comp_unit, CellIso.hcomp_hom]
  rw [vcomp_vcomp_globular,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, unit_vcomp_uniqueUpToIso_hom]
  have hnat :
      vcomp (rightUnitorInv F₁.loose) (hcomp (F₁.uniqueUpToIso F₂).hom (cellId (looseId b)))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F₁.uniqueUpToIso F₂).hom (rightUnitorInv F₂.loose)
        (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id b]
    exact (PseudoDoubleCategory.rightUnitorInv_naturality
      ((F₁.uniqueUpToIso F₂).hom : Globular _ _)).symm
  calc
    vcomp (vcomp F₁.unit (rightUnitorInv F₁.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp (F₁.uniqueUpToIso F₂).hom G₂.unit) (Category.id_comp _) rfl
      = vcomp (vcomp F₁.unit (rightUnitorInv F₁.loose) (Category.comp_id _) (Category.comp_id _))
          (vcomp (hcomp (F₁.uniqueUpToIso F₂).hom (cellId (looseId b)))
            (hcomp (cellId F₂.loose) G₂.unit) (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) rfl := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
          (Category.id_comp _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
    _ = vcomp (vcomp F₁.unit
          (vcomp (rightUnitorInv F₁.loose) (hcomp (F₁.uniqueUpToIso F₂).hom (cellId (looseId b)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (hcomp (cellId F₂.loose) G₂.unit) (Category.id_comp _) rfl := by
        rw [← vcomp_globular_vcomp, vcomp_vcomp_globular]
    _ = vcomp (vcomp F₂.unit (rightUnitorInv F₂.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp (cellId F₂.loose) G₂.unit) (Category.id_comp _) rfl := by
        rw [hnat, ← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIso_hom]

/-- Right whiskering preserves canonical comparison homs. -/
@[simp]
theorem whiskerRight_uniqueUpToIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Companion f) (G : Companion g) :
    Globular.whiskerRight (F₁.uniqueUpToIso F₂).hom G.loose =
      ((F₁.comp G).uniqueUpToIso (F₂.comp G)).hom := by
  rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom,
    uniqueUpToIso_self, CellIso.refl_hom]

/-- Left whiskering preserves canonical comparison homs. -/
@[simp]
theorem whiskerLeft_uniqueUpToIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G₁ G₂ : Companion g) :
    Globular.whiskerLeft F.loose (G₁.uniqueUpToIso G₂).hom =
      ((F.comp G₁).uniqueUpToIso (F.comp G₂)).hom := by
  rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom,
    uniqueUpToIso_self, CellIso.refl_hom]

/-- Left unitor identification for composites with `Companion.id`. -/
@[simp]
theorem uniqueUpToIso_id_comp {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Companion.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm) =
      leftUnitorIso F.loose := by
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((Companion.id a).comp F)
    (F.cast (Category.id_comp f).symm) _ ?_).symm
  simp only [comp_loose, id_loose, cast_loose, comp_unit, id_unit, cast_unit, leftUnitorIso_hom,
    PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.cast_vcomp (leftUnitorInv (looseId a))
      (hcomp (unitCell (𝟙 a)) F.unit) (Category.id_comp _) (Category.id_comp _) rfl
      (Category.id_comp f).symm,
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (leftUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) rfl (Category.id_comp f).symm,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- Right unitor identification for composites with `Companion.id`. -/
@[simp]
theorem uniqueUpToIso_comp_id {a b : D} {f : a ⟶ b} (F : Companion f) :
    (F.comp (Companion.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm) =
      rightUnitorIso F.loose := by
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F.comp (Companion.id b))
    (F.cast (Category.comp_id f).symm) _ ?_).symm
  simp only [comp_loose, id_loose, cast_loose, comp_unit, id_unit, cast_unit, rightUnitorIso_hom,
    PseudoDoubleCategory.hcomp_cellId]
  rw [vcomp_vcomp_globular (γ := rightUnitor F.loose), PseudoDoubleCategory.id_vcomp]
  refine (Cell.cast_eq_iff _ _ rfl (Category.comp_id f)).mp ?_
  rw [PseudoDoubleCategory.cast_vcomp, vcomp_vcomp_globular,
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Associator identification for composites of three companions. -/
@[simp]
theorem uniqueUpToIso_comp_assoc {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F : Companion f) (G : Companion g) (H : Companion h) :
    ((F.comp G).comp H).uniqueUpToIso ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) =
      associatorIso F.loose G.loose H.loose := by
  -- Test on the binding unit, move the associator through the pasted units,
  -- and use unitor coherence before applying interchange.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  simp only [comp_loose, cast_loose, comp_unit, cast_unit, associatorIso_hom]
  rw [vcomp_vcomp_globular (γ := associator F.loose G.loose H.loose),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId G.loose) H.unit,
    ← vcomp_globular_vcomp]
  conv_lhs =>
    arg 1
    rw [vcomp_vcomp_globular (γ := associator F.loose G.loose (looseId c)),
      rightUnitorInv_vcomp_associator]
  have hG : vcomp (hcomp (cellId F.loose) G.unit)
      (vcomp (hcomp (cellId F.loose) (rightUnitorInv G.loose))
        (hcomp (cellId F.loose) (hcomp (cellId G.loose) H.unit))
        (Category.id_comp _) (Category.id_comp _)) (Category.id_comp _) rfl =
      hcomp (cellId F.loose)
        (vcomp (vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId G.loose) H.unit) (Category.id_comp _) rfl) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
        (Category.id_comp _), PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _) rfl,
      PseudoDoubleCategory.id_vcomp, ← vcomp_globular_vcomp]
  rw [vcomp_globular_vcomp (β := hcomp (cellId F.loose) (rightUnitorInv G.loose)),
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ (Category.id_comp _) rfl, hG,
    ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp (𝟙 a)) rfl rfl
      (Category.assoc f g h).symm]


/-- The canonical isomorphism from `FG.loose` to the composite of `F.loose` and `G.loose`
in forward order, induced by `uniqueUpToIso`. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    Iso (C := LooseHom a c) FG.loose (F.loose ⊙ G.loose) :=
  (FG.uniqueUpToIso (F.comp G)).toIso

@[simp]
theorem compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    (compIso FG F G).hom = (FG.uniqueUpToIso (F.comp G)).hom := by
  unfold compIso
  exact GlobularIso.toIso_hom (FG.uniqueUpToIso (F.comp G))

@[simp]
theorem compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Companion (f ≫ g)) (F : Companion f) (G : Companion g) :
    (compIso FG F G).inv = (FG.uniqueUpToIso (F.comp G)).inv := by
  unfold compIso
  exact GlobularIso.toIso_inv (FG.uniqueUpToIso (F.comp G))

/-- The canonical globular isomorphism `H.loose ⊙ P.loose ≅ F.loose ⊙ U.loose` comparing
composite companions around a commutative square `s : h ≫ p = f ≫ u`. -/
def commSqCompIso {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    GlobularIso (H.loose ⊙ P.loose) (F.loose ⊙ U.loose) :=
  ((H.comp P).cast s.w).uniqueUpToIso (F.comp U)

/-- Pasting `(H.comp P).unit` before `(commSqCompIso s H F P U).hom` yields `(F.comp U).unit`. -/
theorem unit_vcomp_commSqCompIso_hom {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x} (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    vcomp (H.comp P).unit (commSqCompIso s H F P U).hom
        (Category.comp_id (𝟙 a')) ((Category.comp_id (h ≫ p)).trans s.w) =
      (F.comp U).unit := by
  have hu := Companion.unit_vcomp_uniqueUpToIso_hom ((H.comp P).cast s.w) (F.comp U)
  rw [commSqCompIso, ← hu, Companion.cast_unit]
  -- `((H.comp P).cast s.w).loose` is definitionally `(H.comp P).loose`, matching `vcomp_cast_left`.
  erw [PseudoDoubleCategory.vcomp_cast_left]
  rfl

/-- Pasting `(commSqCompIso s H F P U).hom` before `(F.comp U).counit` yields
`(H.comp P).counit`. -/
theorem commSqCompIso_hom_vcomp_counit {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x} (s : CommSq h f p u)
    (H : Companion h) (F : Companion f) (P : Companion p) (U : Companion u) :
    vcomp (commSqCompIso s H F P U).hom (F.comp U).counit
        ((Category.id_comp (f ≫ u)).trans s.w.symm) (Category.id_comp (𝟙 x)) =
      (H.comp P).counit := by
  have hc := Companion.uniqueUpToIso_hom_vcomp_counit ((H.comp P).cast s.w) (F.comp U)
  rw [Companion.cast_counit] at hc
  apply (Cell.cast_inj s.w rfl).mp
  -- `((H.comp P).cast s.w).loose` is definitionally `(H.comp P).loose`, matching `cast_vcomp`.
  erw [PseudoDoubleCategory.cast_vcomp]
  exact hc

end Companion

namespace Conjoint

/-! ### Functoriality of canonical isomorphisms for conjoints -/

/-- Canonical isomorphism between composites of conjoints is the horizontal composite of
canonical isomorphisms (in contravariant order). -/
@[simp]
theorem uniqueUpToIso_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Conjoint f) (G₁ G₂ : Conjoint g) :
    (F₁.comp G₁).uniqueUpToIso (F₂.comp G₂) =
      (G₁.uniqueUpToIso G₂).hcomp (F₁.uniqueUpToIso F₂) := by
  -- Use uniqueness on units; interchange combines the two canonical comparisons.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.comp G₁) (F₂.comp G₂) _ ?_).symm
  simp only [comp_loose, comp_unit, CellIso.hcomp_hom]
  rw [vcomp_vcomp_globular,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, unit_vcomp_uniqueUpToIso_hom]
  have hnat :
      vcomp (leftUnitorInv F₁.loose) (hcomp (cellId (looseId b)) (F₁.uniqueUpToIso F₂).hom)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F₁.uniqueUpToIso F₂).hom (leftUnitorInv F₂.loose)
        (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id b]
    exact (PseudoDoubleCategory.leftUnitorInv_naturality
      ((F₁.uniqueUpToIso F₂).hom : Globular _ _)).symm
  calc
    vcomp (vcomp F₁.unit (leftUnitorInv F₁.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp G₂.unit (F₁.uniqueUpToIso F₂).hom) rfl (Category.id_comp _)
      = vcomp (vcomp F₁.unit (leftUnitorInv F₁.loose) (Category.comp_id _) (Category.comp_id _))
          (vcomp (hcomp (cellId (looseId b)) (F₁.uniqueUpToIso F₂).hom)
            (hcomp G₂.unit (cellId F₂.loose)) (Category.id_comp _) (Category.comp_id _))
          rfl (Category.id_comp _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
          (Category.comp_id _), PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
    _ = vcomp (vcomp F₁.unit
          (vcomp (leftUnitorInv F₁.loose) (hcomp (cellId (looseId b)) (F₁.uniqueUpToIso F₂).hom)
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (hcomp G₂.unit (cellId F₂.loose)) rfl (Category.id_comp _) := by
        rw [← vcomp_globular_vcomp, vcomp_vcomp_globular]
    _ = vcomp (vcomp F₂.unit (leftUnitorInv F₂.loose) (Category.comp_id _) (Category.comp_id _))
        (hcomp G₂.unit (cellId F₂.loose)) rfl (Category.id_comp _) := by
        rw [hnat, ← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIso_hom]

/-- Right whiskering preserves canonical comparison homs. -/
@[simp]
theorem whiskerRight_uniqueUpToIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G₁ G₂ : Conjoint g) :
    Globular.whiskerRight (G₁.uniqueUpToIso G₂).hom F.loose =
      ((F.comp G₁).uniqueUpToIso (F.comp G₂)).hom := by
  rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom,
    uniqueUpToIso_self, CellIso.refl_hom]

/-- Left whiskering preserves canonical comparison homs. -/
@[simp]
theorem whiskerLeft_uniqueUpToIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ F₂ : Conjoint f) (G : Conjoint g) :
    Globular.whiskerLeft G.loose (F₁.uniqueUpToIso F₂).hom =
      ((F₁.comp G).uniqueUpToIso (F₂.comp G)).hom := by
  rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom,
    uniqueUpToIso_self, CellIso.refl_hom]

/-- Right unitor identification for composites with `Conjoint.id` on the left. -/
@[simp]
theorem uniqueUpToIso_id_comp {a b : D} {f : a ⟶ b} (F : Conjoint f) :
    ((Conjoint.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm) =
      rightUnitorIso F.loose := by
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((Conjoint.id a).comp F)
    (F.cast (Category.id_comp f).symm) _ ?_).symm
  simp only [comp_loose, id_loose, cast_loose, comp_unit, id_unit, cast_unit, rightUnitorIso_hom,
    PseudoDoubleCategory.id_vcomp]
  rw [PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.cast_vcomp (rightUnitorInv (looseId a))
      (hcomp F.unit (unitCell (𝟙 a))) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp f).symm rfl,
    PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.cast_vcomp _ (rightUnitor F.loose) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp f).symm rfl,
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

/-- Left unitor identification for composites with `Conjoint.id` on the right. -/
@[simp]
theorem uniqueUpToIso_comp_id {a b : D} {f : a ⟶ b} (F : Conjoint f) :
    (F.comp (Conjoint.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm) =
      leftUnitorIso F.loose := by
  -- Test on the binding unit and cancel the identity composite using unitor naturality.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F.comp (Conjoint.id b))
    (F.cast (Category.comp_id f).symm) _ ?_).symm
  simp only [comp_loose, id_loose, cast_loose, comp_unit, id_unit, cast_unit, leftUnitorIso_hom,
    PseudoDoubleCategory.hcomp_cellId]
  rw [vcomp_vcomp_globular (γ := leftUnitor F.loose), PseudoDoubleCategory.id_vcomp]
  refine (Cell.cast_eq_iff _ _ (Category.comp_id f) rfl).mp ?_
  rw [PseudoDoubleCategory.cast_vcomp, vcomp_vcomp_globular,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Associator identification for composites of three conjoints. -/
@[simp]
theorem uniqueUpToIso_comp_assoc {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h) :
    ((F.comp G).comp H).uniqueUpToIso ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) =
      (associatorIso H.loose G.loose F.loose).symm := by
  -- Test on the binding unit, move the associator through the pasted units,
  -- and use unitor coherence before applying interchange.
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit ((F.comp G).comp H)
    ((F.comp (G.comp H)).cast (Category.assoc f g h).symm) _ ?_).symm
  simp only [comp_loose, cast_loose, comp_unit, cast_unit, CellIso.symm_hom, associatorIso_inv]
  rw [vcomp_vcomp_globular (γ := associatorInv H.loose G.loose F.loose),
    ← PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.associatorInv_naturality H.unit (cellId G.loose) (cellId F.loose),
    ← vcomp_globular_vcomp]
  conv_lhs =>
    arg 1
    rw [vcomp_vcomp_globular (γ := associatorInv (looseId c) G.loose F.loose),
      leftUnitorInv_vcomp_associatorInv]
  have hG :
      vcomp (hcomp G.unit (cellId F.loose))
        (vcomp (hcomp (leftUnitorInv G.loose) (cellId F.loose))
          (hcomp (hcomp H.unit (cellId G.loose)) (cellId F.loose))
          (Category.id_comp _) (Category.id_comp _))
        rfl (Category.id_comp _) =
        hcomp
          (vcomp (vcomp G.unit (leftUnitorInv G.loose)
              (Category.comp_id _) (Category.comp_id _))
            (hcomp H.unit (cellId G.loose)) rfl (Category.id_comp _))
          (cellId F.loose) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange _ _ _ _ rfl (Category.id_comp _) (Category.comp_id _),
      PseudoDoubleCategory.id_vcomp, ← vcomp_globular_vcomp]
  rw [vcomp_globular_vcomp (β := hcomp (leftUnitorInv G.loose) (cellId F.loose)),
    PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ rfl (Category.id_comp _), hG,
    ← PseudoDoubleCategory.cast_vcomp _ _ rfl (Category.id_comp (𝟙 a))
      (Category.assoc f g h).symm rfl]


/-- The canonical isomorphism from `FG.loose` to the composite of `F.loose` and `G.loose`
in contravariant order, induced by `uniqueUpToIso`. -/
def compIso {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    Iso (C := LooseHom c a) FG.loose (G.loose ⊙ F.loose) :=
  (FG.uniqueUpToIso (F.comp G)).toIso

@[simp]
theorem compIso_hom {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    (compIso FG F G).hom = (FG.uniqueUpToIso (F.comp G)).hom := by
  unfold compIso
  exact GlobularIso.toIso_hom (FG.uniqueUpToIso (F.comp G))

@[simp]
theorem compIso_inv {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (FG : Conjoint (f ≫ g)) (F : Conjoint f) (G : Conjoint g) :
    (compIso FG F G).inv = (FG.uniqueUpToIso (F.comp G)).inv := by
  unfold compIso
  exact GlobularIso.toIso_inv (FG.uniqueUpToIso (F.comp G))

end Conjoint

end

end TauCeti
