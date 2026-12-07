/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Composition and isomorphism inversion for companions and conjoints

This file supplies the composition of companions and conjoints along composable tight arrows,
together with the correspondence between companions of an isomorphism `e : a ≅ b` and conjoints of
`e.inv`.

## Main declarations

* `TauCeti.Companion.comp` and `TauCeti.Conjoint.comp`: composition of companions and conjoints of
  composable tight arrows `f` and `g`.
* `TauCeti.Companion.toConjointInv` and `TauCeti.Conjoint.toCompanionInv`: mutually inverse
  conversions between companions of `e.hom` and conjoints of `e.inv` for a tight isomorphism `e`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4:
  composition of companions and companions of isomorphisms.
* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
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
attribute [local simp] CategoryStruct.comp CategoryStruct.id
  Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

namespace Companion

/-! ### Composition of companions -/

private theorem comp_unit_vcomp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    vcomp
      (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (hcomp (cellId F.loose) G.unit) (Category.id_comp (𝟙 a)) rfl)
      (vcomp (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 c)))
        G.counit rfl (Category.comp_id (𝟙 c)))
      (Category.id_comp _) (Category.comp_id _) = unitCell (f ≫ g) := by
  -- Reassociate the pasted binding cells so interchange exposes both vertical zigzags.
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f ≫ g)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := g),
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := g)]
  conv_lhs =>
    arg 1; arg 2; arg 1
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp G.unit,
      PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
        (hh := Category.id_comp _)]
  conv_lhs =>
    arg 1; arg 2
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := g),
      ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.leftUnitor_naturality G.unit,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 b)]
  conv_lhs =>
    arg 1; rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f)]; arg 1
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f)]; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.rightUnitorInv_naturality F.counit,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f), F.unit_vcomp_counit]
  conv_lhs =>
    arg 1; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
      ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId, leftUnitorInv_vcomp,
      PseudoDoubleCategory.vcomp_id]
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g) (g₂₃ := g),
    G.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f g]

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
        (associator F.loose (looseId b) G.loose) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.vcomp_id (hcomp F.unit (hcomp F.counit (cellId G.loose))),
      ← PseudoDoubleCategory.associatorInv_vcomp F.loose (looseId b) G.loose,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c),
      PseudoDoubleCategory.associatorInv_naturality]
  have hright : hcomp (hcomp (cellId F.loose) G.unit) G.counit =
      vcomp (vcomp (associator F.loose (looseId b) G.loose)
          (hcomp (cellId F.loose) (hcomp G.unit G.counit))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv F.loose G.loose (looseId c)) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.vcomp_id (hcomp (hcomp (cellId F.loose) G.unit) G.counit),
      ← PseudoDoubleCategory.associator_vcomp_inv F.loose G.loose (looseId c),
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 c),
      PseudoDoubleCategory.associator_naturality]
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
      (β := leftUnitor G.loose)]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let f' : a' ⟶ b' := F.loose; let g' : b' ⟶ c' := G.loose
  have hbicat : ((λ_ (f' ≫ g')).inv ≫
      ((((α_ (𝟙 a') f' g').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ g') ≫
          (α_ f' (𝟙 b') g').hom) ≫
        (f' ◁ (λ_ g').hom ≫ (ρ_ f').inv ▷ g')) ≫
      (((α_ f' (𝟙 b') g').hom ≫ f' ◁ ((λ_ g').hom ≫ (ρ_ g').inv)) ≫
        (α_ f' g' (𝟙 c')).inv)) ≫
      (ρ_ (f' ≫ g')).hom = 𝟙 (f' ≫ g') := by bicategory
  simpa [a', b', c', f', g'] using hbicat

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
  unit_hcomp_counit := by exact comp_unit_hcomp_counit F G

@[simp]
theorem comp_loose {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Companion f) (G : Companion g) :
    (F.comp G).loose = F.loose ⊙ G.loose := (rfl)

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

private theorem comp_unit_vcomp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    vcomp
      (vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (hcomp G.unit (cellId F.loose)) rfl (Category.id_comp (𝟙 a)))
      (vcomp (vcomp (hcomp (cellId G.loose) F.counit) (rightUnitor G.loose)
          (Category.comp_id (𝟙 c)) (Category.comp_id f))
        G.counit (Category.comp_id (𝟙 c)) rfl)
      (Category.comp_id _) (Category.id_comp _) = unitCell (f ≫ g) := by
  -- Reassociate the pasted binding cells so interchange exposes both vertical zigzags.
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f ≫ g) (g₁₂ := f)]
  conv_lhs =>
    arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g) (g₂₃ := f),
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := g) (g₁₂ := f)]
  conv_lhs =>
    arg 1; arg 2; arg 1
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _), PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.id_vcomp G.unit, ← PseudoDoubleCategory.vcomp_id F.counit,
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _)]
  conv_lhs =>
    arg 1; arg 2
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality G.unit,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := f)]
  conv_lhs =>
    arg 1; rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f)]; arg 1
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f)]; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := f),
      ← PseudoDoubleCategory.leftUnitorInv_naturality F.counit,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := f), F.unit_vcomp_counit]
  conv_lhs =>
    arg 1; arg 1
    rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b),
      leftUnitorInv_looseId_eq_rightUnitorInv_looseId, rightUnitorInv_vcomp,
      PseudoDoubleCategory.vcomp_id]
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := g) (g₂₃ := g),
    G.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f g]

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
        (associatorInv G.loose (looseId b) F.loose) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.vcomp_id (hcomp (hcomp (cellId G.loose) F.counit) F.unit),
      ← PseudoDoubleCategory.associator_vcomp_inv G.loose (looseId b) F.loose,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.associator_naturality]
  have hright : hcomp G.counit (hcomp G.unit (cellId F.loose)) =
      vcomp (vcomp (associatorInv G.loose (looseId b) F.loose)
          (hcomp (hcomp G.counit G.unit) (cellId F.loose))
          (Category.id_comp _) (Category.id_comp _))
        (associator (looseId c) G.loose F.loose) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.vcomp_id (hcomp G.counit (hcomp G.unit (cellId F.loose))),
      ← PseudoDoubleCategory.associatorInv_vcomp (looseId c) G.loose F.loose,
      ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.associatorInv_naturality]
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
      (β := leftUnitorInv F.loose)]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
  let g' : c' ⟶ b' := G.loose; let f' : b' ⟶ a' := F.loose
  have hbicat : ((ρ_ (g' ≫ f')).inv ≫
      ((((α_ g' f' (𝟙 a')).hom ≫ g' ◁ ((ρ_ f').hom ≫ (λ_ f').inv)) ≫
          (α_ g' (𝟙 b') f').inv) ≫
        ((g' ≫ 𝟙 b') ◁ (λ_ f').inv ≫ (ρ_ g').hom ▷ (𝟙 b' ≫ f'))) ≫
      (((α_ g' (𝟙 b') f').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ f') ≫
        (α_ (𝟙 c') g' f').hom)) ≫
      (λ_ (g' ≫ f')).hom = 𝟙 (g' ≫ f') := by bicategory
  simpa [a', b', c', g', f'] using hbicat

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
  counit_hcomp_unit := by exact comp_counit_hcomp_unit F G

@[simp]
theorem comp_loose {a b c : D} {f : a ⟶ b} {g : b ⟶ c} (F : Conjoint f) (G : Conjoint g) :
    (F.comp G).loose = G.loose ⊙ F.loose := (rfl)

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
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a)]
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := e.hom) F.unit F.counit,
      F.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id]
  rw [PseudoDoubleCategory.unitCell_comp e.inv (𝟙 a) (Category.comp_id e.inv)]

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
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := e.hom),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := e.hom),
          PseudoDoubleCategory.rightUnitorInv_naturality]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := e.hom)]
    _ = vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (unitCell (𝟙 a)) F.unit)
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) e.hom_inv_id
          (Category.comp_id _),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := e.hom) F.unit F.counit,
          F.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (unitCell e.hom),
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]
    _ = F.unit := by
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := e.hom),
          PseudoDoubleCategory.leftUnitor_naturality F.unit,
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
          ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
        simp

/-- A companion of `e.hom` for an isomorphism `e : a ≅ b` gives a conjoint of `e.inv`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.toConjointInv e).loose`.
@[expose] def Companion.toConjointInv {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    Conjoint e.inv where
  loose := F.loose
  counit := vcomp F.counit (unitCell e.inv) e.hom_inv_id (Category.id_comp e.inv)
  unit := vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id
  unit_vcomp_counit := by exact Companion.toConjointInv_unit_vcomp_counit e F
  counit_hcomp_unit := by exact Companion.toConjointInv_counit_hcomp_unit e F

@[simp]
theorem Companion.toConjointInv_loose {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).loose = F.loose := (rfl)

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
  rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a)]
  conv_lhs =>
    arg 2
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := e.hom) G.unit G.counit,
      G.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id]
  rw [PseudoDoubleCategory.unitCell_comp e.inv (𝟙 a) (Category.comp_id e.inv)]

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
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := 𝟙 a),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := 𝟙 a),
          PseudoDoubleCategory.leftUnitorInv_naturality]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := e.hom) (g₂₃ := 𝟙 a)]
    _ = vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp G.unit (unitCell (𝟙 a)))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor G.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) e.hom_inv_id
          (Category.id_comp _),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (unitCell e.hom),
          PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
          PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]
        conv_lhs =>
          arg 1; arg 2; arg 2
          rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := e.hom) (g₁₂ := e.hom) G.unit G.counit,
            G.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
            PseudoDoubleCategory.unitCell_id]
    _ = G.unit := by
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := e.hom) (g₂₃ := 𝟙 a),
          PseudoDoubleCategory.rightUnitor_naturality G.unit,
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
          leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
        simp

/-- A conjoint of `e.hom` for an isomorphism `e : a ≅ b` gives a companion of `e.inv`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(G.toCompanionInv e).loose`.
@[expose] def Conjoint.toCompanionInv {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    Companion e.inv where
  loose := G.loose
  counit := vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id
  unit := vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv)
  unit_vcomp_counit := by exact Conjoint.toCompanionInv_unit_vcomp_counit e G
  unit_hcomp_counit := by exact Conjoint.toCompanionInv_unit_hcomp_counit e G

@[simp]
theorem Conjoint.toCompanionInv_loose {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).loose = G.loose := (rfl)

@[simp]
theorem Conjoint.toCompanionInv_unit {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).unit =
      vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv) := (rfl)

@[simp]
theorem Conjoint.toCompanionInv_counit {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).counit =
      vcomp G.counit (unitCell e.inv) (Category.id_comp e.inv) e.hom_inv_id := (rfl)

@[simp]
theorem Conjoint.toCompanionInv_toConjointInv {a b : D} (e : a ≅ b) (F : Companion e.hom) :
    (F.toConjointInv e).toCompanionInv e.symm = F := by
  refine Companion.ext_of_unit rfl ?_
  dsimp [Companion.toConjointInv, Conjoint.toCompanionInv]
  have h : vcomp (unitCell e.hom)
      (vcomp (unitCell e.inv) F.unit (Category.comp_id e.inv) e.inv_hom_id)
      e.hom_inv_id (Category.comp_id e.hom) = F.unit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
      PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ e.hom_inv_id (Category.comp_id e.hom)).trans
    (heq_of_eq h)

@[simp]
theorem Companion.toConjointInv_toCompanionInv {a b : D} (e : a ≅ b) (G : Conjoint e.hom) :
    (G.toCompanionInv e).toConjointInv e.symm = G := by
  refine Conjoint.ext_of_unit rfl ?_
  dsimp [Companion.toConjointInv, Conjoint.toCompanionInv]
  have h : vcomp (unitCell e.hom)
      (vcomp (unitCell e.inv) G.unit e.inv_hom_id (Category.comp_id e.inv))
      (Category.comp_id e.hom) e.hom_inv_id = G.unit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.unitCell_comp e.hom e.inv e.hom_inv_id,
      PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp]
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ (Category.comp_id e.hom) e.hom_inv_id).trans
    (heq_of_eq h)

end

end TauCeti
