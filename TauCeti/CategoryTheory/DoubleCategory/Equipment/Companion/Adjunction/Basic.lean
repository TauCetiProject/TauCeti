/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions between companions and conjoints

In a pseudo double category `D`, a companion `F : Companion f` and a conjoint `G : Conjoint f` of
the same tight arrow `f : a ⟶ b` form an adjunction `F.loose ⊣ G.loose` in `LooseBicat D`, with
unit pasted from `F.unit` and `G.unit` and counit pasted from `G.counit` and `F.counit`.

Conversely, any right adjoint of a companion in `LooseBicat D` carries a canonical conjoint
structure, and any left adjoint of a conjoint carries a canonical companion structure. These
constructions are mutually inverse to `Companion.adjunction`, showing that any two of the three
structures (companion, conjoint, adjunction) determine the third.

## Main declarations

* `TauCeti.Companion.adjunction`: the adjunction `F.loose ⊣ G.loose` in `LooseBicat D` from a
  companion `F` and conjoint `G` of `f`.
* `TauCeti.Companion.conjointOfRightAdj`: the conjoint of `f` induced by a companion `F` and a
  right adjoint `F.loose ⊣ r`.
* `TauCeti.Conjoint.companionOfLeftAdj`: the companion of `f` induced by a conjoint `G` and a left
  adjoint `l ⊣ G.loose`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3.
* Constructed using Mathlib's `CategoryTheory.Bicategory.Adjunction`.
-/
public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

/-! ### Bicategorical coherence helpers -/

-- File-local bicategorical coherence identities discharged by `bicategory` and instantiated at
-- `LooseBicat D` in the proofs below.
section Coherence

private theorem bicat_rightAdj_counit_hcomp_unit {B : Type*} [Bicategory B]
    {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) :
    ((ρ_ r).inv ≫
        ((r ◁ adj.unit ≫ (ρ_ r).inv ▷ (f ≫ r)) ≫
          ((α_ r (𝟙 a) (f ≫ r)).hom ≫
            r ◁ ((α_ (𝟙 a) f r).inv ≫
              ((λ_ f).hom ≫ (ρ_ f).inv) ▷ r ≫ (α_ f (𝟙 b) r).hom) ≫
            (α_ r f (𝟙 b ≫ r)).inv) ≫
          ((r ≫ f) ◁ (λ_ r).hom ≫ adj.counit ▷ r))) ≫
      (λ_ r).hom = 𝟙 r := by
  have htri : r ◁ adj.unit ≫ (α_ r f r).inv ≫ adj.counit ▷ r = (ρ_ r).hom ≫ (λ_ r).inv := by
    simpa [Bicategory.rightZigzag_eq] using adj.right_triangle
  calc
    _ = (ρ_ r).inv ≫ (r ◁ adj.unit ≫ (α_ r f r).inv ≫ adj.counit ▷ r) ≫ (λ_ r).hom := by
      bicategory
    _ = (ρ_ r).inv ≫ ((ρ_ r).hom ≫ (λ_ r).inv) ≫ (λ_ r).hom := by rw [htri]
    _ = 𝟙 r := by bicategory

private theorem bicat_leftAdj_unit_hcomp_counit {B : Type*} [Bicategory B]
    {a b : B} {l : a ⟶ b} {g : b ⟶ a} (adj : l ⊣ g) :
    ((λ_ l).inv ≫
        ((𝟙 a ◁ (λ_ l).inv ≫ adj.unit ▷ (𝟙 a ≫ l)) ≫
          ((α_ (l ≫ g) (𝟙 a) l).inv ≫
            ((α_ l g (𝟙 a)).hom ≫
              l ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫
              (α_ l (𝟙 b) g).inv) ▷ l ≫
            (α_ (l ≫ 𝟙 b) g l).hom) ≫
          ((l ≫ 𝟙 b) ◁ adj.counit ≫ (ρ_ l).hom ▷ 𝟙 b))) ≫
      (ρ_ l).hom = 𝟙 l := by
  have htri : adj.unit ▷ l ≫ (α_ l g l).hom ≫ l ◁ adj.counit = (λ_ l).hom ≫ (ρ_ l).inv := by
    simpa [Bicategory.leftZigzag_eq] using adj.left_triangle
  calc
    _ = (λ_ l).inv ≫ (adj.unit ▷ l ≫ (α_ l g l).hom ≫ l ◁ adj.counit) ≫ (ρ_ l).hom := by
      bicategory
    _ = (λ_ l).inv ≫ ((λ_ l).hom ≫ (ρ_ l).inv) ≫ (ρ_ l).hom := by rw [htri]
    _ = 𝟙 l := by bicategory

private theorem bicat_adj_unit_roundtrip_right {B : Type*} [Bicategory B]
    {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) :
    (ρ_ (𝟙 a)).inv ≫
        (𝟙 a ◁ adj.unit ≫
          ((α_ (𝟙 a) f r).inv ≫
            ((λ_ f).hom ≫ (ρ_ f).inv) ▷ r ≫ (α_ f (𝟙 b) r).hom) ≫
          f ◁ (λ_ r).hom) = adj.unit := by
  bicategory

private theorem bicat_adj_counit_roundtrip_right {B : Type*} [Bicategory B]
    {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) :
    ((ρ_ r).inv ▷ f ≫
        ((α_ r (𝟙 a) f).hom ≫
          r ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ r f (𝟙 b)).inv) ≫
        adj.counit ▷ 𝟙 b) ≫
      (ρ_ (𝟙 b)).hom = adj.counit := by
  bicategory

private theorem bicat_adj_unit_roundtrip_left {B : Type*} [Bicategory B]
    {a b : B} {l : a ⟶ b} {g : b ⟶ a} (adj : l ⊣ g) :
    (ρ_ (𝟙 a)).inv ≫
        (adj.unit ▷ 𝟙 a ≫
          ((α_ l g (𝟙 a)).hom ≫
            l ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ l (𝟙 b) g).inv) ≫
          (ρ_ l).hom ▷ g) = adj.unit := by
  bicategory

private theorem bicat_adj_counit_roundtrip_left {B : Type*} [Bicategory B]
    {a b : B} {l : a ⟶ b} {g : b ⟶ a} (adj : l ⊣ g) :
    (g ◁ (λ_ l).inv ≫
        ((α_ g (𝟙 a) l).inv ≫
          ((ρ_ g).hom ≫ (λ_ g).inv) ▷ l ≫ (α_ (𝟙 b) g l).hom) ≫
        𝟙 b ◁ adj.counit) ≫
      (ρ_ (𝟙 b)).hom = adj.counit := by
  bicategory

private theorem bicat_adj_left_triangle {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    ((ρ_ (𝟙 a)).inv ▷ f ≫ (α_ (𝟙 a) (𝟙 a) f).hom) ≫
      (𝟙 a ◁ (λ_ f).hom ≫ ((λ_ f).hom ≫ (ρ_ f).inv)) = (λ_ f).hom ≫ (ρ_ f).inv := by
  bicategory

private theorem bicat_adj_right_triangle {B : Type*} [Bicategory B] {a b : B} (g : b ⟶ a) :
    (g ◁ (ρ_ (𝟙 a)).inv ≫ (α_ g (𝟙 a) (𝟙 a)).inv) ≫
      ((ρ_ g).hom ▷ 𝟙 a ≫ ((ρ_ g).hom ≫ (λ_ g).inv)) = (ρ_ g).hom ≫ (λ_ g).inv := by
  bicategory

end Coherence

namespace Companion

/-! ### Forward adjunction `f_! ⊣ f^*` -/

private theorem adjunction_left_triangle_mid_bot {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
        (vcomp (hcomp (cellId F.loose) (hcomp G.counit F.counit))
          (hcomp (cellId F.loose) (rightUnitor (looseId b)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
        (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hmid :
      vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
        (hcomp (cellId F.loose) (hcomp G.counit F.counit))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp F.unit (hcomp (unitCell f) F.counit) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _
        (Category.comp_id _) (Category.comp_id f) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.interchange _ _ _ _
        (Category.comp_id f) (Category.id_comp _) (Category.id_comp _),
      G.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit (hcomp G.unit (cellId F.loose)))
      (hcomp (cellId F.loose) (hcomp G.counit F.counit))
      (hcomp (cellId F.loose) (rightUnitor (looseId b)))
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 b),
    hmid]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit, ← leftUnitor_looseId_eq_rightUnitor_looseId b]
  rw [← PseudoDoubleCategory.interchange (vcomp F.unit (cellId F.loose)) (cellId F.loose)
      (hcomp (unitCell f) F.counit) (leftUnitor (looseId b))
      (Category.id_comp _) (Category.comp_id f) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.leftUnitor_naturality F.counit, ← PseudoDoubleCategory.id_vcomp F.unit,
    PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit (leftUnitor F.loose) F.counit
      (Category.id_comp _) (Category.id_comp f) (Category.id_comp _),
    F.hcomp_unit_counit]

private theorem adjunction_left_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.leftZigzag
        (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := F.loose) (g := G.loose)
        (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _)) =
      (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose).hom ≫
        (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose).inv := by
  rw [Bicategory.leftZigzag_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
    LooseBicat.associator_hom, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    Globular.whiskerRight_def, Globular.whiskerLeft_def]
  rw [← PseudoDoubleCategory.vcomp_id (cellId F.loose),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc _ (associator F.loose G.loose F.loose) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
      (hcomp (hcomp F.unit G.unit) (cellId F.loose)) (associator F.loose G.loose F.loose)
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.associator_naturality F.unit G.unit (cellId F.loose),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
      (associator _ _ _) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc _ (hcomp F.unit (hcomp G.unit (cellId F.loose))) _
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := 𝟙 b),
    adjunction_left_triangle_mid_bot F G, ← vcomp_globular_vcomp]
  have hbicat := bicat_adj_left_triangle (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat
  simp only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
      (Category.id_comp _) (Category.id_comp _)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)] at hbicat
  exact hbicat

private theorem adjunction_right_triangle_mid_bot {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (vcomp (hcomp (hcomp G.counit F.counit) (cellId G.loose))
          (hcomp (rightUnitor (looseId b)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
        (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hmid :
      vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (hcomp (hcomp G.counit F.counit) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp G.counit (unitCell f)) G.unit := by
    rw [← PseudoDoubleCategory.interchange (hcomp (cellId G.loose) F.unit)
        (hcomp G.counit F.counit) G.unit (cellId G.loose)
        (Category.id_comp _) (Category.comp_id f) (Category.comp_id _),
      PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.interchange (cellId G.loose) G.counit F.unit F.counit
        (Category.id_comp _) (Category.id_comp f) (Category.comp_id _),
      F.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
      (hcomp (hcomp G.counit F.counit) (cellId G.loose))
      (hcomp (rightUnitor (looseId b)) (cellId G.loose))
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 a),
    hmid]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id G.unit]
  rw [← PseudoDoubleCategory.interchange (hcomp G.counit (unitCell f)) (rightUnitor (looseId b))
      (vcomp G.unit (cellId G.loose)) (cellId G.loose)
      (Category.id_comp _) (Category.comp_id f) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.rightUnitor_naturality G.counit, ← PseudoDoubleCategory.id_vcomp G.unit,
    PseudoDoubleCategory.interchange (rightUnitor G.loose) G.counit (cellId (looseId a)) G.unit
      (Category.id_comp _) (Category.id_comp f) (Category.id_comp _),
    G.hcomp_counit_unit]

private theorem adjunction_right_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.rightZigzag
        (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩)
        (f := F.loose) (g := G.loose)
        (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
          (Category.id_comp _) (Category.id_comp _)) =
      (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨a⟩) G.loose).hom ≫
        (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨a⟩) G.loose).inv := by
  rw [Bicategory.rightZigzag_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
    LooseBicat.associator_inv, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv,
    Globular.whiskerRight_def, Globular.whiskerLeft_def]
  rw [← PseudoDoubleCategory.vcomp_id (cellId G.loose),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc _ (associatorInv G.loose F.loose G.loose) _
      (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
      (hcomp (cellId G.loose) (hcomp F.unit G.unit)) (associatorInv G.loose F.loose G.loose)
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.associatorInv_naturality (cellId G.loose) F.unit G.unit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
      (associatorInv _ _ _) _ (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc _ (hcomp (hcomp (cellId G.loose) F.unit) G.unit) _
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := 𝟙 b) (g₁₂₃ := 𝟙 a),
    adjunction_right_triangle_mid_bot F G, ← vcomp_globular_vcomp]
  have hbicat := bicat_adj_right_triangle (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat
  simp only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
      (Category.id_comp _) (Category.id_comp _)) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a)] at hbicat
  exact hbicat

/-- A companion and a conjoint of the same tight arrow `f : a ⟶ b` form an adjunction
`F.loose ⊣ G.loose` in `LooseBicat D`. -/
def adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose G.loose where
  unit := vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
    (Category.id_comp _) (Category.id_comp _)
  left_triangle := adjunction_left_triangle F G
  right_triangle := adjunction_right_triangle F G

@[simp]
theorem adjunction_unit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).unit =
      vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp _) (Category.id_comp _) :=
  (rfl)

@[simp]
theorem adjunction_counit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).counit =
      vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.id_comp _) (Category.id_comp _) :=
  (rfl)

/-! ### Converse: right adjoint of a companion is a conjoint -/

private theorem conjointOfRightAdj_top {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (u : Globular (looseId a) (F.loose ⊙ r)) :
    vcomp u
        (vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
          (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _))
        (vcomp (hcomp u (cellId F.loose))
          (associator F.loose r F.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  rw [← vcomp_globular_vcomp, ← rightUnitorInv_vcomp_associator,
    ← PseudoDoubleCategory.vcomp_assoc u (rightUnitorInv (F.loose ⊙ r))
      (associator F.loose r (looseId a)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitorInv_naturality u, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv (looseId a))
        (hcomp u (cellId (looseId a))) (Category.id_comp _) (Category.id_comp _))
      (associator F.loose r (looseId a))
      (hcomp (cellId F.loose) (hcomp (cellId r) F.unit)) (f₂₃ := 𝟙 a) (g₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp u (cellId (looseId a))) _ (f₂₃ := 𝟙 a) (g₂₃ := f),
    ← PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId r) F.unit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp u (cellId (looseId a)))
      (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) (associator F.loose r F.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := f),
    PseudoDoubleCategory.hcomp_cellId,
    ← PseudoDoubleCategory.interchange u (cellId (F.loose ⊙ r))
      (cellId (looseId a)) F.unit (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp u, ← PseudoDoubleCategory.vcomp_id F.unit]
  rw [PseudoDoubleCategory.interchange (cellId (looseId a)) u F.unit (cellId F.loose)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId a, ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (vcomp (hcomp (unitCell (𝟙 a)) F.unit) (hcomp u (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _))
      (associator F.loose r F.loose) (f₁₂ := 𝟙 a) (g₁₂ := f) (f₁₂₃ := 𝟙 a) (g₁₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (hcomp (unitCell (𝟙 a)) F.unit) (hcomp u (cellId F.loose))
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₁₂₃ := 𝟙 a) (g₁₂₃ := f),
    ← PseudoDoubleCategory.leftUnitorInv_naturality F.unit,
    PseudoDoubleCategory.vcomp_assoc (vcomp F.unit (leftUnitorInv F.loose)
        (Category.comp_id _) (Category.comp_id _))
      (hcomp u (cellId F.loose)) (associator F.loose r F.loose)
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := f)]

private theorem conjointOfRightAdj_bot {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (c : Globular (r ⊙ F.loose) (looseId b)) :
    vcomp (hcomp F.counit (cellId (r ⊙ F.loose)))
        (vcomp (leftUnitor (r ⊙ F.loose)) c (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (hcomp (cellId F.loose) c) (rightUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        F.counit (Category.id_comp _) (Category.comp_id _) := by
  rw [← PseudoDoubleCategory.leftUnitor_naturality c,
    PseudoDoubleCategory.unitCell_id, ← vcomp_globular_vcomp,
    ← PseudoDoubleCategory.interchange F.counit (cellId (looseId b)) (cellId (r ⊙ F.loose)) c
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit, ← PseudoDoubleCategory.vcomp_id c]
  rw [PseudoDoubleCategory.interchange (cellId F.loose) F.counit c (cellId (looseId b))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _),
    vcomp_vcomp_globular, leftUnitor_looseId_eq_rightUnitor_looseId b]
  nth_rw 1 [← PseudoDoubleCategory.unitCell_id b]
  rw [PseudoDoubleCategory.rightUnitor_naturality F.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) c)
      (rightUnitor F.loose) F.counit (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]

private theorem conjointOfRightAdj_hsplit {a b : D} {f : a ⟶ b}
    (F : Companion f) (r : Loose b a) :
    hcomp F.counit (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp _) (Category.id_comp f)) =
    vcomp (vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
        (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp F.counit (cellId (r ⊙ F.loose))) (Category.id_comp _) (Category.comp_id _) := by
  rw [← PseudoDoubleCategory.interchange _ _ _ _
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange _ _ _ _
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem conjointOfRightAdj_unit_vcomp_counit_step1 {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (u : Globular (looseId a) (F.loose ⊙ r)) (c : Globular (r ⊙ F.loose) (looseId b)) :
    vcomp
        (vcomp (vcomp u (hcomp F.counit (cellId r)) (Category.id_comp f) (Category.id_comp _))
          (leftUnitor r) (Category.comp_id f) (Category.comp_id _))
        (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp _) (Category.id_comp f))
          c (Category.comp_id _) (Category.comp_id f))
        (Category.comp_id f) (Category.id_comp f) =
      vcomp (vcomp u (vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
            (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp F.counit (cellId (r ⊙ F.loose)))
          (vcomp (leftUnitor (r ⊙ F.loose)) c (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) := by
  have hnat := PseudoDoubleCategory.leftUnitor_naturality
    (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp f))
  rw [PseudoDoubleCategory.unitCell_id] at hnat
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ c (f₁₂ := f) (g₁₂ := f)
      (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u (hcomp F.counit (cellId r)) _ _)
      (leftUnitor r) _ (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    ← hnat,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp u (hcomp F.counit (cellId r)) _ _)
      (hcomp (cellId (looseId b)) _) (leftUnitor (r ⊙ F.loose))
      (f₁₂ := f) (g₁₂ := f) (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc u (hcomp F.counit (cellId r)) _
      (f₂₃ := f) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    ← PseudoDoubleCategory.interchange F.counit (cellId (looseId b)) (cellId r) _
      (Category.comp_id f) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    conjointOfRightAdj_hsplit F r,
    ← PseudoDoubleCategory.vcomp_assoc u
      (vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
        (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp F.counit (cellId (r ⊙ F.loose)))
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u _ _ _)
      (hcomp F.counit (cellId (r ⊙ F.loose))) (leftUnitor (r ⊙ F.loose))
      (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u _ _ _)
      (vcomp (hcomp F.counit (cellId (r ⊙ F.loose))) (leftUnitor (r ⊙ F.loose)) _ _) c
      (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId (r ⊙ F.loose)))
      (leftUnitor (r ⊙ F.loose)) c (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := 𝟙 b)]

private theorem conjointOfRightAdj_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp (vcomp adj.unit (hcomp F.counit (cellId r)) (Category.id_comp f) (Category.id_comp _))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id _))
      (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp f))
        adj.counit (Category.comp_id _) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) = unitCell f := by
  let u : Globular (looseId a) (F.loose ⊙ r) := adj.unit
  let c : Globular (r ⊙ F.loose) (looseId b) := adj.counit
  have htri :
      vcomp (vcomp (hcomp u (cellId F.loose)) (associator F.loose r F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId F.loose) c) (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
        (Category.id_comp _) (Category.id_comp _) := by
    have h := adj.left_triangle
    rw [Bicategory.leftZigzag_eq] at h
    simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
      LooseBicat.associator_hom, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
      Globular.whiskerRight_def, Globular.whiskerLeft_def] at h
    rw [← vcomp_globular_vcomp] at h
    exact h
  rw [conjointOfRightAdj_unit_vcomp_counit_step1 F u c,
    conjointOfRightAdj_top F u, conjointOfRightAdj_bot F c,
    PseudoDoubleCategory.vcomp_assoc (vcomp F.unit _ _ _) _ _ (f₂₃ := f) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) c)
      (rightUnitor F.loose) F.counit (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp u _) (associator _ _ _) _ _)
      (hcomp (cellId F.loose) c) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    htri, PseudoDoubleCategory.vcomp_assoc (leftUnitor F.loose) (rightUnitorInv F.loose) _
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv F.loose) (rightUnitor F.loose)
      F.counit (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := 𝟙 b),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp F.unit (leftUnitorInv F.loose) _ _)
      (leftUnitor F.loose) F.counit (f₁₂ := 𝟙 a) (g₁₂ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc F.unit (leftUnitorInv F.loose) (leftUnitor F.loose)
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 a) (g₁₂₃ := f),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    F.unit_vcomp_counit]

private theorem conjointOfRightAdj_counit_hcomp_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (rightUnitorInv r)
        (hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp _) (Category.id_comp f))
            adj.counit (Category.comp_id _) (Category.comp_id f))
          (vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
              (Category.id_comp f) (Category.id_comp _))
            (leftUnitor r) (Category.comp_id f) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor r) (Category.id_comp _) (Category.id_comp _) = cellId r := by
  let u : Globular (looseId a) (F.loose ⊙ r) := adj.unit
  let c : Globular (r ⊙ F.loose) (looseId b) := adj.counit
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp f)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r)),
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
    F.hcomp_unit_counit,
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := rightUnitorInv r) (β := u),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := c) (β := leftUnitor r),
    Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  have hbicat := bicat_rightAdj_counit_hcomp_unit adj
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat
  simp only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.id_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] at hbicat
  simp only [Globular.whiskerLeft_def, Globular.whiskerRight_def]
  simp only [vcomp_globular_vcomp] at hbicat ⊢
  exact hbicat

/-- Any right adjoint `r` of a companion `F` in `LooseBicat D` carries a canonical conjoint
structure for the same tight arrow `f`. -/
-- Exposed so consumers can compute `unit`/`counit` types from `(F.conjointOfRightAdj adj).loose`.
@[expose] def conjointOfRightAdj {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  counit :=
    vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
        (Category.id_comp _) (Category.id_comp f))
      adj.counit (Category.comp_id _) (Category.comp_id f)
  unit :=
    vcomp (vcomp adj.unit (hcomp F.counit (cellId r)) (Category.id_comp f) (Category.id_comp _))
      (leftUnitor r) (Category.comp_id f) (Category.comp_id _)
  unit_vcomp_counit := by exact conjointOfRightAdj_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact conjointOfRightAdj_counit_hcomp_unit F adj

@[simp]
theorem conjointOfRightAdj_loose {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.conjointOfRightAdj adj).loose = r := rfl

@[simp]
theorem conjointOfRightAdj_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.conjointOfRightAdj adj).unit =
      vcomp (vcomp adj.unit (hcomp F.counit (cellId r)) (Category.id_comp f) (Category.id_comp _))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id _) :=
  (rfl)

@[simp]
theorem conjointOfRightAdj_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.conjointOfRightAdj adj).counit =
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp f))
        adj.counit (Category.comp_id _) (Category.comp_id f) :=
  (rfl)

end Companion

namespace Conjoint

/-! ### Converse: left adjoint of a conjoint is a companion -/

private theorem companionOfLeftAdj_top {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (u : Globular (looseId a) (l ⊙ G.loose)) :
    vcomp u
        (vcomp (hcomp (leftUnitorInv l) (cellId G.loose))
          (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _))
        (vcomp (hcomp (cellId G.loose) u)
          (associatorInv G.loose l G.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  rw [← vcomp_globular_vcomp, ← leftUnitorInv_vcomp_associatorInv,
    ← PseudoDoubleCategory.vcomp_assoc u (leftUnitorInv (l ⊙ G.loose))
      (associatorInv (looseId a) l G.loose) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_naturality u, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitorInv (looseId a))
        (hcomp (cellId (looseId a)) u) (Category.id_comp _) (Category.id_comp _))
      (associatorInv (looseId a) l G.loose)
      (hcomp (hcomp G.unit (cellId l)) (cellId G.loose)) (f₂₃ := f) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (hcomp (cellId (looseId a)) u) _ (f₂₃ := f) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.associatorInv_naturality G.unit (cellId l) (cellId G.loose),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) u)
      (hcomp G.unit (hcomp (cellId l) (cellId G.loose))) (associatorInv G.loose l G.loose)
      (f₁₂ := f) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.hcomp_cellId,
    ← PseudoDoubleCategory.interchange (cellId (looseId a)) G.unit u (cellId (l ⊙ G.loose))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  nth_rw 1 [← PseudoDoubleCategory.vcomp_id G.unit, ← PseudoDoubleCategory.id_vcomp u]
  rw [PseudoDoubleCategory.interchange G.unit (cellId G.loose) (cellId (looseId a)) u
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId a, ← PseudoDoubleCategory.unitCell_id a,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (vcomp (hcomp G.unit (unitCell (𝟙 a))) (hcomp (cellId G.loose) u)
        (Category.comp_id _) (Category.id_comp _))
      (associatorInv G.loose l G.loose) (f₁₂ := f) (g₁₂ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp G.unit (unitCell (𝟙 a))) (hcomp (cellId G.loose) u)
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.rightUnitorInv_naturality G.unit,
    PseudoDoubleCategory.vcomp_assoc (vcomp G.unit (rightUnitorInv G.loose)
        (Category.comp_id _) (Category.comp_id _))
      (hcomp (cellId G.loose) u) (associatorInv G.loose l G.loose)
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a)]

private theorem companionOfLeftAdj_bot {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (c : Globular (G.loose ⊙ l) (looseId b)) :
    vcomp (hcomp (cellId (G.loose ⊙ l)) G.counit)
        (vcomp (rightUnitor (G.loose ⊙ l)) c (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (hcomp c (cellId G.loose)) (leftUnitor G.loose)
          (Category.id_comp _) (Category.id_comp _))
        G.counit (Category.comp_id _) (Category.id_comp _) := by
  rw [← PseudoDoubleCategory.rightUnitor_naturality c,
    PseudoDoubleCategory.unitCell_id, ← vcomp_globular_vcomp,
    ← PseudoDoubleCategory.interchange (cellId (G.loose ⊙ l)) c G.counit (cellId (looseId b))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp G.counit, ← PseudoDoubleCategory.vcomp_id c]
  rw [PseudoDoubleCategory.interchange c (cellId (looseId b)) (cellId G.loose) G.counit
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    vcomp_vcomp_globular, ← leftUnitor_looseId_eq_rightUnitor_looseId b]
  nth_rw 1 [← PseudoDoubleCategory.unitCell_id b]
  rw [PseudoDoubleCategory.leftUnitor_naturality G.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp c (cellId G.loose))
      (leftUnitor G.loose) G.counit (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a)]

private theorem companionOfLeftAdj_hsplit {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (l : Loose a b) :
    hcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
      (Category.id_comp f) (Category.id_comp _)) G.counit =
    vcomp (vcomp (hcomp (leftUnitorInv l) (cellId G.loose))
        (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp (cellId (G.loose ⊙ l)) G.counit) (Category.comp_id _) (Category.id_comp _) := by
  rw [← PseudoDoubleCategory.interchange _ _ _ _
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange _ _ _ _
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem companionOfLeftAdj_unit_vcomp_counit_step1 {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (u : Globular (looseId a) (l ⊙ G.loose)) (c : Globular (G.loose ⊙ l) (looseId b)) :
    vcomp
        (vcomp (vcomp u (hcomp (cellId l) G.counit) (Category.id_comp _) (Category.id_comp f))
          (rightUnitor l) (Category.comp_id _) (Category.comp_id f))
        (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
            (Category.id_comp f) (Category.id_comp _))
          c (Category.comp_id f) (Category.comp_id _))
        (Category.id_comp f) (Category.comp_id f) =
      vcomp (vcomp u (vcomp (hcomp (leftUnitorInv l) (cellId G.loose))
            (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp (cellId (G.loose ⊙ l)) G.counit)
          (vcomp (rightUnitor (G.loose ⊙ l)) c (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.comp_id _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hnat := PseudoDoubleCategory.rightUnitor_naturality
    (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp f) (Category.id_comp _))
  rw [PseudoDoubleCategory.unitCell_id] at hnat
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ c (f₁₂ := f) (g₁₂ := f)
      (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u (hcomp (cellId l) G.counit) _ _)
      (rightUnitor l) _ (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := f),
    ← hnat,
    ← PseudoDoubleCategory.vcomp_assoc (vcomp u (hcomp (cellId l) G.counit) _ _)
      (hcomp _ (cellId (looseId b))) (rightUnitor (G.loose ⊙ l))
      (f₁₂ := f) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc u (hcomp (cellId l) G.counit) _
      (f₂₃ := f) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    ← PseudoDoubleCategory.interchange (cellId l) _ G.counit (cellId (looseId b))
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id f),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    companionOfLeftAdj_hsplit G l,
    ← PseudoDoubleCategory.vcomp_assoc u
      (vcomp (hcomp (leftUnitorInv l) (cellId G.loose))
        (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp (cellId (G.loose ⊙ l)) G.counit)
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u _ _ _)
      (hcomp (cellId (G.loose ⊙ l)) G.counit) (rightUnitor (G.loose ⊙ l))
      (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp u _ _ _)
      (vcomp (hcomp (cellId (G.loose ⊙ l)) G.counit) (rightUnitor (G.loose ⊙ l)) _ _) c
      (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (G.loose ⊙ l)) G.counit)
      (rightUnitor (G.loose ⊙ l)) c (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 b) (f₁₂₃ := 𝟙 b) (g₁₂₃ := f)]

private theorem companionOfLeftAdj_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp
      (vcomp (vcomp adj.unit (hcomp (cellId l) G.counit) (Category.id_comp _) (Category.id_comp f))
        (rightUnitor l) (Category.comp_id _) (Category.comp_id f))
      (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp _))
        adj.counit (Category.comp_id f) (Category.comp_id _))
      (Category.id_comp f) (Category.comp_id f) = unitCell f := by
  let u : Globular (looseId a) (l ⊙ G.loose) := adj.unit
  let c : Globular (G.loose ⊙ l) (looseId b) := adj.counit
  have htri :
      vcomp (vcomp (hcomp (cellId G.loose) u) (associatorInv G.loose l G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp c (cellId G.loose)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
        (Category.id_comp _) (Category.id_comp _) := by
    have h := adj.right_triangle
    rw [Bicategory.rightZigzag_eq] at h
    simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
      LooseBicat.associator_inv, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv,
      Globular.whiskerRight_def, Globular.whiskerLeft_def] at h
    rw [← vcomp_globular_vcomp] at h
    exact h
  rw [companionOfLeftAdj_unit_vcomp_counit_step1 G u c,
    companionOfLeftAdj_top G u, companionOfLeftAdj_bot G c,
    PseudoDoubleCategory.vcomp_assoc (vcomp G.unit _ _ _) _ _ (f₂₃ := 𝟙 b) (g₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (hcomp c (cellId G.loose))
      (leftUnitor G.loose) G.counit (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := 𝟙 b) (g₁₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp _ u) (associatorInv _ _ _) _ _)
      (hcomp c (cellId G.loose)) _ (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a),
    htri, PseudoDoubleCategory.vcomp_assoc (rightUnitor G.loose) (leftUnitorInv G.loose) _
      (f₂₃ := 𝟙 b) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv G.loose) (leftUnitor G.loose)
      G.counit (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a) (f₁₂₃ := 𝟙 b) (g₁₂₃ := f),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _))
      (rightUnitor G.loose) G.counit
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := f) (f₁₂₃ := f) (g₁₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc G.unit (rightUnitorInv G.loose) (rightUnitor G.loose)
      (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    G.unit_vcomp_counit]

private theorem companionOfLeftAdj_unit_hcomp_counit {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (leftUnitorInv l)
        (hcomp
          (vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
              (Category.id_comp _) (Category.id_comp f))
            (rightUnitor l) (Category.comp_id _) (Category.comp_id f))
          (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
              (Category.id_comp f) (Category.id_comp _))
            adj.counit (Category.comp_id f) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor l) (Category.id_comp _) (Category.id_comp _) = cellId l := by
  let u : Globular (looseId a) (l ⊙ G.loose) := adj.unit
  let c : Globular (G.loose ⊙ l) (looseId b) := adj.counit
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associatorInv_vcomp (hcomp (cellId l) G.counit) G.unit (cellId l),
    hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit G.unit,
    G.hcomp_counit_unit,
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := u) (β := leftUnitorInv l),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := rightUnitor l) (β := c),
    Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  have hbicat := bicat_leftAdj_unit_hcomp_counit adj
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hbicat
  simp only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.id_def, Globular.comp_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def] at hbicat
  simp only [Globular.whiskerLeft_def, Globular.whiskerRight_def]
  simp only [vcomp_globular_vcomp] at hbicat ⊢
  exact hbicat

/-- Any left adjoint `l` of a conjoint `G` in `LooseBicat D` carries a canonical companion
structure for the same tight arrow `f`. -/
-- Exposed so consumers can compute `unit`/`counit` types from `(G.companionOfLeftAdj adj).loose`.
@[expose] def companionOfLeftAdj {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f where
  loose := l
  counit :=
    vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
        (Category.id_comp f) (Category.id_comp _))
      adj.counit (Category.comp_id f) (Category.comp_id _)
  unit :=
    vcomp (vcomp adj.unit (hcomp (cellId l) G.counit) (Category.id_comp _) (Category.id_comp f))
      (rightUnitor l) (Category.comp_id _) (Category.comp_id f)
  unit_vcomp_counit := by exact companionOfLeftAdj_unit_vcomp_counit G adj
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact companionOfLeftAdj_unit_hcomp_counit G adj

@[simp]
theorem companionOfLeftAdj_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.companionOfLeftAdj adj).loose = l := rfl

@[simp]
theorem companionOfLeftAdj_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.companionOfLeftAdj adj).unit =
      vcomp (vcomp adj.unit (hcomp (cellId l) G.counit) (Category.id_comp _) (Category.id_comp f))
        (rightUnitor l) (Category.comp_id _) (Category.comp_id f) :=
  (rfl)

@[simp]
theorem companionOfLeftAdj_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.companionOfLeftAdj adj).counit =
      vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp _))
        adj.counit (Category.comp_id f) (Category.comp_id _) :=
  (rfl)

end Conjoint

/-! ### Round-trips and existence characterizations -/

namespace Companion

/-- Constructing a conjoint from `F.adjunction G` recovers `G`. -/
@[simp]
theorem conjointOfRightAdj_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    F.conjointOfRightAdj (F.adjunction G) = G := by
  refine Conjoint.ext_of_unit rfl ?_
  simp only [conjointOfRightAdj_loose, conjointOfRightAdj_unit, adjunction_unit]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp f) (Category.id_comp _)
      (Category.id_comp f) (Category.id_comp _) (Category.id_comp f) (Category.id_comp _),
    ← PseudoDoubleCategory.interchange _ _ _ _
      (Category.id_comp f) (Category.comp_id f) (Category.id_comp _),
    F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId a]
  exact heq_of_eq (PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor G.unit)

/-- Constructing the adjunction from a companion and `F.conjointOfRightAdj adj` recovers `adj`. -/
@[simp]
theorem adjunction_conjointOfRightAdj {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (F.conjointOfRightAdj adj) = adj := by
  ext
  · simp only [adjunction_unit, conjointOfRightAdj_loose, conjointOfRightAdj_unit]
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.unit]
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
      F.hcomp_unit_counit]
    have hbicat := bicat_adj_unit_roundtrip_right adj
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hbicat
    simp only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
      LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    rw [← PseudoDoubleCategory.vcomp_assoc (associatorInv (looseId a) F.loose r) _
        (associator F.loose (looseId b) r) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) adj.unit) _
        (hcomp (cellId F.loose) (leftUnitor r)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a)] at hbicat
    exact hbicat
  · simp only [adjunction_counit, conjointOfRightAdj_loose, conjointOfRightAdj_counit]
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.counit]
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id f)
        (hh := Category.comp_id _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit,
      F.hcomp_unit_counit]
    have hbicat := bicat_adj_counit_roundtrip_right adj
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hbicat
    simp only [LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
      LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    rw [← PseudoDoubleCategory.vcomp_assoc (associator r (looseId a) F.loose) _
        (associatorInv r F.loose (looseId b)) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (rightUnitorInv r) (cellId F.loose)) _
        (hcomp adj.counit (cellId (looseId b))) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b)] at hbicat
    exact hbicat

/-- A companion of `f` is a left adjoint in `LooseBicat D` whenever `f` has a conjoint. -/
theorem isLeftAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  Bicategory.IsLeftAdjoint.mk (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (F.adjunction G)

/-- A companion `F` of `f` is a left adjoint in `LooseBicat D` iff `f` admits a conjoint. -/
theorem isLeftAdjoint_iff_nonempty_conjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose ↔
      Nonempty (Conjoint f) :=
  ⟨fun _ => ⟨F.conjointOfRightAdj (Bicategory.Adjunction.ofIsLeftAdjoint
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose)⟩,
   fun ⟨G⟩ => F.isLeftAdjoint G⟩

end Companion

namespace Conjoint

/-- Constructing a companion from `F.adjunction G` recovers `F`. -/
@[simp]
theorem companionOfLeftAdj_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    G.companionOfLeftAdj (F.adjunction G) = F := by
  refine Companion.ext_of_unit rfl ?_
  simp only [companionOfLeftAdj_loose, companionOfLeftAdj_unit, Companion.adjunction_unit]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp f)
      (Category.id_comp _) (Category.id_comp f) (Category.id_comp _) (Category.id_comp f),
    ← PseudoDoubleCategory.interchange _ _ _ _
      (Category.id_comp _) (Category.comp_id f) (Category.id_comp f),
    G.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
  exact heq_of_eq
    (PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor F.unit)

/-- Constructing the adjunction from `G.companionOfLeftAdj adj` and `G` recovers `adj`. -/
@[simp]
theorem adjunction_companionOfLeftAdj {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.companionOfLeftAdj adj).adjunction G = adj := by
  ext
  · simp only [Companion.adjunction_unit, companionOfLeftAdj_loose, companionOfLeftAdj_unit]
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id G.unit]
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp G.unit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id f)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit G.unit,
      G.hcomp_counit_unit]
    have hbicat := bicat_adj_unit_roundtrip_left adj
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hbicat
    simp only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
      LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    rw [← PseudoDoubleCategory.vcomp_assoc (associator l G.loose (looseId a)) _
        (associatorInv l (looseId b) G.loose) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp adj.unit (cellId (looseId a))) _
        (hcomp (rightUnitor l) (cellId G.loose)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a)] at hbicat
    exact hbicat
  · simp only [Companion.adjunction_counit, companionOfLeftAdj_loose, companionOfLeftAdj_counit]
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id G.counit]
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp G.counit]
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id f)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associatorInv_vcomp G.counit G.unit (cellId l),
      G.hcomp_counit_unit]
    have hbicat := bicat_adj_counit_roundtrip_left adj
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hbicat
    simp only [LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
      LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    rw [← PseudoDoubleCategory.vcomp_assoc (associatorInv G.loose (looseId a) l) _
        (associator (looseId b) G.loose l) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId G.loose) (leftUnitorInv l)) _
        (hcomp (cellId (looseId b)) adj.counit) (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 b)] at hbicat
    exact hbicat

/-- A conjoint of `f` is a right adjoint in `LooseBicat D` whenever `f` has a companion. -/
theorem isRightAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose :=
  Bicategory.IsRightAdjoint.mk (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (F.adjunction G)

/-- A conjoint `G` of `f` is a right adjoint in `LooseBicat D` iff `f` admits a companion. -/
theorem isRightAdjoint_iff_nonempty_companion {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose ↔
      Nonempty (Companion f) :=
  ⟨fun _ => ⟨G.companionOfLeftAdj (Bicategory.Adjunction.ofIsRightAdjoint
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose)⟩,
   fun ⟨F⟩ => G.isRightAdjoint F⟩

end Conjoint

end

end TauCeti
