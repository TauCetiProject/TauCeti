/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Companion from a conjoint and a left adjoint

Given a conjoint `G : Conjoint f` of a tight arrow `f : a ⟶ b`, any left adjoint `l` to
`G.loose` in `LooseBicat D` carries a canonical `Companion f` structure `G.toCompanion adj`.
Together with `Companion.adjunction`, this yields an equivalence
`Conjoint.companionEquivLeftAdjoint` between `Companion f` and left adjoints of `G.loose`
in `LooseBicat D`.

## Main declarations

* `TauCeti.Conjoint.toCompanion`: constructs a `Companion f` from a left adjoint to `G.loose` in
  `LooseBicat D`.
* `TauCeti.Conjoint.toCompanion_adjunction`, `TauCeti.Conjoint.adjunction_toCompanion`: the
  round-trip identities showing `toCompanion` and `adjunction` are mutually inverse.
* `TauCeti.Conjoint.companionEquivLeftAdjoint`: equivalence `Companion f ≃ LeftAdjoint G.loose`.
* `TauCeti.Conjoint.nonempty_companion_iff_isRightAdjoint`: `Nonempty (Companion f)` holds if and
  only if `G.loose` is a right adjoint in `LooseBicat D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

-- Normalize bicategorical operations in `LooseBicat D` to double-category cell operations.
attribute [local simp] Globular.comp_def Globular.id_def
  Globular.whiskerLeft_def Globular.whiskerRight_def

namespace Conjoint

private theorem toCompanion_unit_vcomp_counit_aux {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (l : Loose a b) :
    vcomp (hcomp (cellId l) G.counit)
      (vcomp (leftUnitorInv (l ⊙ looseId b))
        (vcomp (associatorInv (looseId a) l (looseId b))
          (vcomp (rightUnitor (looseId a ⊙ l)) (hcomp G.unit (cellId l))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.comp_id _) =
      vcomp (leftUnitorInv (l ⊙ G.loose))
        (vcomp (associatorInv (looseId a) l G.loose)
          (vcomp (hcomp (hcomp G.unit (cellId l)) G.counit)
            (rightUnitor (G.loose ⊙ l))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hl : vcomp (rightUnitor (looseId a ⊙ l)) (hcomp G.unit (cellId l))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b))) (rightUnitor (G.loose ⊙ l))
        (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id b,
      ← PseudoDoubleCategory.rightUnitor_naturality (hcomp G.unit (cellId l)),
      PseudoDoubleCategory.unitCell_id]
  rw [hl, ← vcomp_globular_vcomp (hcomp (cellId l) G.counit)
      (leftUnitorInv (l ⊙ looseId b)) _ (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_naturality (hcomp (cellId l) G.counit),
    PseudoDoubleCategory.unitCell_id a,
    globular_vcomp_vcomp (leftUnitorInv (l ⊙ G.loose))
      (hcomp (cellId (looseId a)) (hcomp (cellId l) G.counit)) _
      (Category.id_comp _) (Category.comp_id _),
    ← vcomp_globular_vcomp (hcomp (cellId (looseId a)) (hcomp (cellId l) G.counit))
      (associatorInv (looseId a) l (looseId b)) _ (Category.id_comp _) (Category.comp_id _),
    PseudoDoubleCategory.associatorInv_naturality (cellId (looseId a)) (cellId l) G.counit,
    globular_vcomp_vcomp (associatorInv (looseId a) l G.loose)
      (hcomp (hcomp (cellId (looseId a)) (cellId l)) G.counit) _
      (Category.id_comp _) (Category.comp_id _),
    ← vcomp_vcomp_globular (hcomp (hcomp (cellId (looseId a)) (cellId l)) G.counit)
      (hcomp (hcomp G.unit (cellId l)) (cellId (looseId b))) (rightUnitor (G.loose ⊙ l))
      (Category.id_comp _) (Category.comp_id _),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem toCompanion_pull_counit_bot {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (hcomp (cellId (G.loose ⊙ l)) G.counit)
        (vcomp (rightUnitor (G.loose ⊙ l)) adj.counit (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp adj.counit (cellId G.loose))
        (vcomp (leftUnitor G.loose) G.counit (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hn := (PseudoDoubleCategory.rightUnitor_naturality adj.counit).symm
  dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hn
  rw [hn, PseudoDoubleCategory.unitCell_id b,
    ← vcomp_vcomp_globular (hcomp (cellId (G.loose ⊙ l)) G.counit)
      (hcomp adj.counit (cellId (looseId b))) (rightUnitor (looseId b))
      (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_id adj.counit, ← PseudoDoubleCategory.id_vcomp G.counit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.id_comp _)]
  dsimp only [CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rw [vcomp_vcomp_globular (hcomp adj.counit (cellId G.loose))
      (hcomp (cellId (looseId b)) G.counit) (rightUnitor (looseId b))
      (Category.id_comp _) (Category.id_comp _),
    ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId b,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.leftUnitor_naturality G.counit,
    PseudoDoubleCategory.unitCell_id]
  dsimp only [CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  simp only [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]

private theorem toCompanion_pull_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (associatorInv (looseId a) l G.loose)
      (vcomp (vcomp (hcomp (hcomp G.unit (cellId l)) G.counit)
          (rightUnitor (G.loose ⊙ l)) (Category.comp_id _) (Category.comp_id _))
        adj.counit (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp G.unit (hcomp (cellId l) (cellId G.loose)))
        (vcomp (associatorInv G.loose l G.loose)
          (vcomp (hcomp adj.counit (cellId G.loose))
            (vcomp (leftUnitor G.loose) G.counit (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hsplit : hcomp (hcomp G.unit (cellId l)) G.counit =
      vcomp (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
        (hcomp (cellId (G.loose ⊙ l)) G.counit)
        (Category.comp_id f) (Category.id_comp f) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id f)
        (Category.id_comp _) (Category.id_comp f),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [hsplit, vcomp_vcomp_globular _ (rightUnitor (G.loose ⊙ l)) adj.counit
      (Category.comp_id _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp G.unit (cellId l)) (cellId G.loose))
      (hcomp (cellId (G.loose ⊙ l)) G.counit) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.comp_id _) (hg' := Category.id_comp _),
    toCompanion_pull_counit_bot G adj,
    ← globular_vcomp_vcomp (associatorInv (looseId a) l G.loose)
      (hcomp (hcomp G.unit (cellId l)) (cellId G.loose)) _
      (Category.comp_id _) (Category.id_comp _),
    ← PseudoDoubleCategory.associatorInv_naturality G.unit (cellId l) (cellId G.loose),
    PseudoDoubleCategory.hcomp_cellId l G.loose]
  simp only [vcomp_globular_vcomp]

private theorem toCompanion_pull_unit_swap {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (hcomp (cellId (looseId a)) adj.unit)
        (hcomp G.unit (hcomp (cellId l) (cellId G.loose)))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp G.unit (cellId (looseId a))) (hcomp (cellId G.loose) adj.unit)
        (Category.comp_id _) (Category.id_comp _) := by
  dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct]
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _), PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  symm
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _), PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem toCompanion_pull_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose)
    {γ : Globular (G.loose ⊙ (l ⊙ G.loose)) G.loose} :
    vcomp (vcomp adj.unit (leftUnitorInv (l ⊙ G.loose))
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (hcomp G.unit (hcomp (cellId l) (cellId G.loose))) γ
        (Category.comp_id _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp G.unit
        (vcomp (rightUnitorInv G.loose)
          (vcomp (hcomp (cellId G.loose) adj.unit) γ (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have htop : vcomp adj.unit (leftUnitorInv (l ⊙ G.loose))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (rightUnitorInv (looseId a)) (hcomp (cellId (looseId a)) adj.unit)
        (Category.id_comp _) (Category.id_comp _) := by
    have hn := PseudoDoubleCategory.leftUnitorInv_naturality adj.unit
    dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hn
    rw [hn, PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a]
  have hr : vcomp (rightUnitorInv (looseId a)) (hcomp G.unit (cellId (looseId a)))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp G.unit (rightUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.rightUnitorInv_naturality G.unit]
  rw [htop, globular_vcomp_vcomp (rightUnitorInv (looseId a))
      (hcomp (cellId (looseId a)) adj.unit)
      (vcomp (hcomp G.unit (hcomp (cellId l) (cellId G.loose))) γ _ _)
      (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (hcomp (cellId (looseId a)) adj.unit)
      (hcomp G.unit (hcomp (cellId l) (cellId G.loose))) γ
      (Category.comp_id _) (Category.id_comp _),
    toCompanion_pull_unit_swap G adj,
    vcomp_globular_vcomp (hcomp G.unit (cellId (looseId a)))
      (hcomp (cellId G.loose) adj.unit) γ (Category.comp_id _) (Category.id_comp _),
    ← globular_vcomp_vcomp (rightUnitorInv (looseId a)) (hcomp G.unit (cellId (looseId a))) _
      (Category.comp_id _) (Category.id_comp _),
    hr]
  simp only [vcomp_globular_vcomp]

private theorem toCompanion_right_zigzag {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (rightUnitorInv G.loose)
      (vcomp (hcomp (cellId G.loose) adj.unit)
        (vcomp (associatorInv G.loose l G.loose)
          (vcomp (hcomp adj.counit (cellId G.loose)) (leftUnitor G.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = cellId G.loose := by
  have ht := adj.right_triangle
  rw [Bicategory.rightZigzag_eq] at ht
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at ht
  rw [← globular_vcomp_vcomp (associatorInv G.loose l G.loose) (hcomp adj.counit (cellId G.loose)),
    ← globular_vcomp_vcomp (hcomp (cellId G.loose) adj.unit) _, ht, globular_vcomp_vcomp,
    ← globular_vcomp_vcomp (rightUnitorInv G.loose) (rightUnitor G.loose),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.rightUnitorInv_vcomp]

private theorem toCompanion_unitor_swap {a b : D} (l : Loose a b) :
    vcomp (rightUnitor l) (leftUnitorInv l) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (leftUnitorInv (l ⊙ looseId b))
          (associatorInv (looseId a) l (looseId b)) (Category.id_comp _) (Category.id_comp _))
        (rightUnitor (looseId a ⊙ l)) (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let l' : a' ⟶ b' := l
  have hb : (ρ_ l').hom ≫ (λ_ l').inv =
      ((λ_ (l' ≫ 𝟙 b')).inv ≫ (α_ (𝟙 a') l' (𝟙 b')).inv) ≫ (ρ_ (𝟙 a' ≫ l')).hom := by
    bicategory
  simp only [a', b', l', LooseBicat.hom_comp_def,
    LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.associator_inv] at hb
  exact hb

private theorem toCompanion_unit_vcomp_counit_reassoc {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
        (Category.comp_id _) (Category.comp_id _))
      (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b)))
      (Category.id_comp _) (Category.comp_id _) =
      vcomp (leftUnitorInv (l ⊙ G.loose))
        (vcomp (associatorInv (looseId a) l G.loose)
          (vcomp (vcomp (hcomp (hcomp G.unit (cellId l)) G.counit)
              (rightUnitor (G.loose ⊙ l)) (Category.comp_id _) (Category.comp_id _))
            adj.counit (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [globular_vcomp_vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) adj.counit
      (Category.comp_id _) (Category.id_comp _),
    vcomp_globular_vcomp (hcomp (cellId l) G.counit) (rightUnitor l) _
      (Category.id_comp _) (Category.comp_id _),
    ← globular_vcomp_vcomp (rightUnitor l) (leftUnitorInv l) _
      (Category.id_comp _) (Category.id_comp _),
    toCompanion_unitor_swap l,
    globular_vcomp_vcomp (vcomp (leftUnitorInv (l ⊙ looseId b))
        (associatorInv (looseId a) l (looseId b)) (Category.id_comp _) (Category.id_comp _))
      (rightUnitor (looseId a ⊙ l)) _ (Category.id_comp _) (Category.id_comp _),
    globular_vcomp_vcomp (leftUnitorInv (l ⊙ looseId b))
      (associatorInv (looseId a) l (looseId b)) _ (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (rightUnitor (looseId a ⊙ l)) (hcomp G.unit (cellId l)) adj.counit
      (Category.comp_id _) (Category.id_comp _),
    ← globular_vcomp_vcomp (associatorInv (looseId a) l (looseId b)) _ adj.counit
      (Category.comp_id _) (Category.id_comp _),
    ← globular_vcomp_vcomp (leftUnitorInv (l ⊙ looseId b)) _ adj.counit
      (Category.comp_id _) (Category.id_comp _),
    ← vcomp_vcomp_globular (hcomp (cellId l) G.counit) _ adj.counit
      (Category.id_comp _) (Category.comp_id _),
    toCompanion_unit_vcomp_counit_aux G l,
    globular_vcomp_vcomp (leftUnitorInv (l ⊙ G.loose)) _ adj.counit
      (Category.comp_id _) (Category.comp_id _),
    globular_vcomp_vcomp (associatorInv (looseId a) l G.loose) _ adj.counit
      (Category.comp_id _) (Category.comp_id _)]

private theorem toCompanion_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp
      (vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
          (Category.id_comp (𝟙 a)) (Category.id_comp f))
        (rightUnitor l) (Category.comp_id (𝟙 a)) (Category.comp_id f))
      (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b)))
      (Category.id_comp _) (Category.comp_id _) = unitCell f := by
  rw [vcomp_vcomp_globular adj.unit (hcomp (cellId l) G.counit) (rightUnitor l)
      (Category.id_comp (𝟙 a)) (Category.id_comp f),
    globular_vcomp_vcomp adj.unit _ _ (Category.id_comp _) (Category.comp_id _),
    toCompanion_unit_vcomp_counit_reassoc G adj,
    toCompanion_pull_counit G adj,
    ← globular_vcomp_vcomp (hcomp adj.counit (cellId G.loose)) (leftUnitor G.loose) G.counit
      (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (associatorInv G.loose l G.loose) _ G.counit
      (Category.id_comp _) (Category.id_comp _),
    ← vcomp_globular_vcomp (hcomp G.unit (hcomp (cellId l) (cellId G.loose))) _ G.counit
      (Category.comp_id f) (Category.id_comp f),
    ← globular_vcomp_vcomp (leftUnitorInv (l ⊙ G.loose)) _ G.counit
      (Category.comp_id f) (Category.id_comp f),
    ← globular_vcomp_vcomp adj.unit _ G.counit (Category.comp_id f) (Category.id_comp f),
    ← globular_vcomp_vcomp adj.unit (leftUnitorInv (l ⊙ G.loose)) _
      (Category.id_comp _) (Category.id_comp _),
    toCompanion_pull_unit G adj,
    toCompanion_right_zigzag G adj, PseudoDoubleCategory.vcomp_id, G.unit_vcomp_counit]

private theorem toCompanion_unit_hcomp_counit_bicat {a' b' : LooseBicat D}
    {l' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : Bicategory.Adjunction (B := LooseBicat D) l' g') :
    ((λ_ l').inv ≫ (adj.unit ▷ l' ≫ (l' ≫ g') ◁ (λ_ l').inv) ≫
      (α_ l' g' (𝟙 a' ≫ l')).hom ≫
      l' ◁ ((α_ g' (𝟙 a') l').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ l' ≫
        (α_ (𝟙 b') g' l').hom) ≫
      (α_ l' (𝟙 b') (g' ≫ l')).inv ≫
      ((ρ_ l').hom ▷ (g' ≫ l') ≫ l' ◁ adj.counit) ≫
      (ρ_ l').hom) = 𝟙 l' := by
  have hmid :
      (l' ≫ g') ◁ (λ_ l').inv ≫ (α_ l' g' (𝟙 a' ≫ l')).hom ≫
        l' ◁ (α_ g' (𝟙 a') l').inv ≫ l' ◁ ((ρ_ g').hom ▷ l') =
      (α_ l' g' l').hom := by bicategory
  have hbot :
      l' ◁ ((λ_ g').inv ▷ l') ≫ l' ◁ (α_ (𝟙 b') g' l').hom ≫
        (α_ l' (𝟙 b') (g' ≫ l')).inv ≫ (ρ_ l').hom ▷ (g' ≫ l') =
      𝟙 (l' ≫ (g' ≫ l')) := by bicategory
  have hcoher :
      ((λ_ l').inv ≫ (adj.unit ▷ l' ≫ (l' ≫ g') ◁ (λ_ l').inv) ≫
        (α_ l' g' (𝟙 a' ≫ l')).hom ≫
        l' ◁ ((α_ g' (𝟙 a') l').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ l' ≫
          (α_ (𝟙 b') g' l').hom) ≫
        (α_ l' (𝟙 b') (g' ≫ l')).inv ≫
        ((ρ_ l').hom ▷ (g' ≫ l') ≫ l' ◁ adj.counit) ≫
        (ρ_ l').hom) =
      (λ_ l').inv ≫ Bicategory.leftZigzag adj.unit adj.counit ≫ (ρ_ l').hom := by
    rw [Bicategory.leftZigzag_eq]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
      Category.assoc] at hmid hbot ⊢
    rw [reassoc_of% hmid, reassoc_of% hbot]
  rw [hcoher, adj.left_triangle]
  bicategory

private theorem toCompanion_unit_hcomp_counit {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    vcomp (vcomp (leftUnitorInv l)
        (hcomp
          (vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
              (Category.id_comp (𝟙 a)) (Category.id_comp f))
            (rightUnitor l) (Category.comp_id (𝟙 a)) (Category.comp_id f))
          (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
              (Category.id_comp f) (Category.id_comp (𝟙 b)))
            adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b))))
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor l) (Category.id_comp _) (Category.id_comp _) = cellId l := by
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit (hcomp G.unit (cellId l)),
    hcomp_hcomp_eq_associatorInv_vcomp G.counit G.unit (cellId l),
    G.hcomp_counit_unit,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := adj.unit) (β := leftUnitorInv l),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitor l) (β := adj.counit)]
  have hgoal := toCompanion_unit_hcomp_counit_bicat adj
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    globular_vcomp_vcomp] at hgoal ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hgoal ⊢
  convert hgoal

/-- A left adjoint `l` of a conjoint `G : Conjoint f` in `LooseBicat D` carries a canonical
companion structure for `f`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(G.toCompanion adj).loose`.
@[expose] def toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f where
  loose := l
  counit := vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
      (Category.id_comp f) (Category.id_comp (𝟙 b)))
    adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b))
  unit := vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
      (Category.id_comp (𝟙 a)) (Category.id_comp f))
    (rightUnitor l) (Category.comp_id (𝟙 a)) (Category.comp_id f)
  unit_vcomp_counit := by exact toCompanion_unit_vcomp_counit G adj
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    exact toCompanion_unit_hcomp_counit G adj

@[simp]
theorem toCompanion_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).loose = l := rfl

@[simp]
theorem toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).unit =
      vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
          (Category.id_comp (𝟙 a)) (Category.id_comp f))
        (rightUnitor l) (Category.comp_id (𝟙 a)) (Category.comp_id f) := (rfl)

@[simp]
theorem toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).counit =
      vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b)) := (rfl)

/-- Recovering a companion from `F.adjunction G` returns `F`. -/
@[simp]
theorem toCompanion_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    G.toCompanion (F.adjunction G) = F := by
  have hu : (G.toCompanion (F.adjunction G)).unit = F.unit := by
    rw [toCompanion_unit, Companion.adjunction_unit_def]
    dsimp only [toCompanion, CategoryStruct.id, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct]
    rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (hcomp (cellId F.loose) G.counit)
        (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
        (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
        (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hf' := Category.id_comp _) (hg' := Category.id_comp _),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp (𝟙 a)) (Category.comp_id f)
        (Category.id_comp f),
      G.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a,
      rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]
  exact Companion.ext_of_unit rfl (heq_of_eq hu)

private theorem adjunction_toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    ((G.toCompanion adj).adjunction G).unit = adj.unit := by
  have hmid : hcomp (vcomp (vcomp adj.unit (hcomp (cellId l) G.counit)
          (Category.id_comp (𝟙 a)) (Category.id_comp f))
        (rightUnitor l) (Category.comp_id (𝟙 a)) (Category.comp_id f)) G.unit =
      vcomp (hcomp adj.unit (cellId (looseId a)))
        (vcomp (hcomp (hcomp (cellId l) G.counit) G.unit) (hcomp (rightUnitor l) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
    symm
    rw [← PseudoDoubleCategory.interchange (hcomp (cellId l) G.counit) (rightUnitor l)
        G.unit (cellId G.loose)
        (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.interchange adj.unit
        (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
          (Category.comp_id _) (Category.comp_id _))
        (cellId (looseId a)) G.unit
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp,
      ← vcomp_vcomp_globular adj.unit (hcomp (cellId l) G.counit) (rightUnitor l)
        (Category.id_comp _) (Category.id_comp _)]
  rw [Companion.adjunction_unit_def]
  dsimp only [toCompanion, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct]
  rw [hmid,
    hcomp_hcomp_eq_associator_vcomp (cellId l) G.counit G.unit, G.hcomp_counit_unit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let l' : a' ⟶ b' := l; let g' : b' ⟶ a' := G.loose
  let u : 𝟙 a' ⟶ l' ≫ g' := adj.unit
  have hbicat : (λ_ (𝟙 a')).inv ≫ u ▷ 𝟙 a' ≫
      ((α_ l' g' (𝟙 a')).hom ≫ l' ◁ ((ρ_ g').hom ≫ (λ_ g').inv) ≫ (α_ l' (𝟙 b') g').inv) ≫
      (ρ_ l').hom ▷ g' = u := by
    have h1 : (λ_ (𝟙 a')).inv ≫ u ▷ 𝟙 a' = u ≫ (ρ_ (l' ≫ g')).inv := by
      have hunit : (λ_ (𝟙 a')).inv = (ρ_ (𝟙 a')).inv := by bicategory
      rw [hunit]
      bicategory
    have h2 : (ρ_ (l' ≫ g')).inv ≫ (α_ l' g' (𝟙 a')).hom ≫ l' ◁ ((ρ_ g').hom ≫ (λ_ g').inv) ≫
        (α_ l' (𝟙 b') g').inv ≫ (ρ_ l').hom ▷ g' = 𝟙 (l' ≫ g') := by bicategory
    simp only [Category.assoc] at h2 ⊢
    rw [reassoc_of% h1, h2, Category.comp_id]
  simp only [a', b', l', g', u, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, globular_vcomp_vcomp] at hbicat ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hbicat ⊢
  exact hbicat

private theorem adjunction_toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    ((G.toCompanion adj).adjunction G).counit = adj.counit := by
  have hmid : hcomp G.counit (vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b))) =
      vcomp (vcomp (hcomp (cellId G.loose) (leftUnitorInv l))
          (hcomp G.counit (hcomp G.unit (cellId l))) (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId (looseId b)) adj.counit) (Category.id_comp _) (Category.id_comp _) := by
    symm
    rw [← PseudoDoubleCategory.interchange (cellId G.loose) G.counit
        (leftUnitorInv l) (hcomp G.unit (cellId l))
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange G.counit (cellId (looseId b))
        (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp _) (Category.id_comp _)) adj.counit
        (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id]
  rw [Companion.adjunction_counit_def]
  dsimp only [toCompanion, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct]
  rw [hmid,
    hcomp_hcomp_eq_associatorInv_vcomp G.counit G.unit (cellId l), G.hcomp_counit_unit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let l' : a' ⟶ b' := l; let g' : b' ⟶ a' := G.loose
  let c : g' ≫ l' ⟶ 𝟙 b' := adj.counit
  have hbicat : (g' ◁ (λ_ l').inv ≫
      ((α_ g' (𝟙 a') l').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ l' ≫ (α_ (𝟙 b') g' l').hom) ≫
      𝟙 b' ◁ c) ≫ (λ_ (𝟙 b')).hom = c := by
    have h1 : g' ◁ (λ_ l').inv ≫ (α_ g' (𝟙 a') l').inv ≫ ((ρ_ g').hom ≫ (λ_ g').inv) ▷ l' ≫
        (α_ (𝟙 b') g' l').hom = (λ_ (g' ≫ l')).inv := by bicategory
    have h2 : (λ_ (g' ≫ l')).inv ≫ 𝟙 b' ◁ c ≫ (λ_ (𝟙 b')).hom = c := by
      bicategory
    simp only [Category.assoc] at h1 h2 ⊢
    rw [reassoc_of% h1, h2]
  simp only [a', b', l', g', c, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, globular_vcomp_vcomp] at hbicat ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hbicat ⊢
  exact hbicat

/-- Recovering an adjunction from `G.toCompanion adj` returns `adj`. -/
@[simp]
theorem adjunction_toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).adjunction G = adj := by
  ext
  · exact adjunction_toCompanion_unit G adj
  · exact adjunction_toCompanion_counit G adj

/-- Companions of `f` are in bijection with left adjoints of `G.loose` in `LooseBicat D`. -/
def companionEquivLeftAdjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Companion f ≃ Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose where
  toFun F := ⟨F.loose, F.adjunction G⟩
  invFun L := G.toCompanion L.adj
  left_inv F := G.toCompanion_adjunction F
  right_inv L := by
    cases L with
    | mk l adj =>
      simp only [toCompanion_loose]
      congr 1
      exact G.adjunction_toCompanion adj

@[simp]
theorem companionEquivLeftAdjoint_apply {a b : D} {f : a ⟶ b} (G : Conjoint f)
    (F : Companion f) :
    G.companionEquivLeftAdjoint F = ⟨F.loose, F.adjunction G⟩ := (rfl)

@[simp]
theorem companionEquivLeftAdjoint_symm_apply {a b : D} {f : a ⟶ b} (G : Conjoint f)
    (L : Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose) :
    G.companionEquivLeftAdjoint.symm L = G.toCompanion L.adj := (rfl)

/-- Given a conjoint `G : Conjoint f`, `f` has a companion if and only if `G.loose` is a right
adjoint in `LooseBicat D`. -/
theorem nonempty_companion_iff_isRightAdjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Nonempty (Companion f) ↔
      Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose :=
  ⟨fun ⟨F⟩ ↦ G.isRightAdjoint F, fun ⟨⟨L⟩⟩ ↦ ⟨G.toCompanion L.adj⟩⟩

end Conjoint

end

end TauCeti
