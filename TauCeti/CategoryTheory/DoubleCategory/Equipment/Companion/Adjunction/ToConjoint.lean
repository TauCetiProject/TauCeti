/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Conjoint from a companion and a right adjoint

Given a companion `F : Companion f` of a tight arrow `f : a ⟶ b`, any right adjoint `r` to
`F.loose` in `LooseBicat D` carries a canonical `Conjoint f` structure `F.toConjoint adj`.
Together with `Companion.adjunction`, this yields an equivalence
`Companion.conjointEquivRightAdjoint` between `Conjoint f` and right adjoints of `F.loose`
in `LooseBicat D`.

## Main declarations

* `TauCeti.Companion.toConjoint`: constructs a `Conjoint f` from a right adjoint to `F.loose` in
  `LooseBicat D`.
* `TauCeti.Companion.toConjoint_adjunction`, `TauCeti.Companion.adjunction_toConjoint`: the
  round-trip identities showing `toConjoint` and `adjunction` are mutually inverse.
* `TauCeti.Companion.conjointEquivRightAdjoint`: equivalence `Conjoint f ≃ RightAdjoint F.loose`.
* `TauCeti.Companion.nonempty_conjoint_iff_isLeftAdjoint`: `Nonempty (Conjoint f)` holds if and
  only if `F.loose` is a left adjoint in `LooseBicat D`.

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

namespace Companion

private theorem toConjoint_unit_vcomp_counit_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) (r : Loose b a) :
    vcomp (hcomp F.counit (cellId r))
      (vcomp (rightUnitorInv (looseId b ⊙ r))
        (vcomp (associator (looseId b) r (looseId a))
          (vcomp (leftUnitor (r ⊙ looseId a)) (hcomp (cellId r) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.id_comp _) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp (associator F.loose r (looseId a))
          (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
            (leftUnitor (r ⊙ F.loose))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hl : vcomp (leftUnitor (r ⊙ looseId a)) (hcomp (cellId r) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit)) (leftUnitor (r ⊙ F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id b,
      ← PseudoDoubleCategory.leftUnitor_naturality (hcomp (cellId r) F.unit),
      PseudoDoubleCategory.unitCell_id]
  rw [hl, ← vcomp_globular_vcomp (hcomp F.counit (cellId r))
      (rightUnitorInv (looseId b ⊙ r)) _ (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.rightUnitorInv_naturality (hcomp F.counit (cellId r)),
    PseudoDoubleCategory.unitCell_id a,
    globular_vcomp_vcomp (rightUnitorInv (F.loose ⊙ r))
      (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a))) _
      (Category.comp_id _) (Category.id_comp _),
    ← vcomp_globular_vcomp (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a)))
      (associator (looseId b) r (looseId a)) _ (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.associator_naturality F.counit (cellId r) (cellId (looseId a)),
    globular_vcomp_vcomp (associator F.loose r (looseId a))
      (hcomp F.counit (hcomp (cellId r) (cellId (looseId a)))) _
      (Category.comp_id _) (Category.id_comp _),
    ← vcomp_vcomp_globular (hcomp F.counit (hcomp (cellId r) (cellId (looseId a))))
      (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit)) (leftUnitor (r ⊙ F.loose))
      (Category.comp_id _) (Category.id_comp _),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]

private theorem toConjoint_pull_counit_bot {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp F.counit (cellId (r ⊙ F.loose)))
        (vcomp (leftUnitor (r ⊙ F.loose)) adj.counit (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) =
      vcomp (hcomp (cellId F.loose) adj.counit)
        (vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hn := (PseudoDoubleCategory.leftUnitor_naturality adj.counit).symm
  dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct] at hn
  rw [hn, PseudoDoubleCategory.unitCell_id b,
    ← vcomp_vcomp_globular (hcomp F.counit (cellId (r ⊙ F.loose)))
      (hcomp (cellId (looseId b)) adj.counit) (leftUnitor (looseId b))
      (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.comp_id _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_id adj.counit, ← PseudoDoubleCategory.id_vcomp F.counit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _)]
  dsimp only [CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rw [vcomp_vcomp_globular (hcomp (cellId F.loose) adj.counit)
      (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId b,
    ← PseudoDoubleCategory.unitCell_id b, PseudoDoubleCategory.rightUnitor_naturality F.counit,
    PseudoDoubleCategory.unitCell_id]
  dsimp only [CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  simp only [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]

private theorem toConjoint_pull_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (associator F.loose r (looseId a))
      (vcomp (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
          (leftUnitor (r ⊙ F.loose)) (Category.comp_id _) (Category.comp_id _))
        adj.counit (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit)
            (vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  have hsplit : hcomp F.counit (hcomp (cellId r) F.unit) =
      vcomp (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
        (hcomp F.counit (cellId (r ⊙ F.loose)))
        (Category.id_comp f) (Category.comp_id f) := by
    rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp f)
        (Category.id_comp _) (Category.comp_id f),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  rw [hsplit, vcomp_vcomp_globular _ (leftUnitor (r ⊙ F.loose)) adj.counit
      (Category.comp_id _) (Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
      (hcomp F.counit (cellId (r ⊙ F.loose))) _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.id_comp _) (hg' := Category.comp_id _),
    toConjoint_pull_counit_bot F adj,
    ← globular_vcomp_vcomp (associator F.loose r (looseId a))
      (hcomp (cellId F.loose) (hcomp (cellId r) F.unit)) _
      (Category.id_comp _) (Category.comp_id _),
    ← PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId r) F.unit,
    PseudoDoubleCategory.hcomp_cellId F.loose r]
  simp only [vcomp_globular_vcomp]

private theorem toConjoint_pull_unit_swap {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp adj.unit (cellId (looseId a)))
        (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
  dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
    LooseBicat.categoryStruct]
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _), PseudoDoubleCategory.hcomp_cellId,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  symm
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _), PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem toConjoint_pull_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r)
    {γ : Globular ((F.loose ⊙ r) ⊙ F.loose) F.loose} :
    vcomp (vcomp adj.unit (rightUnitorInv (F.loose ⊙ r))
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) γ
        (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) =
      vcomp F.unit
        (vcomp (leftUnitorInv F.loose)
          (vcomp (hcomp adj.unit (cellId F.loose)) γ (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  have htop : vcomp adj.unit (rightUnitorInv (F.loose ⊙ r))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (leftUnitorInv (looseId a)) (hcomp adj.unit (cellId (looseId a)))
        (Category.id_comp _) (Category.id_comp _) := by
    have hn := PseudoDoubleCategory.rightUnitorInv_naturality adj.unit
    dsimp only [CategoryStruct.comp, CategoryStruct.id, Bicategory.toCategoryStruct,
      LooseBicat.categoryStruct] at hn
    rw [hn, PseudoDoubleCategory.unitCell_id a,
      PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId a]
  have hl : vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp F.unit (leftUnitorInv F.loose) (Category.comp_id _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.unitCell_id a,
      ← PseudoDoubleCategory.leftUnitorInv_naturality F.unit]
  rw [htop, globular_vcomp_vcomp (leftUnitorInv (looseId a))
      (hcomp adj.unit (cellId (looseId a)))
      (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) γ _ _)
      (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (hcomp adj.unit (cellId (looseId a)))
      (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) γ
      (Category.id_comp _) (Category.comp_id _),
    toConjoint_pull_unit_swap F adj,
    vcomp_globular_vcomp (hcomp (cellId (looseId a)) F.unit)
      (hcomp adj.unit (cellId F.loose)) γ (Category.id_comp _) (Category.comp_id _),
    ← globular_vcomp_vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit) _
      (Category.id_comp _) (Category.comp_id _),
    hl]
  simp only [vcomp_globular_vcomp]

private theorem toConjoint_left_zigzag {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (leftUnitorInv F.loose)
      (vcomp (hcomp adj.unit (cellId F.loose))
        (vcomp (associator F.loose r F.loose)
          (vcomp (hcomp (cellId F.loose) adj.counit) (rightUnitor F.loose)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = cellId F.loose := by
  have ht := adj.left_triangle
  rw [Bicategory.leftZigzag_eq] at ht
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at ht
  rw [← globular_vcomp_vcomp (associator F.loose r F.loose) (hcomp (cellId F.loose) adj.counit),
    ← globular_vcomp_vcomp (hcomp adj.unit (cellId F.loose)) _, ht, globular_vcomp_vcomp,
    ← globular_vcomp_vcomp (leftUnitorInv F.loose) (leftUnitor F.loose),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.leftUnitorInv_vcomp]

private theorem toConjoint_unitor_swap {a b : D} (r : Loose b a) :
    vcomp (leftUnitor r) (rightUnitorInv r) (Category.id_comp _) (Category.id_comp _) =
      vcomp (vcomp (rightUnitorInv (looseId b ⊙ r))
          (associator (looseId b) r (looseId a)) (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (r ⊙ looseId a)) (Category.id_comp _) (Category.id_comp _) := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let r' : b' ⟶ a' := r
  have hb : (λ_ r').hom ≫ (ρ_ r').inv =
      ((ρ_ (𝟙 b' ≫ r')).inv ≫ (α_ (𝟙 b') r' (𝟙 a')).hom) ≫ (λ_ (r' ≫ 𝟙 a')).hom := by
    bicategory
  simp only [a', b', r', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom] at hb
  exact hb

private theorem toConjoint_unit_vcomp_counit_reassoc {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _))
      (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id _) (Category.id_comp _) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp (associator F.loose r (looseId a))
          (vcomp (vcomp (hcomp F.counit (hcomp (cellId r) F.unit))
              (leftUnitor (r ⊙ F.loose)) (Category.comp_id _) (Category.comp_id _))
            adj.counit (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [globular_vcomp_vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) adj.counit
      (Category.id_comp _) (Category.comp_id _),
    vcomp_globular_vcomp (hcomp F.counit (cellId r)) (leftUnitor r) _
      (Category.comp_id _) (Category.id_comp _),
    ← globular_vcomp_vcomp (leftUnitor r) (rightUnitorInv r) _
      (Category.id_comp _) (Category.id_comp _),
    toConjoint_unitor_swap r,
    globular_vcomp_vcomp (vcomp (rightUnitorInv (looseId b ⊙ r))
        (associator (looseId b) r (looseId a)) (Category.id_comp _) (Category.id_comp _))
      (leftUnitor (r ⊙ looseId a)) _ (Category.id_comp _) (Category.id_comp _),
    globular_vcomp_vcomp (rightUnitorInv (looseId b ⊙ r))
      (associator (looseId b) r (looseId a)) _ (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (leftUnitor (r ⊙ looseId a)) (hcomp (cellId r) F.unit) adj.counit
      (Category.id_comp _) (Category.comp_id _),
    ← globular_vcomp_vcomp (associator (looseId b) r (looseId a)) _ adj.counit
      (Category.id_comp _) (Category.comp_id _),
    ← globular_vcomp_vcomp (rightUnitorInv (looseId b ⊙ r)) _ adj.counit
      (Category.id_comp _) (Category.comp_id _),
    ← vcomp_vcomp_globular (hcomp F.counit (cellId r)) _ adj.counit
      (Category.comp_id _) (Category.id_comp _),
    toConjoint_unit_vcomp_counit_aux F r,
    globular_vcomp_vcomp (rightUnitorInv (F.loose ⊙ r)) _ adj.counit
      (Category.comp_id _) (Category.comp_id _),
    globular_vcomp_vcomp (associator F.loose r (looseId a)) _ adj.counit
      (Category.comp_id _) (Category.comp_id _)]

private theorem toConjoint_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a)))
      (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id _) (Category.id_comp _) = unitCell f := by
  rw [vcomp_vcomp_globular adj.unit (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.id_comp f) (Category.id_comp (𝟙 a)),
    globular_vcomp_vcomp adj.unit _ _ (Category.comp_id _) (Category.id_comp _),
    toConjoint_unit_vcomp_counit_reassoc F adj,
    toConjoint_pull_counit F adj,
    ← globular_vcomp_vcomp (hcomp (cellId F.loose) adj.counit) (rightUnitor F.loose) F.counit
      (Category.id_comp _) (Category.id_comp _),
    ← globular_vcomp_vcomp (associator F.loose r F.loose) _ F.counit
      (Category.id_comp _) (Category.id_comp _),
    ← vcomp_globular_vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) _ F.counit
      (Category.id_comp f) (Category.comp_id f),
    ← globular_vcomp_vcomp (rightUnitorInv (F.loose ⊙ r)) _ F.counit
      (Category.id_comp f) (Category.comp_id f),
    ← globular_vcomp_vcomp adj.unit _ F.counit (Category.id_comp f) (Category.comp_id f),
    ← globular_vcomp_vcomp adj.unit (rightUnitorInv (F.loose ⊙ r)) _
      (Category.id_comp _) (Category.id_comp _),
    toConjoint_pull_unit F adj,
    toConjoint_left_zigzag F adj, PseudoDoubleCategory.vcomp_id, F.unit_vcomp_counit]

private theorem toConjoint_counit_hcomp_unit_bicat {a' b' : LooseBicat D}
    {f' : a' ⟶ b'} {r' : b' ⟶ a'}
    (adj : Bicategory.Adjunction (B := LooseBicat D) f' r') :
    ((ρ_ r').inv ≫ (r' ◁ adj.unit ≫ (ρ_ r').inv ▷ (f' ≫ r')) ≫
      (α_ r' (𝟙 a') (f' ≫ r')).hom ≫
      r' ◁ ((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫
        (α_ f' (𝟙 b') r').hom) ≫
      (α_ r' f' (𝟙 b' ≫ r')).inv ≫
      ((r' ≫ f') ◁ (λ_ r').hom ≫ adj.counit ▷ r') ≫
      (λ_ r').hom) = 𝟙 r' := by
  have hmid :
      (ρ_ r').inv ▷ (f' ≫ r') ≫ (α_ r' (𝟙 a') (f' ≫ r')).hom ≫
        r' ◁ (α_ (𝟙 a') f' r').inv ≫ r' ◁ ((λ_ f').hom ▷ r') =
      𝟙 (r' ≫ (f' ≫ r')) := by bicategory
  have hbot :
      r' ◁ ((ρ_ f').inv ▷ r') ≫ r' ◁ (α_ f' (𝟙 b') r').hom ≫
        (α_ r' f' (𝟙 b' ≫ r')).inv ≫ (r' ≫ f') ◁ (λ_ r').hom =
      (α_ r' f' r').inv := by bicategory
  have hcoher :
      ((ρ_ r').inv ≫ (r' ◁ adj.unit ≫ (ρ_ r').inv ▷ (f' ≫ r')) ≫
        (α_ r' (𝟙 a') (f' ≫ r')).hom ≫
        r' ◁ ((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫
          (α_ f' (𝟙 b') r').hom) ≫
        (α_ r' f' (𝟙 b' ≫ r')).inv ≫
        ((r' ≫ f') ◁ (λ_ r').hom ≫ adj.counit ▷ r') ≫
        (λ_ r').hom) =
      (ρ_ r').inv ≫ Bicategory.rightZigzag adj.unit adj.counit ≫ (λ_ r').hom := by
    rw [Bicategory.rightZigzag_eq]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
      Category.assoc] at hmid hbot ⊢
    rw [reassoc_of% hmid, reassoc_of% hbot]
  rw [hcoher, adj.right_triangle]
  bicategory

private theorem toConjoint_counit_hcomp_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (rightUnitorInv r)
        (hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp (𝟙 b)) (Category.id_comp f))
            adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
          (vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
              (Category.id_comp f) (Category.id_comp (𝟙 a)))
            (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a))))
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor r) (Category.id_comp _) (Category.id_comp _) = cellId r := by
  rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r)),
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
    F.hcomp_unit_counit,
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := rightUnitorInv r) (β := adj.unit),
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (α := adj.counit) (β := leftUnitor r)]
  have hgoal := toConjoint_counit_hcomp_unit_bicat adj
  simp only [LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    globular_vcomp_vcomp] at hgoal ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hgoal ⊢
  convert hgoal

/-- A right adjoint `r` of a companion `F : Companion f` in `LooseBicat D` carries a canonical
conjoint structure for `f`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.toConjoint adj).loose`.
@[expose] def toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  counit := vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp (𝟙 b)) (Category.id_comp f))
    adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)
  unit := vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
      (Category.id_comp f) (Category.id_comp (𝟙 a)))
    (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a))
  unit_vcomp_counit := by exact toConjoint_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact toConjoint_counit_hcomp_unit F adj

@[simp]
theorem toConjoint_loose {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).loose = r := rfl

@[simp]
theorem toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).unit =
      vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
          (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a)) := (rfl)

@[simp]
theorem toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).counit =
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f) := (rfl)

/-- Recovering a conjoint from `F.adjunction G` returns `G`. -/
@[simp]
theorem toConjoint_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.toConjoint (F.adjunction G) = G := by
  have hu : (F.toConjoint (F.adjunction G)).unit = G.unit := by
    simp only [toConjoint_unit, adjunction_unit_def]
    dsimp only [CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
    rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (hcomp F.counit (cellId G.loose)) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp f) (Category.id_comp (𝟙 a)),
      ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp f) (Category.comp_id f)
        (Category.id_comp (𝟙 a)),
      F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
      leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]
  exact Conjoint.ext_of_unit rfl (heq_of_eq hu)

private theorem adjunction_toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).unit = adj.unit := by
  have hmid : hcomp F.unit (vcomp (vcomp adj.unit (hcomp F.counit (cellId r))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
        (leftUnitor r) (Category.comp_id f) (Category.comp_id (𝟙 a))) =
      vcomp (hcomp (cellId (looseId a)) adj.unit)
        (vcomp (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
    symm
    rw [← PseudoDoubleCategory.interchange F.unit (cellId F.loose)
        (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id,
      ← PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.vcomp_assoc adj.unit (hcomp F.counit (cellId r)) (leftUnitor r)
        (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
        (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
        (hf := Category.comp_id _) (hg := Category.comp_id _)
        (hf' := Category.id_comp _) (hg' := Category.id_comp _)]
  rw [adjunction_unit_def]
  dsimp only [toConjoint, CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rw [hmid,
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let u : 𝟙 a' ⟶ f' ≫ r' := adj.unit
  have hbicat : (λ_ (𝟙 a')).inv ≫ 𝟙 a' ◁ u ≫
      ((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫ (α_ f' (𝟙 b') r').hom) ≫
      f' ◁ (λ_ r').hom = u := by
    have h1 : (λ_ (𝟙 a')).inv ≫ 𝟙 a' ◁ u = u ≫ (λ_ (f' ≫ r')).inv := by bicategory
    have h2 : (λ_ (f' ≫ r')).inv ≫ (α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r' ≫
        (α_ f' (𝟙 b') r').hom ≫ f' ◁ (λ_ r').hom = 𝟙 (f' ≫ r') := by bicategory
    simp only [Category.assoc] at h2 ⊢
    rw [reassoc_of% h1, h2, Category.comp_id]
  simp only [a', b', f', r', u, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, globular_vcomp_vcomp] at hbicat ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hbicat ⊢
  exact hbicat

private theorem adjunction_toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).counit = adj.counit := by
  have hmid : hcomp (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)) F.counit =
      vcomp (vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
          (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.id_comp _))
        (hcomp adj.counit (cellId (looseId b))) (Category.id_comp _) (Category.id_comp _) := by
    symm
    rw [← PseudoDoubleCategory.interchange (rightUnitorInv r) (hcomp (cellId r) F.unit)
        (cellId F.loose) F.counit
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _))
        adj.counit F.counit (cellId (looseId b))
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id]
  rw [adjunction_counit_def]
  dsimp only [toConjoint, CategoryStruct.id, Bicategory.toCategoryStruct, LooseBicat.categoryStruct]
  rw [hmid,
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit, F.hcomp_unit_counit]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let c : r' ≫ f' ⟶ 𝟙 b' := adj.counit
  have hbicat : ((ρ_ r').inv ▷ f' ≫
      ((α_ r' (𝟙 a') f').hom ≫ r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ r' f' (𝟙 b')).inv) ≫
      c ▷ 𝟙 b') ≫ (λ_ (𝟙 b')).hom = c := by
    have h1 : (ρ_ r').inv ▷ f' ≫ (α_ r' (𝟙 a') f').hom ≫
        r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv) ≫ (α_ r' f' (𝟙 b')).inv =
        (ρ_ (r' ≫ f')).inv := by bicategory
    have h2 : (ρ_ (r' ≫ f')).inv ≫ c ▷ 𝟙 b' ≫ (λ_ (𝟙 b')).hom = c := by
      have hunit : (λ_ (𝟙 b')).hom = (ρ_ (𝟙 b')).hom := by bicategory
      rw [hunit]
      bicategory
    simp only [Category.assoc] at h1 h2 ⊢
    rw [reassoc_of% h1, h2]
  simp only [a', b', f', r', c, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, globular_vcomp_vcomp] at hbicat ⊢
  dsimp only [Quiver.Hom, CategoryStruct.comp, CategoryStruct.id, Bicategory.homCategory,
    LooseHom.category, Bicategory.toCategoryStruct, LooseBicat.categoryStruct] at hbicat ⊢
  exact hbicat

/-- Recovering an adjunction from `F.toConjoint adj` returns `adj`. -/
@[simp]
theorem adjunction_toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (F.toConjoint adj) = adj := by
  ext
  · exact adjunction_toConjoint_unit F adj
  · exact adjunction_toConjoint_counit F adj

/-- Conjoints of `f` are in bijection with right adjoints of `F.loose` in `LooseBicat D`. -/
def conjointEquivRightAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Conjoint f ≃ Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose where
  toFun G := ⟨G.loose, F.adjunction G⟩
  invFun R := F.toConjoint R.adj
  left_inv G := F.toConjoint_adjunction G
  right_inv R := by
    cases R with
    | mk r adj =>
      simp only [toConjoint_loose]
      congr 1
      exact F.adjunction_toConjoint adj

@[simp]
theorem conjointEquivRightAdjoint_apply {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.conjointEquivRightAdjoint G = ⟨G.loose, F.adjunction G⟩ := (rfl)

@[simp]
theorem conjointEquivRightAdjoint_symm_apply {a b : D} {f : a ⟶ b} (F : Companion f)
    (R : Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose) :
    F.conjointEquivRightAdjoint.symm R = F.toConjoint R.adj := (rfl)

/-- Given a companion `F : Companion f`, `f` has a conjoint if and only if `F.loose` is a left
adjoint in `LooseBicat D`. -/
theorem nonempty_conjoint_iff_isLeftAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Nonempty (Conjoint f) ↔
      Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  ⟨fun ⟨G⟩ ↦ F.isLeftAdjoint G, fun ⟨⟨R⟩⟩ ↦ ⟨F.toConjoint R.adj⟩⟩

end Companion

end

end TauCeti
