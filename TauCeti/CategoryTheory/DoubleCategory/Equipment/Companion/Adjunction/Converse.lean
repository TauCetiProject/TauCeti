/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Converse constructions for companion–conjoint adjunctions

Any two of a companion, a conjoint, and a bicategorical adjunction in `LooseBicat D` determine the
third: given a companion `f_!` and a right adjoint `r` of `f_!` in `LooseBicat D`, `r` carries a
canonical conjoint structure on `f`; dually, given a conjoint `f^*` and a left adjoint `l` of
`f^*`, `l` carries a canonical companion structure. These conversions are inverse to forming the
companion–conjoint adjunction `Companion.adjunction`, yielding equivalences between `Conjoint f` and
`Bicategory.RightAdjoint f_!` and between `Companion f` and `Bicategory.LeftAdjoint f^*`.

## Main declarations

* `TauCeti.Conjoint.ofCompanionAdjunction` and `TauCeti.Companion.ofConjointAdjunction`:
  converse constructions recovering a conjoint from a right adjoint of a companion and a companion
  from a left adjoint of a conjoint.
* `TauCeti.Conjoint.ofCompanionAdjunction_adjunction`,
  `TauCeti.Companion.adjunction_ofCompanionAdjunction`,
  `TauCeti.Companion.ofConjointAdjunction_adjunction`, and
  `TauCeti.Companion.adjunction_ofConjointAdjunction`: inverse reconstruction laws.
* `TauCeti.Companion.conjointEquivRightAdjoint` and `TauCeti.Conjoint.companionEquivLeftAdjoint`:
  equivalences identifying conjoints with right adjoints of a companion and companions with left
  adjoints of a conjoint.
* `TauCeti.Companion.nonempty_conjoint_iff_isLeftAdjoint` and
  `TauCeti.Conjoint.nonempty_companion_iff_isRightAdjoint`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3.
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
/-! ### Converse constructions from bicategorical adjunctions -/

private theorem Conjoint.ofCompanionAdjunction_hcomp_counit_factor {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp F.counit adj.counit =
      vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
        (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit, ← PseudoDoubleCategory.vcomp_id adj.counit]
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
    (hh := Category.comp_id _)]
  rfl

private theorem Conjoint.ofCompanionAdjunction_hcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp F.counit
        (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp (𝟙 b)) (Category.id_comp f))
          adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp
          (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
            (associator F.loose r F.loose) (Category.id_comp _) (Category.comp_id _))
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          (Category.id_comp f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
  calc
    _ = vcomp
        (hcomp (vcomp (cellId F.loose) (cellId F.loose) (Category.id_comp _) (Category.id_comp _))
          (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp (𝟙 b)) (Category.id_comp f)))
        (hcomp F.counit adj.counit) (Category.id_comp f) (Category.comp_id f) := by
      nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit,
        ← PseudoDoubleCategory.id_vcomp (cellId F.loose)]
      exact PseudoDoubleCategory.interchange
        (vcomp (cellId F.loose) (cellId F.loose) (Category.id_comp _) (Category.id_comp _))
        F.counit
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit
        (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    _ = vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
        (vcomp (hcomp (cellId F.loose) (hcomp (cellId r) F.unit)) (hcomp F.counit adj.counit)
          (Category.id_comp f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
      rw [PseudoDoubleCategory.interchange (cellId F.loose) (cellId F.loose)
        (rightUnitorInv r) (hcomp (cellId r) F.unit)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
      exact globular_vcomp_vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
        (hcomp (cellId F.loose) (hcomp (cellId r) F.unit)) (hcomp F.counit adj.counit)
    _ = vcomp (vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
          (associatorInv F.loose r (looseId a)) (Category.id_comp _) (Category.id_comp _))
        (vcomp (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
            (associator F.loose r F.loose) (Category.id_comp _) (Category.comp_id _))
          (hcomp F.counit adj.counit) (Category.id_comp f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
      rw [hcomp_hcomp_eq_associatorInv_vcomp (cellId F.loose) (cellId r) F.unit]
      rw [globular_vcomp_vcomp (associatorInv F.loose r (looseId a)) _
        (associator F.loose r F.loose)]
      rw [globular_vcomp_vcomp (associatorInv F.loose r (looseId a)) _ (hcomp F.counit adj.counit)]
      rw [← globular_vcomp_vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
        (associatorInv F.loose r (looseId a))]
    _ = _ := by
      have h1 : vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
          (associatorInv F.loose r (looseId a)) (Category.id_comp _) (Category.id_comp _) =
          rightUnitorInv (F.loose ⊙ r) := by
        rw [← rightUnitorInv_vcomp_associator, globular_vcomp_vcomp]; simp
      rw [h1, Conjoint.ofCompanionAdjunction_hcomp_counit_factor]

private theorem Conjoint.ofCompanionAdjunction_hswap {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp adj.unit (cellId (looseId a))) (hcomp (cellId (F.loose ⊙ r)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
  calc
    _ = hcomp adj.unit F.unit := by
        rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _)
          (hg := Category.id_comp _) (hh := Category.id_comp _)]
        have h : vcomp adj.unit (cellId (F.loose ⊙ r))
            (Category.id_comp _) (Category.id_comp _) = adj.unit :=
          PseudoDoubleCategory.vcomp_id _
        rw [h, PseudoDoubleCategory.id_vcomp]
    _ = _ := by
        nth_rw 1 [← PseudoDoubleCategory.id_vcomp adj.unit, ← PseudoDoubleCategory.vcomp_id F.unit]
        exact PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _)
          (Category.id_comp _) (Category.comp_id _)

private theorem Conjoint.ofCompanionAdjunction_counit_slide {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (K : Cell r (looseId b) (𝟙 b) f) :
    vcomp (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id f) (Category.comp_id (𝟙 a)))
      K (Category.comp_id f) (Category.id_comp f) =
      vcomp (hcomp F.counit K) (leftUnitor (looseId b))
        (Category.comp_id f) (Category.comp_id f) := by
  calc
    _ = vcomp (hcomp F.counit (cellId r))
        (vcomp (leftUnitor r) K (Category.id_comp (𝟙 b)) (Category.id_comp f))
        (Category.comp_id f) (Category.id_comp f) :=
      PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId r)) (leftUnitor r) K
        (f₂₃ := 𝟙 b) (g₂₃ := f)
    _ = vcomp (hcomp F.counit (cellId r))
        (vcomp (hcomp (cellId (looseId b)) K) (leftUnitor (looseId b))
          (Category.comp_id (𝟙 b)) (Category.comp_id f))
        (Category.comp_id f) (Category.id_comp f) := by
      rw [← PseudoDoubleCategory.unitCell_id b, ← PseudoDoubleCategory.leftUnitor_naturality K]
    _ = vcomp (hcomp (vcomp F.counit (cellId (looseId b)) (Category.comp_id _) (Category.id_comp _))
          (vcomp (cellId r) K (Category.id_comp _) (Category.id_comp _)))
        (leftUnitor (looseId b)) (Category.comp_id f) (Category.comp_id f) := by
      rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId r))
        (hcomp (cellId (looseId b)) K) (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f)]
      rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
        (hh := Category.id_comp _)]
    _ = _ := by
      rw [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit_step1 {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (vcomp
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) =
      vcomp (vcomp adj.unit (rightUnitorInv (F.loose ⊙ r))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (vcomp (hcomp (cellId (F.loose ⊙ r)) F.unit) (associator F.loose r F.loose)
            (Category.id_comp _) (Category.comp_id _))
          (vcomp (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
              (Category.id_comp f) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
          (Category.id_comp f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
  let K : Cell r (looseId b) (𝟙 b) f :=
    vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp (𝟙 b)) (Category.id_comp f)) adj.counit
      (Category.comp_id (𝟙 b)) (Category.comp_id f)
  calc
    _ = vcomp adj.unit
        (vcomp (hcomp F.counit K) (leftUnitor (looseId b))
          (Category.comp_id f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
      rw [PseudoDoubleCategory.vcomp_assoc adj.unit _ K
        (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := f)]
      rw [Conjoint.ofCompanionAdjunction_counit_slide F K]
    _ = _ := by
      rw [Conjoint.ofCompanionAdjunction_hcomp_counit F adj]
      rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.loose ⊙ r)) _ (leftUnitor (looseId b))
        (f₁₂ := f) (g₁₂ := f) (f₂₃ := f) (g₂₃ := f)]
      rw [← PseudoDoubleCategory.vcomp_assoc adj.unit (rightUnitorInv (F.loose ⊙ r)) _
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := f)]
      rw [PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
          (associator F.loose r F.loose) (Category.id_comp _) (Category.comp_id _))
        _ (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b)]
      rw [PseudoDoubleCategory.hcomp_cellId]

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (vcomp
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) =
      vcomp (rightUnitorInv (looseId a))
        (vcomp (hcomp (cellId (looseId a)) F.unit)
          (vcomp
            (vcomp
              (vcomp (vcomp (hcomp adj.unit (cellId F.loose)) (associator F.loose r F.loose)
                  (Category.id_comp _) (Category.id_comp _))
                (hcomp (cellId F.loose) adj.counit) (Category.id_comp _) (Category.id_comp _))
              (hcomp F.counit (cellId (looseId b))) (Category.id_comp f) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  calc
    _ = vcomp (rightUnitorInv (looseId a))
        (vcomp (vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
            (Category.id_comp _) (Category.comp_id _))
          (vcomp (associator F.loose r F.loose)
            (vcomp (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
                (Category.id_comp f) (Category.id_comp (𝟙 b)))
              (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [Conjoint.ofCompanionAdjunction_unit_vcomp_counit_step1 F adj,
        PseudoDoubleCategory.rightUnitorInv_naturality (m := looseId a) (n := F.loose ⊙ r)
          adj.unit, PseudoDoubleCategory.unitCell_id,
        PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
          (hcomp adj.unit (cellId (looseId a))) _ (f₂₃ := f) (g₂₃ := f),
        PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (F.loose ⊙ r)) F.unit)
          (associator F.loose r F.loose) _ (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b),
        ← PseudoDoubleCategory.vcomp_assoc (hcomp adj.unit (cellId (looseId a)))
          (hcomp (cellId (F.loose ⊙ r)) F.unit) _ (f₁₂ := 𝟙 a) (g₁₂ := f),
        Conjoint.ofCompanionAdjunction_hswap F adj]
    _ = _ := by
      rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
          (hcomp adj.unit (cellId F.loose)) _ (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b),
        ← PseudoDoubleCategory.vcomp_assoc (hcomp adj.unit (cellId F.loose))
          (associator F.loose r F.loose) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
        ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp adj.unit (cellId F.loose))
            (associator F.loose r F.loose) (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := 𝟙 b),
        ← globular_vcomp_vcomp (vcomp (hcomp adj.unit (cellId F.loose))
            (associator F.loose r F.loose) (Category.id_comp _) (Category.id_comp _))
          (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))]

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit_reassoc {a b : D} {f : a ⟶ b}
    (F : Companion f) :
    vcomp (rightUnitorInv (looseId a))
        (vcomp (hcomp (cellId (looseId a)) F.unit)
          (vcomp
            (vcomp (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
                (Category.id_comp _) (Category.id_comp _))
              (hcomp F.counit (cellId (looseId b))) (Category.id_comp f) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp
        (vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _))
        (vcomp (rightUnitorInv F.loose)
          (vcomp (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp f) (Category.comp_id f) := by
  rw [PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose) _ _)
      (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
      (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose) _ _) _ (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
      (leftUnitor F.loose) (rightUnitorInv F.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (cellId (looseId a)) F.unit)
        (leftUnitor F.loose) _ _) (rightUnitorInv F.loose) _ (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (vcomp (hcomp (cellId (looseId a)) F.unit) (leftUnitor F.loose) _ _) _
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp (cellId (looseId a)) F.unit) (leftUnitor F.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := 𝟙 a) (g₂₃ := f)]

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (vcomp
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) = unitCell f := by
  have hzig :
      vcomp (hcomp adj.unit (cellId F.loose))
        (vcomp (associator F.loose r F.loose) (hcomp (cellId F.loose) adj.counit)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
        vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
          (Category.id_comp _) (Category.id_comp _) := by
    have htri := adj.left_triangle
    rw [Bicategory.leftZigzag_eq] at htri
    simpa only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      LooseBicat.associator_hom, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] using htri
  have hL : vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _) = F.unit := by
    rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId, ← PseudoDoubleCategory.unitCell_id a,
      leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor F.unit]
  have hR : vcomp (rightUnitorInv F.loose)
      (vcomp (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
        (Category.comp_id _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = F.counit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
      leftUnitor_looseId_eq_rightUnitor_looseId, ← PseudoDoubleCategory.unitCell_id b,
      rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor F.counit]
  calc
    _ = vcomp (rightUnitorInv (looseId a))
        (vcomp (hcomp (cellId (looseId a)) F.unit)
          (vcomp
            (vcomp (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
                (Category.id_comp _) (Category.id_comp _))
              (hcomp F.counit (cellId (looseId b))) (Category.id_comp f) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [Conjoint.ofCompanionAdjunction_unit_vcomp_counit_aux F adj,
        globular_vcomp_vcomp (hcomp adj.unit (cellId F.loose))
          (associator F.loose r F.loose) (hcomp (cellId F.loose) adj.counit),
        hzig]
    _ = _ := by
      rw [Conjoint.ofCompanionAdjunction_unit_vcomp_counit_reassoc F, hL, hR]
      exact F.unit_vcomp_counit

private theorem Conjoint.ofCompanionAdjunction_middle_hcomp {a b : D} {f : a ⟶ b}
    (F : Companion f) (r : Loose b a) :
    hcomp (hcomp (cellId r) F.unit) (hcomp F.counit (cellId r)) =
      vcomp (vcomp (associator r (looseId a) (F.loose ⊙ r))
          (hcomp (cellId r) (vcomp (vcomp (associatorInv (looseId a) F.loose r)
                (hcomp (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
                    (Category.id_comp _) (Category.id_comp _)) (cellId r))
                (Category.id_comp _) (Category.id_comp _))
              (associator F.loose (looseId b) r) (Category.comp_id _) (Category.comp_id _)))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv r F.loose (looseId b ⊙ r)) (Category.comp_id _) (Category.comp_id _) := by
  calc
    _ = vcomp (vcomp (associator r (looseId a) (F.loose ⊙ r))
          (hcomp (cellId r) (hcomp F.unit (hcomp F.counit (cellId r))))
          (Category.id_comp _) (Category.id_comp _))
        (associatorInv r F.loose (looseId b ⊙ r)) (Category.comp_id _) (Category.comp_id _) :=
      hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r))
    _ = _ := by
      rw [hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit]

private theorem Conjoint.ofCompanionAdjunction_counit_hcomp_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (rightUnitorInv r)
        (hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp (𝟙 b)) (Category.id_comp f))
            adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
          (vcomp adj.unit
            (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
              (Category.comp_id f) (Category.comp_id (𝟙 a)))
            (Category.id_comp f) (Category.id_comp (𝟙 a))))
        (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)))
      (leftUnitor r) (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)) = cellId r := by
  have hsplit :
      hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp (𝟙 b)) (Category.id_comp f))
            adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
          (vcomp adj.unit
            (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
              (Category.comp_id f) (Category.comp_id (𝟙 a)))
            (Category.id_comp f) (Category.id_comp (𝟙 a))) =
        vcomp (vcomp (hcomp (rightUnitorInv r) adj.unit)
            (hcomp (hcomp (cellId r) F.unit) (hcomp F.counit (cellId r)))
            (Category.id_comp _) (Category.id_comp _))
          (hcomp adj.counit (leftUnitor r)) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.vcomp_assoc adj.unit (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.id_comp f) (Category.id_comp (𝟙 a))]
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.id_comp _)]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _)]
  rw [hsplit, Conjoint.ofCompanionAdjunction_middle_hcomp,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitorInv r) (β := adj.unit),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := adj.counit) (β := leftUnitor r)]
  simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let η : (𝟙 a' : a' ⟶ a') ⟶ f' ≫ r' := adj.unit
  let ε : r' ≫ f' ⟶ 𝟙 b' := adj.counit
  have htri : r' ◁ η ≫ (α_ r' f' r').inv ≫ ε ▷ r' =
      (ρ_ r').hom ≫ (λ_ r').inv := by
    simpa only [Bicategory.rightZigzag_eq] using adj.right_triangle
  have hbicat' : ((ρ_ r').inv ≫
      ((((ρ_ r').inv ▷ (𝟙 a') ≫ (r' ≫ 𝟙 a') ◁ η) ≫
        (((α_ r' (𝟙 a') (f' ≫ r')).hom ≫
          r' ◁ (((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r') ≫
            (α_ f' (𝟙 b') r').hom)) ≫
          (α_ r' f' (𝟙 b' ≫ r')).inv)) ≫
        (ε ▷ (𝟙 b' ≫ r') ≫ (𝟙 b') ◁ (λ_ r').hom))) ≫ (λ_ r').hom = 𝟙 r' := by
    calc
      _ = (ρ_ r').inv ≫ (r' ◁ η ≫ (α_ r' f' r').inv ≫ ε ▷ r') ≫ (λ_ r').hom := by bicategory
      _ = (ρ_ r').inv ≫ ((ρ_ r').hom ≫ (λ_ r').inv) ≫ (λ_ r').hom := by rw [htri]
      _ = 𝟙 r' := by bicategory
  simp only [a', b', f', r', η, ε,
    LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat'
  exact hbicat'

/-- Recover a conjoint of `f : a ⟶ b` from a companion `F : Companion f` and a bicategorical
adjunction `F.loose ⊣ r` in `LooseBicat D`. Exposed so consumers can compute `unit`/`counit` types
from `.loose`. -/
@[expose] def Conjoint.ofCompanionAdjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  counit := vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp (𝟙 b)) (Category.id_comp f))
    adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)
  unit := vcomp adj.unit
    (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.comp_id f) (Category.comp_id (𝟙 a)))
    (Category.id_comp f) (Category.id_comp (𝟙 a))
  unit_vcomp_counit := by exact Conjoint.ofCompanionAdjunction_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact Conjoint.ofCompanionAdjunction_counit_hcomp_unit F adj

@[simp]
theorem Conjoint.ofCompanionAdjunction_loose {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).loose = r := rfl

@[simp]
theorem Conjoint.ofCompanionAdjunction_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).counit =
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f) := (rfl)

@[simp]
theorem Conjoint.ofCompanionAdjunction_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).unit =
      vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)) := (rfl)

/-- Recover a companion of `f : a ⟶ b` from a conjoint `G : Conjoint f` and a bicategorical
adjunction `l ⊣ G.loose` in `LooseBicat D`, via tight duality. Exposed so consumers can compute
`unit`/`counit` types from `.loose`. -/
@[expose] def Companion.ofConjointAdjunction {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f :=
  Conjoint.tightOpEquivCompanion f
    (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
      (TightOp.looseBicatOfCo.mapAdjunction adj.co))

@[simp]
theorem Companion.ofConjointAdjunction_loose {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).loose = l := rfl

@[simp]
theorem Companion.ofConjointAdjunction_unit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).unit =
      vcomp adj.unit
        (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
          (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (Category.id_comp (𝟙 a)) (Category.id_comp f) := by
  have h1 : (Companion.ofConjointAdjunction G adj).unit =
      TightOp.Cell.unop (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
        (TightOp.looseBicatOfCo.mapAdjunction adj.co)).counit := rfl
  have hc := Conjoint.ofCompanionAdjunction_counit
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  rw [TightOp.mapAdjunction_co_counit] at hc
  have h2 := congr_arg TightOp.Cell.unop hc
  rw [h1, h2]
  simp only [Companion.tightOpEquivConjoint_symm_unit]
  rfl

@[simp]
theorem Companion.ofConjointAdjunction_counit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).counit =
      vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b)) := by
  have h1 : (Companion.ofConjointAdjunction G adj).counit =
      TightOp.Cell.unop (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
        (TightOp.looseBicatOfCo.mapAdjunction adj.co)).unit := rfl
  have hc := Conjoint.ofCompanionAdjunction_unit
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  rw [TightOp.mapAdjunction_co_unit] at hc
  have h2 := congr_arg TightOp.Cell.unop hc
  rw [h1, h2]
  simp only [Companion.tightOpEquivConjoint_symm_counit]
  rfl

/-! ### Inverse equivalences between companions, conjoints, and bicategorical adjoints -/

/-- Recovering a conjoint from the companion–conjoint adjunction `F.adjunction G` returns `G`. -/
@[simp]
theorem Conjoint.ofCompanionAdjunction_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Conjoint.ofCompanionAdjunction F (F.adjunction G) = G := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  calc
    vcomp (F.adjunction G).unit
        (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)) =
      vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp F.unit G.unit)
            (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
              (Category.comp_id f) (Category.comp_id (𝟙 a)))
            (Category.id_comp f) (Category.id_comp (𝟙 a)))
          (Category.id_comp f) (Category.id_comp (𝟙 a)) := by
        rw [Companion.adjunction_unit]
        exact PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
          (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a)
    _ = vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp (unitCell f) G.unit) (leftUnitor G.loose)
            (Category.comp_id f) (Category.comp_id (𝟙 a)))
          (Category.id_comp f) (Category.id_comp (𝟙 a)) := by
        rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit G.unit)
          (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
          (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a)]
        rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
          (hh := Category.id_comp (𝟙 a)), F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
    _ = vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp (unitCell f) G.unit)
            (Category.id_comp f) (Category.id_comp (𝟙 a)))
          (leftUnitor G.loose) (Category.comp_id f) (Category.comp_id (𝟙 a)) := by
        rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          PseudoDoubleCategory.vcomp_assoc_globular_left]
    _ = G.unit := leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor G.unit

private theorem Companion.adjunction_ofCompanionAdjunction_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (Conjoint.ofCompanionAdjunction F adj)).unit = adj.unit := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let η : (𝟙 a' : a' ⟶ a') ⟶ f' ≫ r' := adj.unit
  have hbicat : (ρ_ (𝟙 a')).inv ≫
      (((𝟙 a') ◁ η ≫
        (((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r') ≫
          (α_ f' (𝟙 b') r').hom)) ≫
        f' ◁ (λ_ r').hom) = η := by bicategory
  simp only [a', b', f', r', η, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  calc
    _ =
        vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp (cellId (looseId a)) adj.unit)
            (vcomp (hcomp F.unit (hcomp F.counit (cellId r)))
              (hcomp (cellId F.loose) (leftUnitor r)) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      simp only [Companion.adjunction_unit, Conjoint.ofCompanionAdjunction_unit,
        Conjoint.ofCompanionAdjunction_loose]
      nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.unit, ← PseudoDoubleCategory.vcomp_id F.unit]
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hh := Category.comp_id _),
        PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
          (hh := Category.comp_id _),
        ← globular_vcomp_vcomp (hcomp (cellId (looseId a)) adj.unit)
          (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))]
    _ = _ := by
      rw [hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit,
        ← globular_vcomp_vcomp (hcomp (cellId (looseId a)) adj.unit)
          (vcomp (vcomp (associatorInv (looseId a) F.loose r) _ _)
            (associator F.loose (looseId b) r))
          (hcomp (cellId F.loose) (leftUnitor r))]
      exact hbicat

private theorem Companion.adjunction_ofCompanionAdjunction_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (Conjoint.ofCompanionAdjunction F adj)).counit = adj.counit := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let ε : r' ≫ f' ⟶ 𝟙 b' := adj.counit
  have hbicat : ((((ρ_ r').inv ▷ f' ≫
      (((α_ r' (𝟙 a') f').hom ≫ r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv)) ≫
        (α_ r' f' (𝟙 b')).inv)) ≫
      ε ▷ (𝟙 b')) ≫ (ρ_ (𝟙 b')).hom) = ε := by bicategory
  simp only [a', b', f', r', ε, LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  calc
    _ =
        vcomp (vcomp (vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
              (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.id_comp _))
            (hcomp adj.counit (cellId (looseId b))) (Category.id_comp _) (Category.id_comp _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.comp_id _) := by
      simp only [Companion.adjunction_counit, Conjoint.ofCompanionAdjunction_counit,
        Conjoint.ofCompanionAdjunction_loose]
      nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp F.counit]
      rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
          (hh := Category.id_comp _),
        PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hh := Category.comp_id _)]
    _ = _ := by
      rw [hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit, F.hcomp_unit_counit]
      exact hbicat

/-- Forming `F.adjunction` with the conjoint recovered by `Conjoint.ofCompanionAdjunction F adj`
returns `adj`. -/
@[simp]
theorem Companion.adjunction_ofCompanionAdjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (Conjoint.ofCompanionAdjunction F adj) = adj :=
  Bicategory.Adjunction.ext (Companion.adjunction_ofCompanionAdjunction_unit F adj)
    (Companion.adjunction_ofCompanionAdjunction_counit F adj)

/-- Recovering a companion from the companion–conjoint adjunction `F.adjunction G` returns `F`. -/
@[simp]
theorem Companion.ofConjointAdjunction_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Companion.ofConjointAdjunction G (F.adjunction G) = F := by
  have h := Conjoint.ofCompanionAdjunction_adjunction
    ((Companion.tightOpEquivConjoint f).symm G) ((Conjoint.tightOpEquivCompanion f).symm F)
  rw [Companion.adjunction_tightOp] at h
  exact congrArg (Conjoint.tightOpEquivCompanion f) h

private theorem Conjoint.tightOpEquivCompanion_symm_ofConjointAdjunction {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Conjoint.tightOpEquivCompanion f).symm (Companion.ofConjointAdjunction G adj) =
      Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
        (TightOp.looseBicatOfCo.mapAdjunction adj.co) :=
  (Conjoint.tightOpEquivCompanion f).symm_apply_apply _

/-- Forming `Companion.adjunction` with the companion recovered by
`Companion.ofConjointAdjunction G adj` and `G` returns `adj`. -/
@[simp]
theorem Companion.adjunction_ofConjointAdjunction {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).adjunction G = adj := by
  have h := Companion.adjunction_ofCompanionAdjunction
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  -- By eta for `Conjoint`, `(Conjoint.tightOpEquivCompanion f).symm (ofConjointAdjunction G adj)`
  -- is definitionally the inner `ofCompanionAdjunction`
  -- (`Conjoint.tightOpEquivCompanion_symm_ofConjointAdjunction`).
  have htrans :
      ∀ C : Conjoint f.op,
        C = Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
          (TightOp.looseBicatOfCo.mapAdjunction adj.co) →
        HEq
          (Companion.adjunction ((Companion.tightOpEquivConjoint f).symm G) C)
          (Companion.adjunction ((Companion.tightOpEquivConjoint f).symm G)
            (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
              (TightOp.looseBicatOfCo.mapAdjunction adj.co))) := by
    intro C hC
    subst hC
    exact HEq.rfl
  have h' :
      Companion.adjunction ((Companion.tightOpEquivConjoint f).symm G)
          ((Conjoint.tightOpEquivCompanion f).symm (Companion.ofConjointAdjunction G adj)) =
        TightOp.looseBicatOfCo.mapAdjunction adj.co :=
    eq_of_heq
      ((htrans _ (Conjoint.tightOpEquivCompanion_symm_ofConjointAdjunction G adj)).trans
        (heq_of_eq h))
  rw [Companion.adjunction_tightOp] at h'
  ext
  · have hc := congrArg Bicategory.Adjunction.counit h'
    simp only [TightOp.mapAdjunction_co_counit] at hc
    exact congrArg TightOp.Cell.unop hc
  · have hu := congrArg Bicategory.Adjunction.unit h'
    simp only [TightOp.mapAdjunction_co_unit] at hu
    exact congrArg TightOp.Cell.unop hu

/-- Equivalence between conjoints of `f : a ⟶ b` and right adjoints to a given companion
`F : Companion f` in `LooseBicat D`. Exposed so consumers can compute `.right` in `.adj` lemmas. -/
@[expose] def Companion.conjointEquivRightAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Conjoint f ≃ Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose where
  toFun G := ⟨G.loose, F.adjunction G⟩
  invFun R := Conjoint.ofCompanionAdjunction F R.adj
  left_inv G := Conjoint.ofCompanionAdjunction_adjunction F G
  right_inv R := by
    cases R
    simp

@[simp]
theorem Companion.conjointEquivRightAdjoint_apply_right {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    (F.conjointEquivRightAdjoint G).right = G.loose := (rfl)

@[simp]
theorem Companion.conjointEquivRightAdjoint_apply_adj {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    (F.conjointEquivRightAdjoint G).adj = F.adjunction G := (rfl)

@[simp]
theorem Companion.conjointEquivRightAdjoint_symm_apply {a b : D} {f : a ⟶ b}
    (F : Companion f)
    (R : Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose) :
    F.conjointEquivRightAdjoint.symm R = Conjoint.ofCompanionAdjunction F R.adj := (rfl)

/-- Equivalence between companions of `f : a ⟶ b` and left adjoints to a given conjoint
`G : Conjoint f` in `LooseBicat D`. Exposed so consumers can compute `.left` in `.adj` lemmas. -/
@[expose] def Conjoint.companionEquivLeftAdjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Companion f ≃ Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose where
  toFun F := ⟨F.loose, F.adjunction G⟩
  invFun L := Companion.ofConjointAdjunction G L.adj
  left_inv F := Companion.ofConjointAdjunction_adjunction F G
  right_inv L := by
    cases L
    simp

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_apply_left {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (F : Companion f) :
    (G.companionEquivLeftAdjoint F).left = F.loose := (rfl)

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_apply_adj {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (F : Companion f) :
    (G.companionEquivLeftAdjoint F).adj = F.adjunction G := (rfl)

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_symm_apply {a b : D} {f : a ⟶ b}
    (G : Conjoint f)
    (L : Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose) :
    G.companionEquivLeftAdjoint.symm L = Companion.ofConjointAdjunction G L.adj := (rfl)

/-- Given a companion `F` of `f`, `f` admits a conjoint if and only if `F.loose` is a left
adjoint in `LooseBicat D`. -/
theorem Companion.nonempty_conjoint_iff_isLeftAdjoint {a b : D} {f : a ⟶ b}
    (F : Companion f) :
    Nonempty (Conjoint f) ↔
      Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  ⟨fun ⟨G⟩ ↦ Bicategory.IsLeftAdjoint.mk (F.adjunction G),
    fun ⟨⟨_, adj⟩⟩ ↦ ⟨Conjoint.ofCompanionAdjunction F adj⟩⟩

/-- Given a conjoint `G` of `f`, `f` admits a companion if and only if `G.loose` is a right
adjoint in `LooseBicat D`. -/
theorem Conjoint.nonempty_companion_iff_isRightAdjoint {a b : D} {f : a ⟶ b}
    (G : Conjoint f) :
    Nonempty (Companion f) ↔
      Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose :=
  ⟨fun ⟨F⟩ ↦ Bicategory.IsRightAdjoint.mk (F.adjunction G),
    fun ⟨⟨_, adj⟩⟩ ↦ ⟨Companion.ofConjointAdjunction G adj⟩⟩
end

end TauCeti
