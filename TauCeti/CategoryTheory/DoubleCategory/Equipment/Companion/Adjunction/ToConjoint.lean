/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Conjoint from a right adjoint of a companion

Conversely to `TauCeti.Companion.adjunction`, any right adjoint `r` of a companion
`F : Companion f` in `LooseBicat D` carries the structure of a conjoint of `f`
(`Companion.toConjoint`), and this construction is mutually inverse to `Companion.adjunction`.

## Main declarations

* `TauCeti.Companion.toConjoint`: constructs a conjoint of `f` from a right adjoint to `F.loose`
  in `LooseBicat D`.
* `TauCeti.Companion.toConjoint_adjunction` and `TauCeti.Companion.adjunction_toConjoint`:
  round-trip identities between `Companion.adjunction` and `Companion.toConjoint`.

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

namespace Companion

/-! ### Conjoint from a right adjoint of a companion -/

private theorem toConjoint_unit_vcomp_counit_mid_aux {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp (cellId (looseId a)) F.unit)
        (vcomp (hcomp adj.unit (cellId F.loose))
          (vcomp (associator F.loose r F.loose)
            (vcomp (hcomp (cellId F.loose) adj.counit)
              (vcomp (hcomp F.counit (cellId (looseId b))) (rightUnitor (looseId b))
                (Category.comp_id _) (Category.comp_id _))
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp adj.unit (cellId (looseId a)))
        (vcomp (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a)))
          (vcomp (associator (looseId b) r (looseId a))
            (vcomp (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
              (vcomp (hcomp (cellId (looseId b)) adj.counit) (rightUnitor (looseId b))
                (Category.id_comp _) (Category.comp_id _))
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  let tail := vcomp (hcomp (cellId (looseId b)) adj.counit) (rightUnitor (looseId b))
    (Category.id_comp _) (Category.comp_id _)
  have h₁ : vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp adj.unit (cellId (looseId a))) (hcomp (cellId (F.loose ⊙ r)) F.unit)
        (Category.comp_id _) (Category.id_comp _) :=
    vcomp_hcomp_cellId_swap (m₁ := looseId a) adj.unit F.unit
  have h₂ : vcomp (hcomp (cellId (F.loose ⊙ r)) F.unit) (associator F.loose r F.loose)
        (Category.id_comp _) (Category.comp_id _) =
      vcomp (associator F.loose r (looseId a)) (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
        (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.hcomp_cellId F.loose r]
    exact PseudoDoubleCategory.associator_naturality (cellId F.loose) (cellId r) F.unit
  have h₄₅ : vcomp (hcomp (cellId F.loose) adj.counit)
        (vcomp (hcomp F.counit (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _)) (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp F.counit (cellId (r ⊙ F.loose))) tail
        (Category.comp_id _) (Category.comp_id _) := by
    rw [← globular_vcomp_vcomp, vcomp_hcomp_cellId_swap (n₂ := looseId b) F.counit adj.counit,
      vcomp_globular_vcomp]
    -- `r ≫ F.loose` is definitionally `r ⊙ F.loose` in `LooseBicat D`.
    rfl
  have hswap : vcomp (hcomp (cellId F.loose) (hcomp (cellId r) F.unit))
        (vcomp (hcomp F.counit (cellId (r ⊙ F.loose))) tail
          (Category.comp_id _) (Category.comp_id _)) (Category.id_comp _) (Category.comp_id _) =
      vcomp (hcomp F.counit (cellId (r ⊙ looseId a)))
        (vcomp (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit)) tail
          (Category.id_comp _) (Category.comp_id _)) (Category.comp_id _) (Category.id_comp _) := by
    rw [← vcomp_vcomp_globular, vcomp_hcomp_cellId_swap F.counit (hcomp (cellId r) F.unit),
      vcomp_vcomp_globular]
  have h₅ : vcomp (associator F.loose r (looseId a)) (hcomp F.counit (cellId (r ⊙ looseId a)))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a)))
        (associator (looseId b) r (looseId a)) (Category.comp_id _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.hcomp_cellId r (looseId a)]
    exact (PseudoDoubleCategory.associator_naturality F.counit (cellId r) (cellId (looseId a))).symm
  rw [← vcomp_globular_vcomp, h₁, globular_vcomp_vcomp]
  congr 1
  rw [h₄₅, ← vcomp_globular_vcomp, h₂, globular_vcomp_vcomp, hswap,
    ← globular_vcomp_vcomp, h₅, vcomp_globular_vcomp]

private theorem toConjoint_unit_vcomp_counit_mid {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp (cellId (looseId a)) F.unit)
        (vcomp (hcomp adj.unit (cellId F.loose))
          (vcomp (associator F.loose r F.loose)
            (vcomp (hcomp (cellId F.loose) adj.counit)
              (vcomp (hcomp F.counit (cellId (looseId b))) (rightUnitor (looseId b))
                (Category.comp_id _) (Category.comp_id _))
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.comp_id _) =
      vcomp
        (hcomp (vcomp adj.unit (hcomp F.counit (cellId r))
            (Category.id_comp _) (Category.id_comp _)) (cellId (looseId a)))
        (vcomp (associator (looseId b) r (looseId a))
          (vcomp (hcomp (cellId (looseId b))
              (vcomp (hcomp (cellId r) F.unit) adj.counit
                (Category.id_comp _) (Category.comp_id _)))
            (rightUnitor (looseId b)) (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hL :
      vcomp (hcomp adj.unit (cellId (looseId a)))
          (hcomp (hcomp F.counit (cellId r)) (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp (vcomp adj.unit (hcomp F.counit (cellId r))
            (Category.id_comp _) (Category.id_comp _)) (cellId (looseId a)) := by
    rw [← hcomp_vcomp_cellId]
  have hR :
      vcomp (hcomp (cellId (looseId b)) (hcomp (cellId r) F.unit))
          (vcomp (hcomp (cellId (looseId b)) adj.counit) (rightUnitor (looseId b))
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp (cellId (looseId b))
            (vcomp (hcomp (cellId r) F.unit) adj.counit
              (Category.id_comp _) (Category.comp_id _)))
          (rightUnitor (looseId b)) (Category.id_comp _) (Category.comp_id _) := by
    rw [← vcomp_vcomp_globular, ← hcomp_cellId_vcomp]
  rw [toConjoint_unit_vcomp_counit_mid_aux, ← globular_vcomp_vcomp, hL, hR]

private theorem toConjoint_unit_vcomp_counit_top_bot {a b : D} {f : a ⟶ b} {r : Loose b a}
    (U : Cell (looseId a) (looseId b ⊙ r) f (𝟙 a))
    (C : Cell (r ⊙ looseId a) (looseId b) (𝟙 b) f) :
    vcomp (leftUnitorInv (looseId a))
        (vcomp (hcomp U (cellId (looseId a)))
          (vcomp (associator (looseId b) r (looseId a))
            (vcomp (hcomp (cellId (looseId b)) C) (rightUnitor (looseId b))
              (Category.id_comp _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp U
        (vcomp (leftUnitor r) (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hu :
      vcomp (rightUnitorInv (looseId a)) (hcomp U (cellId (looseId a)))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp U (rightUnitorInv (looseId b ⊙ r)) (Category.comp_id _) (Category.comp_id _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.rightUnitorInv_naturality U).symm
  have hc :
      vcomp (hcomp (cellId (looseId b)) (vcomp (rightUnitorInv r) C
          (Category.id_comp _) (Category.id_comp _))) (leftUnitor (looseId b))
          (Category.id_comp _) (Category.comp_id _) =
        vcomp (leftUnitor r) (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.leftUnitor_naturality
        (vcomp (rightUnitorInv r) C (Category.id_comp _) (Category.id_comp _))
  rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← leftUnitor_looseId_eq_rightUnitor_looseId,
    ← globular_vcomp_vcomp, hu, vcomp_globular_vcomp]
  congr 1
  rw [← globular_vcomp_vcomp, PseudoDoubleCategory.rightUnitorInv_vcomp_associator,
    ← globular_vcomp_vcomp,
    ← hcomp_cellId_vcomp (looseId b) (rightUnitorInv r) C (Category.id_comp _), hc]

private theorem toConjoint_unit_vcomp_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
        (vcomp adj.unit
          (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp
          (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp _) (Category.id_comp _))
          adj.counit (Category.comp_id _) (Category.comp_id _))
        (Category.comp_id f) (Category.id_comp f) =
      unitCell f := by
  have hf1 :
      vcomp F.unit (leftUnitorInv F.loose) (Category.id_comp _) (Category.comp_id _) =
        vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
          (Category.id_comp _) (Category.id_comp _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      PseudoDoubleCategory.leftUnitorInv_naturality F.unit
  have hf2 :
      vcomp (rightUnitor F.loose) F.counit (Category.id_comp _) (Category.comp_id _) =
        vcomp (hcomp F.counit (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.rightUnitor_naturality F.counit).symm
  have hbicat :
      vcomp (leftUnitorInv F.loose)
          (vcomp (hcomp adj.unit (cellId F.loose))
            (vcomp (associator F.loose r F.loose)
              (vcomp (hcomp (cellId F.loose) adj.counit)
                (rightUnitor F.loose) (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
        cellId F.loose := by
    simpa only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv,
      LooseBicat.rightUnitor_hom, LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
      LooseBicat.whiskerRight_def, Globular.id_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, ← Globular.comp_def, Globular.comp_assoc] using
      adj.left_triangle_eq_id
  have h0 : unitCell f =
      vcomp (vcomp F.unit (cellId F.loose) (Category.comp_id _) (Category.comp_id _))
        F.counit (Category.id_comp _) (Category.comp_id _) := by
    rw [PseudoDoubleCategory.vcomp_id, F.unit_vcomp_counit]
  rw [h0, ← hbicat]
  simp only [globular_vcomp_vcomp, vcomp_globular_vcomp]
  rw [hf2, ← vcomp_globular_vcomp F.unit (leftUnitorInv F.loose), hf1,
    globular_vcomp_vcomp (leftUnitorInv (looseId a)),
    toConjoint_unit_vcomp_counit_mid F adj, toConjoint_unit_vcomp_counit_top_bot]
  simp only [globular_vcomp_vcomp]

private theorem hcomp_rightUnitorInv_vcomp_cellId_comp {a b c : D} (m : Loose a b) (n : Loose b c)
    {q : Loose a c} (γ : Globular (m ⊙ n) q) :
    Globular.comp (hcomp (rightUnitorInv m) (cellId n))
      (Globular.comp (hcomp (rightUnitor m) (cellId n)) γ) = γ := by
  have h0 : vcomp (hcomp (rightUnitorInv m) (cellId n))
      (hcomp (rightUnitor m) (cellId n)) (Category.id_comp _) (Category.id_comp _) =
    cellId (m ⊙ n) := by
    rw [← hcomp_vcomp_cellId, PseudoDoubleCategory.rightUnitorInv_vcomp,
      PseudoDoubleCategory.hcomp_cellId]
  simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
    congrArg (Globular.comp · γ) h0

private theorem toConjoint_hcomp_counit_unit_mid {a b : D} {f : a ⟶ b} (F : Companion f)
    (r : Loose b a) {q : Loose b a} (γ : Globular ((r ⊙ F.loose) ⊙ (looseId b ⊙ r)) q) :
    Globular.comp (associator r (looseId a) (F.loose ⊙ r))
        (Globular.comp (hcomp (cellId r) (associatorInv (looseId a) F.loose r))
          (Globular.comp (hcomp (cellId r) (hcomp (hcomp F.unit F.counit) (cellId r)))
            (Globular.comp (hcomp (cellId r) (associator F.loose (looseId b) r))
              (Globular.comp (associatorInv r F.loose (looseId b ⊙ r)) γ)))) =
      Globular.comp (hcomp (rightUnitor r) (cellId (F.loose ⊙ r)))
        (Globular.comp (associatorInv r F.loose r)
          (Globular.comp (hcomp (cellId (r ⊙ F.loose)) (leftUnitorInv r)) γ)) := by
  have hli : associatorInv (looseId a) F.loose r = vcomp (leftUnitor (F.loose ⊙ r))
      (hcomp (leftUnitorInv F.loose) (cellId r)) (Category.id_comp _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv, ← globular_vcomp_vcomp,
      PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]
  have hlu {q' : Loose b a} (δ : Globular (r ⊙ (F.loose ⊙ r)) q') :
      Globular.comp (hcomp (cellId r) (hcomp (leftUnitorInv F.loose) (cellId r)))
        (Globular.comp (hcomp (cellId r) (hcomp (leftUnitor F.loose) (cellId r))) δ) = δ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · δ) (by
        rw [← hcomp_cellId_vcomp, ← hcomp_vcomp_cellId, PseudoDoubleCategory.leftUnitorInv_vcomp,
          PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.hcomp_cellId] :
        vcomp (hcomp (cellId r) (hcomp (leftUnitorInv F.loose) (cellId r)))
          (hcomp (cellId r) (hcomp (leftUnitor F.loose) (cellId r)))
          (Category.id_comp _) (Category.id_comp _) = cellId (r ⊙ (F.loose ⊙ r)))
  have hass {q' : Loose b a} (δ : Globular (r ⊙ (F.loose ⊙ (looseId b ⊙ r))) q') :
      Globular.comp (hcomp (cellId r) (associatorInv F.loose (looseId b) r))
        (Globular.comp (hcomp (cellId r) (associator F.loose (looseId b) r)) δ) = δ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · δ) (by
        rw [← hcomp_cellId_vcomp, PseudoDoubleCategory.associatorInv_vcomp,
          PseudoDoubleCategory.hcomp_cellId] :
        vcomp (hcomp (cellId r) (associatorInv F.loose (looseId b) r))
          (hcomp (cellId r) (associator F.loose (looseId b) r))
          (Category.id_comp _) (Category.id_comp _) = cellId (r ⊙ (F.loose ⊙ (looseId b ⊙ r))))
  have htri {q' : Loose b a} (δ : Globular (r ⊙ (F.loose ⊙ r)) q') :
      Globular.comp (associator r (looseId a) (F.loose ⊙ r))
        (Globular.comp (hcomp (cellId r) (leftUnitor (F.loose ⊙ r))) δ) =
      Globular.comp (hcomp (rightUnitor r) (cellId (F.loose ⊙ r))) δ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using
      congrArg (Globular.comp · δ) (PseudoDoubleCategory.triangle r (F.loose ⊙ r))
  have hnat :
      Globular.comp (hcomp (cellId r) (hcomp (cellId F.loose) (leftUnitorInv r)))
        (Globular.comp (associatorInv r F.loose (looseId b ⊙ r)) γ) =
      Globular.comp (associatorInv r F.loose r)
        (Globular.comp (hcomp (cellId (r ⊙ F.loose)) (leftUnitorInv r)) γ) := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using
      congrArg (Globular.comp · γ) (by
        rw [← PseudoDoubleCategory.hcomp_cellId r F.loose]
        exact PseudoDoubleCategory.associatorInv_naturality
          (cellId r) (cellId F.loose) (leftUnitorInv r) :
        vcomp (hcomp (cellId r) (hcomp (cellId F.loose) (leftUnitorInv r)))
          (associatorInv r F.loose (looseId b ⊙ r)) (Category.id_comp _) (Category.id_comp _) =
        vcomp (associatorInv r F.loose r) (hcomp (cellId (r ⊙ F.loose)) (leftUnitorInv r))
          (Category.id_comp _) (Category.id_comp _))
  rw [F.hcomp_unit_counit, hli, hcomp_vcomp_cellId,
    ← PseudoDoubleCategory.triangle_assoc_comp_left_inv F.loose r]
  simp only [hcomp_cellId_vcomp]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  rw [hlu, hass, htri, hnat]

private theorem toConjoint_hcomp_counit_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
        (vcomp (rightUnitorInv r)
          (hcomp
            (vcomp
              (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
                (Category.id_comp _) (Category.id_comp _))
              adj.counit (Category.comp_id _) (Category.comp_id _))
            (vcomp adj.unit
              (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
                (Category.comp_id _) (Category.comp_id _))
              (Category.id_comp _) (Category.id_comp _)))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor r) (Category.id_comp _) (Category.id_comp _) =
      cellId r := by
  rw [globular_vcomp_vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) adj.counit,
    PseudoDoubleCategory.interchange (rightUnitorInv r) _ adj.unit _ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.interchange (hcomp (cellId r) F.unit) adj.counit
      (hcomp F.counit (cellId r)) (leftUnitor r) (Category.comp_id _) (Category.comp_id f)
      (Category.comp_id _),
    hcomp_hcomp_cellId_mid r r F.unit F.counit,
    hcomp_eq_vcomp_right (m₂ := r ⊙ looseId a) (n₁ := looseId a) (rightUnitorInv r) adj.unit,
    hcomp_eq_vcomp_right (m₂ := looseId b) (n₁ := looseId b ⊙ r) adj.counit (leftUnitor r)]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  rw [toConjoint_hcomp_counit_unit_mid]
  have hsw1 {q : Loose b a} (γ : Globular (r ⊙ (F.loose ⊙ r)) q) :
      Globular.comp (hcomp (cellId (r ⊙ looseId a)) adj.unit)
        (Globular.comp (hcomp (rightUnitor r) (cellId (F.loose ⊙ r))) γ) =
      Globular.comp (hcomp (rightUnitor r) (cellId (looseId a)))
        (Globular.comp (hcomp (cellId r) adj.unit) γ) := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using congrArg (Globular.comp · γ)
      (vcomp_hcomp_cellId_swap (n₁ := looseId a) (n₂ := F.loose ⊙ r) (rightUnitor r) adj.unit)
  have hsw2 {q : Loose b a} (γ : Globular (looseId b ⊙ (looseId b ⊙ r)) q) :
      Globular.comp (hcomp (cellId (r ⊙ F.loose)) (leftUnitorInv r))
        (Globular.comp (hcomp adj.counit (cellId (looseId b ⊙ r))) γ) =
      Globular.comp (hcomp adj.counit (cellId r))
        (Globular.comp (hcomp (cellId (looseId b)) (leftUnitorInv r)) γ) := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using congrArg (Globular.comp · γ)
      (vcomp_hcomp_cellId_swap (m₁ := r ⊙ F.loose) (m₂ := looseId b) adj.counit (leftUnitorInv r))
  have hlu {q : Loose b a} (γ : Globular (looseId b ⊙ r) q) :
      Globular.comp (hcomp (cellId (looseId b)) (leftUnitorInv r))
        (Globular.comp (hcomp (cellId (looseId b)) (leftUnitor r)) γ) = γ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · γ) (by
        rw [← hcomp_cellId_vcomp, PseudoDoubleCategory.leftUnitorInv_vcomp,
          PseudoDoubleCategory.hcomp_cellId] :
        vcomp (hcomp (cellId (looseId b)) (leftUnitorInv r))
          (hcomp (cellId (looseId b)) (leftUnitor r))
          (Category.id_comp _) (Category.id_comp _) = cellId (looseId b ⊙ r))
  rw [hsw1, hcomp_rightUnitorInv_vcomp_cellId_comp, hsw2, hlu]
  simpa only [LooseBicat.hom_id_def, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
    LooseBicat.rightUnitor_inv, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.id_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, ← Globular.comp_def, Globular.comp_assoc] using
    adj.right_triangle_eq_id

/-- Construct a conjoint of `f` from a companion `F : Companion f` and a right adjoint `r` of
`F.loose` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `toConjoint_loose = r` definitionally in dependent types.
@[expose] def toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  unit := vcomp adj.unit
    (vcomp (hcomp F.counit (cellId r)) (leftUnitor r) (Category.comp_id _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp
    (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
    adj.counit (Category.comp_id _) (Category.comp_id _)
  unit_vcomp_counit := by exact toConjoint_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact toConjoint_hcomp_counit_unit F adj

@[simp]
theorem toConjoint_loose {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).loose = r := (rfl)

@[simp]
theorem toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).unit = vcomp adj.unit
      (vcomp (hcomp F.counit (cellId r)) (leftUnitor r) (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.toConjoint adj).counit = vcomp
      (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := (rfl)

/-- Constructing a conjoint from `F.adjunction G` recovers `G`. -/
@[simp]
theorem toConjoint_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    F.toConjoint (F.adjunction G) = G := by
  refine Conjoint.ext_of_unit (hl := rfl) (heq_of_eq ?_)
  rw [toConjoint_unit, adjunction_unit]
  have hnat :
      vcomp (leftUnitorInv (looseId a)) (hcomp (unitCell f) G.unit)
          (Category.id_comp _) (Category.id_comp _) =
        vcomp G.unit (leftUnitorInv G.loose) (Category.comp_id _) (Category.comp_id _) := by
    simpa only [PseudoDoubleCategory.unitCell_id] using
      (PseudoDoubleCategory.leftUnitorInv_naturality G.unit).symm
  have hmid :
      vcomp (hcomp F.unit G.unit)
          (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (hcomp (unitCell f) G.unit) (leftUnitor G.loose)
          (Category.comp_id _) (Category.comp_id _) := by
    rw [← vcomp_vcomp_globular,
      ← PseudoDoubleCategory.interchange F.unit F.counit G.unit (cellId G.loose)
        (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
      F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id]
  rw [globular_vcomp_vcomp, hmid, ← globular_vcomp_vcomp, hnat, vcomp_vcomp_globular,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem adjunction_toConjoint_unit_split {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp F.unit (vcomp adj.unit (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _)) (Category.id_comp _) (Category.id_comp _)) =
      vcomp (hcomp (cellId (looseId a)) adj.unit)
        (vcomp (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))
          (Category.comp_id _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hbot_mid :
      hcomp F.unit (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id _) (Category.comp_id _)) =
        vcomp (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r))
          (Category.comp_id _) (Category.id_comp _) := by
    rw [← PseudoDoubleCategory.interchange F.unit (cellId F.loose)
        (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
      PseudoDoubleCategory.vcomp_id]
  rw [← hbot_mid,
    ← PseudoDoubleCategory.interchange (cellId (looseId a)) F.unit adj.unit
      (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
        (Category.comp_id _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

private theorem adjunction_toConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).unit = adj.unit := by
  have hnat :
      vcomp (leftUnitorInv (looseId a)) (hcomp (cellId (looseId a)) adj.unit)
          (Category.id_comp _) (Category.id_comp _) =
        vcomp adj.unit (leftUnitorInv (F.loose ⊙ r))
          (Category.id_comp _) (Category.id_comp _) :=
    have h0 := (PseudoDoubleCategory.leftUnitorInv_naturality adj.unit).symm
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [adjunction_unit]
  dsimp only [toConjoint]
  rw [adjunction_toConjoint_unit_split F adj, ← globular_vcomp_vcomp, hnat,
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r), F.hcomp_unit_counit,
    hcomp_vcomp_cellId]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  have hlu_ass {q : Loose a a} (γ : Globular ((looseId a ⊙ F.loose) ⊙ r) q) :
      Globular.comp (leftUnitorInv (F.loose ⊙ r))
        (Globular.comp (associatorInv (looseId a) F.loose r) γ) =
      Globular.comp (hcomp (leftUnitorInv F.loose) (cellId r)) γ := by
    have h0 := PseudoDoubleCategory.leftUnitorInv_vcomp_associatorInv F.loose r
    simp only [← Globular.comp_def] at h0
    simpa only [Globular.comp_assoc] using congrArg (Globular.comp · γ) h0
  have hlu_id {q : Loose a a} (γ : Globular (F.loose ⊙ r) q) :
      Globular.comp (hcomp (leftUnitorInv F.loose) (cellId r))
        (Globular.comp (hcomp (leftUnitor F.loose) (cellId r)) γ) = γ := by
    have h0 : vcomp (hcomp (leftUnitorInv F.loose) (cellId r))
        (hcomp (leftUnitor F.loose) (cellId r)) (Category.id_comp _) (Category.id_comp _) =
      cellId (F.loose ⊙ r) := by
      rw [← hcomp_vcomp_cellId, PseudoDoubleCategory.leftUnitorInv_vcomp,
        PseudoDoubleCategory.hcomp_cellId]
    simp only [← Globular.comp_def] at h0
    simpa only [Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · γ) h0
  have htri :
      Globular.comp (associator F.loose (looseId b) r) (hcomp (cellId F.loose) (leftUnitor r)) =
      hcomp (rightUnitor F.loose) (cellId r) := by
    simpa only [← Globular.comp_def] using PseudoDoubleCategory.triangle F.loose r
  rw [hlu_ass, hlu_id, htri, Globular.comp_def (hcomp (rightUnitorInv F.loose) (cellId r)),
    ← hcomp_vcomp_cellId, PseudoDoubleCategory.rightUnitorInv_vcomp,
    PseudoDoubleCategory.hcomp_cellId, ← Globular.id_def]
  exact Globular.comp_id adj.unit

private theorem adjunction_toConjoint_counit_split {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _)) adj.counit
        (Category.comp_id _) (Category.comp_id _)) F.counit =
      vcomp
        (vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
          (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.comp_id _))
        (hcomp adj.counit (cellId (looseId b))) (Category.id_comp _) (Category.comp_id _) := by
  have htop_mid :
      hcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp _) (Category.id_comp _)) F.counit =
        vcomp (hcomp (rightUnitorInv r) (cellId F.loose))
          (hcomp (hcomp (cellId r) F.unit) F.counit) (Category.id_comp _) (Category.comp_id _) := by
    rw [← PseudoDoubleCategory.interchange (rightUnitorInv r) (hcomp (cellId r) F.unit)
        (cellId F.loose) F.counit (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.id_vcomp]
  rw [← htop_mid,
    ← PseudoDoubleCategory.interchange
      (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit) (Category.id_comp _) (Category.id_comp _))
      adj.counit F.counit (cellId (looseId b))
      (Category.id_comp _) (Category.comp_id _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id]

private theorem adjunction_toConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (F.toConjoint adj)).counit = adj.counit := by
  have hnat :
      vcomp (hcomp adj.counit (cellId (looseId b))) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (rightUnitor (r ⊙ F.loose)) adj.counit
          (Category.id_comp _) (Category.id_comp _) :=
    have h0 := PseudoDoubleCategory.rightUnitor_naturality adj.counit
    by rw [PseudoDoubleCategory.unitCell_id] at h0; exact h0
  rw [adjunction_counit]
  dsimp only [toConjoint]
  rw [adjunction_toConjoint_counit_split F adj, leftUnitor_looseId_eq_rightUnitor_looseId,
    vcomp_vcomp_globular, hnat,
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit, F.hcomp_unit_counit,
    hcomp_cellId_vcomp]
  simp only [← Globular.comp_def, Globular.comp_assoc]
  have htri {q : Loose b b} (γ : Globular (r ⊙ F.loose) q) :
      Globular.comp (associator r (looseId a) F.loose)
        (Globular.comp (hcomp (cellId r) (leftUnitor F.loose)) γ) =
      Globular.comp (hcomp (rightUnitor r) (cellId F.loose)) γ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using
      congrArg (Globular.comp · γ) (PseudoDoubleCategory.triangle r F.loose)
  have hru_ass {q : Loose b b} (γ : Globular (r ⊙ (F.loose ⊙ looseId b)) q) :
      Globular.comp (hcomp (cellId r) (rightUnitorInv F.loose)) γ =
      Globular.comp (rightUnitorInv (r ⊙ F.loose))
        (Globular.comp (associator r F.loose (looseId b)) γ) := by
    simpa only [← Globular.comp_def, Globular.comp_assoc] using
      congrArg (Globular.comp · γ)
        (PseudoDoubleCategory.rightUnitorInv_vcomp_associator r F.loose).symm
  have hass {q : Loose b b} (γ : Globular ((r ⊙ F.loose) ⊙ looseId b) q) :
      Globular.comp (associator r F.loose (looseId b))
        (Globular.comp (associatorInv r F.loose (looseId b)) γ) = γ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · γ) (PseudoDoubleCategory.associator_vcomp_inv r F.loose (looseId b))
  have hru_c {q : Loose b b} (γ : Globular (r ⊙ F.loose) q) :
      Globular.comp (rightUnitorInv (r ⊙ F.loose))
        (Globular.comp (rightUnitor (r ⊙ F.loose)) γ) = γ := by
    simpa only [← Globular.comp_def, Globular.comp_assoc, ← Globular.id_def, Globular.id_comp] using
      congrArg (Globular.comp · γ) (PseudoDoubleCategory.rightUnitorInv_vcomp (r ⊙ F.loose))
  rw [htri, hcomp_rightUnitorInv_vcomp_cellId_comp, hru_ass, hass, hru_c]

/-- Forming the companion–conjoint adjunction for `F.toConjoint adj` recovers `adj`. -/
@[simp]
theorem adjunction_toConjoint {a b : D} {f : a ⟶ b} (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (F.toConjoint adj) = adj := by
  ext
  · exact adjunction_toConjoint_unit F adj
  · exact adjunction_toConjoint_counit F adj

end Companion

end

end TauCeti
