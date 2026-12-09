/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.ToConjoint
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Opposite

/-!
# Companion from a left adjoint of a conjoint

Conversely to `TauCeti.Companion.adjunction`, any left adjoint `l` of a conjoint `G : Conjoint f`
in `LooseBicat D` carries the structure of a companion of `f` (`Conjoint.toCompanion`), and this
construction is mutually inverse to `Companion.adjunction`.

Both `Conjoint.toCompanion` and its round-trip identities are obtained by loose-opposite duality
(`TauCeti.LooseOp` and `TauCeti.LooseOp.looseBicatOfOp`) from `TauCeti.Companion.toConjoint`.

## Main declarations

* `TauCeti.Conjoint.toCompanion`: constructs a companion of `f` from a left adjoint to `G.loose`
  in `LooseBicat D`.
* `TauCeti.Conjoint.toCompanion_adjunction` and `TauCeti.Conjoint.adjunction_toCompanion`:
  round-trip identities between `Companion.adjunction` and `Conjoint.toCompanion`.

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

namespace Conjoint

-- Open PR #56319 (in bors-staging) introduces the public LooseOp companion/conjoint equivalence
-- in Equipment/Companion/Opposite.lean; we inline the 5-line struct conversion here to avoid
-- duplicating that PR.

private def lopAdjunction {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
      (LooseOp.lopLoose r) (LooseOp.lopLoose l) :=
  LooseOp.looseBicatOfOp.mapAdjunction adj.op

private theorem unlop_lopAdjunction_unit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (lopAdjunction adj).unit.unlop = adj.unit := by
  simp only [lopAdjunction, LooseOp.looseBicatOfOp_mapAdjunction_unit,
    Bicategory.Adjunction.op_unit, Bicategory.Opposite.unop2_op2]
  -- `Cell.unlop (Cell.lop x)` reduces definitionally to `x`.
  rfl

private theorem unlop_lopAdjunction_counit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (lopAdjunction adj).counit.unlop = adj.counit := by
  simp only [lopAdjunction, LooseOp.looseBicatOfOp_mapAdjunction_counit,
    Bicategory.Adjunction.op_counit, Bicategory.Opposite.unop2_op2]
  -- `Cell.unlop (Cell.lop x)` reduces definitionally to `x`.
  rfl

private abbrev lopCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Companion (LooseOp.lopHom f) where
  loose := LooseOp.lopLoose G.loose
  counit := LooseOp.Cell.lop G.counit
  unit := LooseOp.Cell.lop G.unit
  unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
    LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor

private abbrev lopConjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Conjoint (LooseOp.lopHom f) where
  loose := LooseOp.lopLoose F.loose
  counit := LooseOp.Cell.lop F.counit
  unit := LooseOp.Cell.lop F.unit
  unit_vcomp_counit := LooseOp.cell_ext F.unit_vcomp_counit
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :=
    LooseOp.cell_ext F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor

private abbrev unlopConjoint {a b : D} {f : a ⟶ b} (H : Conjoint (LooseOp.lopHom f)) :
    Companion f where
  loose := H.loose.unlop
  counit := H.counit.unlop
  unit := H.unit.unlop
  unit_vcomp_counit := congrArg LooseOp.Cell.unlop H.unit_vcomp_counit
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
    congrArg LooseOp.Cell.unlop H.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor

@[simp]
private theorem unlopConjoint_unit {a b : D} {f : a ⟶ b} (H : Conjoint (LooseOp.lopHom f)) :
    (unlopConjoint H).unit = H.unit.unlop := (rfl)

@[simp]
private theorem unlopConjoint_counit {a b : D} {f : a ⟶ b} (H : Conjoint (LooseOp.lopHom f)) :
    (unlopConjoint H).counit = H.counit.unlop := (rfl)

private theorem lopConjoint_unlopConjoint {a b : D} {f : a ⟶ b}
    (H : Conjoint (LooseOp.lopHom f)) : lopConjoint (unlopConjoint H) = H := by
  cases H
  rfl

private theorem unlopConjoint_lopConjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    unlopConjoint (lopConjoint F) = F := by
  cases F
  rfl

private def dualToCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f :=
  unlopConjoint ((lopCompanion G).toConjoint (lopAdjunction adj))

private theorem dualToCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (dualToCompanion G adj).unit = vcomp adj.unit
      (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := by
  simp only [dualToCompanion, unlopConjoint_unit, Companion.toConjoint_unit,
    LooseOp.unlop_vcomp, LooseOp.unlop_leftUnitor, LooseOp.unlop_hcomp, LooseOp.unlop_cellId,
    unlop_lopAdjunction_unit]
  -- `(LooseOp.lopLoose l).unlop` is definitionally `l`.
  rfl

private theorem dualToCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (dualToCompanion G adj).counit = vcomp
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := by
  simp only [dualToCompanion, unlopConjoint_counit, Companion.toConjoint_counit,
    LooseOp.unlop_vcomp, LooseOp.unlop_rightUnitorInv, LooseOp.unlop_hcomp, LooseOp.unlop_cellId,
    unlop_lopAdjunction_counit]
  -- `(LooseOp.lopLoose l).unlop` is definitionally `l`.
  rfl

private theorem adjunction_looseOp {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (lopCompanion G).adjunction (lopConjoint F) = lopAdjunction (F.adjunction G) := by
  ext
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_unit, lopAdjunction, LooseOp.looseBicatOfOp_mapAdjunction_unit,
      Bicategory.Adjunction.op_unit, Bicategory.Opposite.unop2_op2,
      LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv]
    rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
    -- `(looseId (LooseOp.lop a)).unlop` is definitionally `looseId a`.
    rfl
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_counit, lopAdjunction,
      LooseOp.looseBicatOfOp_mapAdjunction_counit, Bicategory.Adjunction.op_counit,
      Bicategory.Opposite.unop2_op2, LooseOp.unlop_vcomp, LooseOp.unlop_hcomp,
      LooseOp.unlop_leftUnitor]
    rw [leftUnitor_looseId_eq_rightUnitor_looseId]
    -- `(looseId (LooseOp.lop b)).unlop` is definitionally `looseId b`.
    rfl

/-- Construct a companion of `f` from a conjoint `G : Conjoint f` and a left adjoint `l` of
`G.loose` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `toCompanion_loose = l` definitionally in dependent types.
@[expose] def toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f where
  loose := l
  unit := vcomp adj.unit
    (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _)
  counit := vcomp
    (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
    adj.counit (Category.comp_id _) (Category.comp_id _)
  unit_vcomp_counit := by
    rw [← dualToCompanion_unit, ← dualToCompanion_counit]
    exact (dualToCompanion G adj).unit_vcomp_counit
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
    rw [← dualToCompanion_unit, ← dualToCompanion_counit]
    exact (dualToCompanion G adj).leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor

@[simp]
theorem toCompanion_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).loose = l := (rfl)

@[simp]
theorem toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).unit = vcomp adj.unit
      (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := (rfl)

@[simp]
theorem toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).counit = vcomp
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := (rfl)

private theorem toCompanion_eq_dualToCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    G.toCompanion adj = dualToCompanion G adj :=
  Companion.ext_of_unit (hl := rfl) (heq_of_eq (dualToCompanion_unit G adj).symm)

/-- Constructing a companion from `F.adjunction G` recovers `F`. -/
@[simp]
theorem toCompanion_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    G.toCompanion (F.adjunction G) = F := by
  rw [toCompanion_eq_dualToCompanion, dualToCompanion, ← adjunction_looseOp F G,
    Companion.toConjoint_adjunction]
  exact unlopConjoint_lopConjoint F

/-- Forming the companion–conjoint adjunction for `G.toCompanion adj` recovers `adj`. -/
@[simp]
theorem adjunction_toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).adjunction G = adj := by
  have hround := Companion.adjunction_toConjoint (lopCompanion G) (lopAdjunction adj)
  have hdual := adjunction_looseOp (G.toCompanion adj) G
  have heq : (lopCompanion G).toConjoint (lopAdjunction adj) =
      lopConjoint (G.toCompanion adj) := by
    rw [toCompanion_eq_dualToCompanion, dualToCompanion, lopConjoint_unlopConjoint]
  have h_unit : ∀ {H₁ H₂ : Conjoint (LooseOp.lopHom f)}, H₁ = H₂ →
      HEq ((lopCompanion G).adjunction H₁).unit.unlop
        ((lopCompanion G).adjunction H₂).unit.unlop := by
    rintro H₁ _ rfl
    rfl
  have h_counit : ∀ {H₁ H₂ : Conjoint (LooseOp.lopHom f)}, H₁ = H₂ →
      HEq ((lopCompanion G).adjunction H₁).counit.unlop
        ((lopCompanion G).adjunction H₂).counit.unlop := by
    rintro H₁ _ rfl
    rfl
  ext
  · have hu₁ := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
        (lopCompanion G).loose (LooseOp.lopLoose l)) =>
      A.unit.unlop) hdual
    have hu₃ := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
        (lopCompanion G).loose (LooseOp.lopLoose l)) =>
      A.unit.unlop) hround
    rw [unlop_lopAdjunction_unit] at hu₁ hu₃
    exact eq_of_heq ((heq_of_eq hu₁).symm.trans ((h_unit heq.symm).trans (heq_of_eq hu₃)))
  · have hc₁ := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
        (lopCompanion G).loose (LooseOp.lopLoose l)) =>
      A.counit.unlop) hdual
    have hc₃ := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
        (lopCompanion G).loose (LooseOp.lopLoose l)) =>
      A.counit.unlop) hround
    rw [unlop_lopAdjunction_counit] at hc₁ hc₃
    exact eq_of_heq ((heq_of_eq hc₁).symm.trans ((h_counit heq.symm).trans (heq_of_eq hc₃)))

end Conjoint

end

end TauCeti
