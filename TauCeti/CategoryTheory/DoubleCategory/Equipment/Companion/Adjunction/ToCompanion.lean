/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.ToConjoint
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Opposite
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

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

private theorem mapAdjunction_op_unit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (LooseOp.looseBicatOfOp.mapAdjunction adj.op).unit = LooseOp.Cell.lop adj.unit := by
  have h := LooseOp.looseBicatOfOp.mapAdjunction_unit_heq adj.op
  simp only [LooseOp.looseBicatOfOp_map₂, Bicategory.Adjunction.op_unit,
    Bicategory.Opposite.unop2_op2] at h
  exact eq_of_heq h

private theorem mapAdjunction_op_counit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (LooseOp.looseBicatOfOp.mapAdjunction adj.op).counit = LooseOp.Cell.lop adj.counit := by
  have h := LooseOp.looseBicatOfOp.mapAdjunction_counit_heq adj.op
  simp only [LooseOp.looseBicatOfOp_map₂, Bicategory.Adjunction.op_counit,
    Bicategory.Opposite.unop2_op2] at h
  exact eq_of_heq h

private theorem adjunction_looseOp {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    let G' : Companion (LooseOp.lopHom f) :=
      { loose := LooseOp.lopLoose G.loose
        counit := LooseOp.Cell.lop G.counit
        unit := LooseOp.Cell.lop G.unit
        unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
        leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
          LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
    let F' : Conjoint (LooseOp.lopHom f) :=
      { loose := LooseOp.lopLoose F.loose
        counit := LooseOp.Cell.lop F.counit
        unit := LooseOp.Cell.lop F.unit
        unit_vcomp_counit := LooseOp.cell_ext F.unit_vcomp_counit
        rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :=
          LooseOp.cell_ext F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor }
    G'.adjunction F' =
      (LooseOp.looseBicatOfOp.mapAdjunction (F.adjunction G).op :
        Bicategory.Adjunction (B := LooseBicat (LooseOp D))
          (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose F'.loose) := by
  ext
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_unit, mapAdjunction_op_unit, LooseOp.unlop_vcomp,
      LooseOp.unlop_hcomp]
    change vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _ _ =
      vcomp (leftUnitorInv (looseId a)) (hcomp F.unit G.unit) _ _
    rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_counit, mapAdjunction_op_counit, LooseOp.unlop_vcomp,
      LooseOp.unlop_hcomp]
    change vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b)) _ _ =
      vcomp (hcomp G.counit F.counit) (leftUnitor (looseId b)) _ _
    rw [leftUnitor_looseId_eq_rightUnitor_looseId]

/-- Construct a companion of `f` from a conjoint `G : Conjoint f` and a left adjoint `l` of
`G.loose` in `LooseBicat D`. -/
-- Body exposed so consumers can compute `toCompanion_loose = l` definitionally in dependent types.
@[expose] def toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f :=
  let G' : Companion (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  let adj' : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l) :=
    LooseOp.looseBicatOfOp.mapAdjunction adj.op
  let H : Conjoint (LooseOp.lopHom f) := G'.toConjoint adj'
  { loose := H.loose.unlop
    counit := H.counit.unlop
    unit := H.unit.unlop
    unit_vcomp_counit := congrArg LooseOp.Cell.unlop H.unit_vcomp_counit
    leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
      congrArg LooseOp.Cell.unlop H.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }

@[simp]
theorem toCompanion_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).loose = l := (rfl)

@[simp]
theorem toCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).unit = vcomp adj.unit
      (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
      (Category.id_comp _) (Category.id_comp _) := by
  let G' : Companion (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  let adj' : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l) :=
    LooseOp.looseBicatOfOp.mapAdjunction adj.op
  change (G'.toConjoint adj').unit.unlop = _
  rw [Companion.toConjoint_unit]
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_leftUnitor, LooseOp.unlop_hcomp,
    LooseOp.unlop_cellId]
  change vcomp adj'.unit.unlop
    (vcomp (hcomp (cellId l) G.counit) (rightUnitor l) (Category.id_comp _) (Category.comp_id _))
    (Category.id_comp _) (Category.id_comp _) = _
  rw [show adj'.unit.unlop = adj.unit from
    congrArg LooseOp.Cell.unlop (mapAdjunction_op_unit adj)]
  rfl

@[simp]
theorem toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).counit = vcomp
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.id_comp _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := by
  let G' : Companion (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  let adj' : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l) :=
    LooseOp.looseBicatOfOp.mapAdjunction adj.op
  change (G'.toConjoint adj').counit.unlop = _
  rw [Companion.toConjoint_counit]
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_rightUnitorInv, LooseOp.unlop_hcomp,
    LooseOp.unlop_cellId]
  change vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
    (Category.id_comp _) (Category.id_comp _)) adj'.counit.unlop _ _ = _
  rw [show adj'.counit.unlop = adj.counit from
    congrArg LooseOp.Cell.unlop (mapAdjunction_op_counit adj)]
  rfl

/-- Constructing a companion from `F.adjunction G` recovers `F`. -/
@[simp]
theorem toCompanion_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    G.toCompanion (F.adjunction G) = F := by
  let G' : Companion (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  let F' : Conjoint (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose F.loose
      counit := LooseOp.Cell.lop F.counit
      unit := LooseOp.Cell.lop F.unit
      unit_vcomp_counit := LooseOp.cell_ext F.unit_vcomp_counit
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :=
        LooseOp.cell_ext F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor }
  have h1 := Companion.toConjoint_adjunction G' F'
  rw [adjunction_looseOp F G] at h1
  have h2 := congrArg (fun (H : Conjoint (LooseOp.lopHom f)) =>
    ({ loose := H.loose.unlop
       counit := H.counit.unlop
       unit := H.unit.unlop
       unit_vcomp_counit := congrArg LooseOp.Cell.unlop H.unit_vcomp_counit
       leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
         congrArg LooseOp.Cell.unlop H.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor } :
      Companion f)) h1
  exact h2.trans (by cases F; rfl)

/-- Forming the companion–conjoint adjunction for `G.toCompanion adj` recovers `adj`. -/
@[simp]
theorem adjunction_toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).adjunction G = adj := by
  let G' : Companion (LooseOp.lopHom f) :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  let adj' : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l) :=
    LooseOp.looseBicatOfOp.mapAdjunction adj.op
  have hround : G'.adjunction (G'.toConjoint adj') = adj' :=
    Companion.adjunction_toConjoint G' adj'
  have hdual := adjunction_looseOp (G.toCompanion adj) G
  change G'.adjunction (G'.toConjoint adj') =
    (LooseOp.looseBicatOfOp.mapAdjunction ((G.toCompanion adj).adjunction G).op :
      Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l)) at hdual
  have h := hdual.symm.trans hround
  ext
  · have hu := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l)) =>
      A.unit.unlop) h
    have hu' : adj'.unit.unlop = adj.unit :=
      congrArg LooseOp.Cell.unlop (mapAdjunction_op_unit adj)
    have hu'' : (LooseOp.looseBicatOfOp.mapAdjunction
        ((G.toCompanion adj).adjunction G).op).unit.unlop =
        ((G.toCompanion adj).adjunction G).unit :=
      congrArg LooseOp.Cell.unlop (mapAdjunction_op_unit ((G.toCompanion adj).adjunction G))
    exact hu''.symm.trans (hu.trans hu')
  · have hc := congrArg (fun (A : Bicategory.Adjunction (B := LooseBicat (LooseOp D))
        (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩) G'.loose (LooseOp.lopLoose l)) =>
      A.counit.unlop) h
    have hc' : adj'.counit.unlop = adj.counit :=
      congrArg LooseOp.Cell.unlop (mapAdjunction_op_counit adj)
    have hc'' : (LooseOp.looseBicatOfOp.mapAdjunction
        ((G.toCompanion adj).adjunction G).op).counit.unlop =
        ((G.toCompanion adj).adjunction G).counit :=
      congrArg LooseOp.Cell.unlop (mapAdjunction_op_counit ((G.toCompanion adj).adjunction G))
    exact hc''.symm.trans (hc.trans hc')

end Conjoint

end

end TauCeti
