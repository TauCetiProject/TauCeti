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

-- Private transport of `Companion`/`Conjoint` structures along `LooseOp`, used to derive
-- `toCompanion` from `Companion.toConjoint`.

private abbrev lopAdjunction {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    Bicategory.Adjunction (B := LooseBicat (LooseOp D))
      (a := ⟨LooseOp.lop a⟩) (b := ⟨LooseOp.lop b⟩)
      (LooseOp.lopLoose r) (LooseOp.lopLoose l) :=
  LooseOp.looseBicatOfOp.mapAdjunction adj.op

private theorem unlop_lopAdjunction_unit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (lopAdjunction adj).unit.unlop = adj.unit := by
  dsimp only [lopAdjunction]
  rw [LooseOp.looseBicatOfOp_mapAdjunction_unit, Bicategory.Adjunction.op_unit,
    Bicategory.Opposite.unop2_op2]

private theorem unlop_lopAdjunction_counit {a b : D} {l : Loose a b} {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (lopAdjunction adj).counit.unlop = adj.counit := by
  dsimp only [lopAdjunction]
  rw [LooseOp.looseBicatOfOp_mapAdjunction_counit, Bicategory.Adjunction.op_counit,
    Bicategory.Opposite.unop2_op2]

private theorem lopAdjunction_injective {a b : D} {l : Loose a b} {r : Loose b a}
    {adj₁ adj₂ : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r}
    (h : lopAdjunction adj₁ = lopAdjunction adj₂) : adj₁ = adj₂ := by
  ext
  · rw [← unlop_lopAdjunction_unit adj₁, ← unlop_lopAdjunction_unit adj₂, h]
  · rw [← unlop_lopAdjunction_counit adj₁, ← unlop_lopAdjunction_counit adj₂, h]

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

private theorem lopConjoint_unlopConjoint {a b : D} {f : a ⟶ b}
    (H : Conjoint (LooseOp.lopHom f)) : lopConjoint (unlopConjoint H) = H := by
  cases H
  -- Fieldwise definitional eta for `Conjoint` and `LooseOp`.
  rfl

private theorem unlopConjoint_lopConjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    unlopConjoint (lopConjoint F) = F := by
  cases F
  -- Fieldwise definitional eta for `Companion` and `LooseOp`.
  rfl

private theorem adjunction_looseOp {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (lopCompanion G).adjunction (lopConjoint F) = lopAdjunction (F.adjunction G) := by
  have hunit_tr : ∀ {u : Loose a a}, u = looseId a →
      ∀ (α : Cell u (looseId a ⊙ looseId a) (𝟙 a) (𝟙 a)), α ≍ rightUnitorInv (looseId a) →
      vcomp α (hcomp F.unit G.unit) (Category.id_comp _) (Category.id_comp _) ≍
        vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
          (Category.id_comp _) (Category.id_comp _) := by
    rintro u rfl α hα
    rw [eq_of_heq hα]
  have hcounit_tr : ∀ {u : Loose b b}, u = looseId b →
      ∀ (α : Cell (looseId b ⊙ looseId b) u (𝟙 b) (𝟙 b)), α ≍ rightUnitor (looseId b) →
      vcomp (hcomp G.counit F.counit) α (Category.comp_id _) (Category.comp_id _) ≍
        vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.comp_id _) := by
    rintro u rfl α hα
    rw [eq_of_heq hα]
  ext
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_unit, lopAdjunction, LooseOp.looseBicatOfOp_mapAdjunction_unit,
      Bicategory.Adjunction.op_unit, Bicategory.Opposite.unop2_op2,
      LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitorInv]
    rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
    have hlo := LooseOp.unlop_looseId (LooseOp.lop a)
    exact eq_of_heq (hunit_tr hlo _ (congr_arg_heq rightUnitorInv hlo))
  · apply LooseOp.cell_ext
    simp only [Companion.adjunction_counit, lopAdjunction,
      LooseOp.looseBicatOfOp_mapAdjunction_counit, Bicategory.Adjunction.op_counit,
      Bicategory.Opposite.unop2_op2, LooseOp.unlop_vcomp, LooseOp.unlop_hcomp,
      LooseOp.unlop_leftUnitor]
    rw [leftUnitor_looseId_eq_rightUnitor_looseId]
    have hlo := LooseOp.unlop_looseId (LooseOp.lop b)
    exact eq_of_heq (hcounit_tr hlo _ (congr_arg_heq rightUnitor hlo))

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
  let H := G'.toConjoint (LooseOp.looseBicatOfOp.mapAdjunction adj.op)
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
  have hu := congrArg LooseOp.Cell.unlop
    (Companion.toConjoint_unit (lopCompanion G) (lopAdjunction adj))
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_leftUnitor, LooseOp.unlop_hcomp,
    LooseOp.unlop_cellId] at hu
  have htr : ∀ {m : Loose a b}, m = l →
      ∀ {u : Cell (looseId a) (m ⊙ G.loose) (𝟙 a) (𝟙 a)}, u ≍ adj.unit →
      vcomp u (vcomp (hcomp (cellId m) G.counit) (rightUnitor m)
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) ≍
      vcomp adj.unit (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
    rintro _ rfl _ hu'
    rw [eq_of_heq hu']
  exact hu.trans (eq_of_heq
    (htr (LooseOp.unlop_lopLoose l) (heq_of_eq (unlop_lopAdjunction_unit adj))))

@[simp]
theorem toCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).counit = vcomp
      (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l)) (Category.id_comp _) (Category.comp_id _))
      adj.counit (Category.comp_id _) (Category.comp_id _) := by
  have hc := congrArg LooseOp.Cell.unlop
    (Companion.toConjoint_counit (lopCompanion G) (lopAdjunction adj))
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_rightUnitorInv, LooseOp.unlop_hcomp,
    LooseOp.unlop_cellId] at hc
  have htr : ∀ {m : Loose a b}, m = l →
      ∀ {c : Cell (G.loose ⊙ m) (looseId b) (𝟙 b) (𝟙 b)}, c ≍ adj.counit →
      vcomp (vcomp (leftUnitorInv m) (hcomp G.unit (cellId m))
          (Category.id_comp _) (Category.comp_id _))
        c (Category.comp_id _) (Category.comp_id _) ≍
      vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp _) (Category.comp_id _))
        adj.counit (Category.comp_id _) (Category.comp_id _) := by
    rintro _ rfl _ hc'
    rw [eq_of_heq hc']
  exact hc.trans (eq_of_heq
    (htr (LooseOp.unlop_lopLoose l) (heq_of_eq (unlop_lopAdjunction_counit adj))))

/-- Constructing a companion from `F.adjunction G` recovers `F`. -/
@[simp]
theorem toCompanion_adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    G.toCompanion (F.adjunction G) = F :=
  (congrArg unlopConjoint (by
    rw [← adjunction_looseOp F G, Companion.toConjoint_adjunction] :
    (lopCompanion G).toConjoint (lopAdjunction (F.adjunction G)) = lopConjoint F)).trans
    (unlopConjoint_lopConjoint F)

/-- Forming the companion–conjoint adjunction for `G.toCompanion adj` recovers `adj`. -/
@[simp]
theorem adjunction_toCompanion {a b : D} {f : a ⟶ b} (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (G.toCompanion adj).adjunction G = adj := by
  apply lopAdjunction_injective
  have hround := Companion.adjunction_toConjoint (lopCompanion G) (lopAdjunction adj)
  have hdual := adjunction_looseOp (G.toCompanion adj) G
  have heq : (lopCompanion G).toConjoint (lopAdjunction adj) =
      lopConjoint (G.toCompanion adj) :=
    (lopConjoint_unlopConjoint ((lopCompanion G).toConjoint (lopAdjunction adj))).symm
  exact eq_of_heq ((heq_of_eq hdual).symm.trans
    ((congr_arg_heq (lopCompanion G).adjunction heq.symm).trans (heq_of_eq hround)))

end Conjoint

end

end TauCeti
