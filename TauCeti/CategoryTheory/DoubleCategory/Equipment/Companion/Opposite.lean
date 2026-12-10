/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Companions and conjoints under tight and loose opposites

In a pseudo double category `D`, passing to the loose opposite `LooseOp D` (`Dˡᵒᵖ`) or to the
tight opposite `Dᵒᵖ` exchanges companions and conjoints:

* A companion of `LooseOp.lopHom f` in `LooseOp D` is the same as a conjoint of `f` in `D`, and a
  conjoint of `LooseOp.lopHom f` in `LooseOp D` is the same as a companion of `f` in `D`.
* A companion of `f.op` in `Dᵒᵖ` is the same as a conjoint of `f` in `D` (with unit and counit
  swapped), and a conjoint of `f.op` in `Dᵒᵖ` is the same as a companion of `f` in `D`.

## Main declarations

* `TauCeti.Companion.looseOpEquivConjoint` and `TauCeti.Conjoint.looseOpEquivCompanion`:
  equivalences exchanging companions and conjoints under `LooseOp D`.
* `TauCeti.LooseOp.hasCompanions`, `TauCeti.LooseOp.hasConjoints`,
  `TauCeti.hasCompanions_looseOp_iff`, and `TauCeti.hasConjoints_looseOp_iff`.
* `TauCeti.Companion.tightOpEquivConjoint` and `TauCeti.Conjoint.tightOpEquivCompanion`:
  equivalences exchanging companions and conjoints under `Dᵒᵖ`.
* `TauCeti.TightOp.hasCompanions`, `TauCeti.TightOp.hasConjoints`,
  `TauCeti.hasCompanions_tightOp_iff`, and `TauCeti.hasConjoints_tightOp_iff`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Loose opposite -/

section LooseOp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A companion of `LooseOp.lopHom f` in `LooseOp D` is equivalently a conjoint of `f` in `D`.
Exposed so consumers can compute `unit`/`counit` types from the underlying loose arrow. -/
@[expose]
def Companion.looseOpEquivConjoint {a b : D} (f : a ⟶ b) :
    Companion (LooseOp.lopHom f) ≃ Conjoint f where
  toFun F :=
    { loose := F.loose.unlop
      counit := F.counit.unlop
      unit := F.unit.unlop
      unit_vcomp_counit := congrArg LooseOp.Cell.unlop F.unit_vcomp_counit
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :=
        congrArg LooseOp.Cell.unlop F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor }
  invFun G :=
    { loose := LooseOp.lopLoose G.loose
      counit := LooseOp.Cell.lop G.counit
      unit := LooseOp.Cell.lop G.unit
      unit_vcomp_counit := LooseOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        LooseOp.cell_ext G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  left_inv F := by
    cases F
    rfl
  right_inv G := by
    cases G
    rfl

@[simp]
theorem Companion.looseOpEquivConjoint_loose {a b : D} {f : a ⟶ b}
    (F : Companion (LooseOp.lopHom f)) :
    (Companion.looseOpEquivConjoint f F).loose = F.loose.unlop := (rfl)

@[simp]
theorem Companion.looseOpEquivConjoint_counit {a b : D} {f : a ⟶ b}
    (F : Companion (LooseOp.lopHom f)) :
    (Companion.looseOpEquivConjoint f F).counit = F.counit.unlop := (rfl)

@[simp]
theorem Companion.looseOpEquivConjoint_unit {a b : D} {f : a ⟶ b}
    (F : Companion (LooseOp.lopHom f)) :
    (Companion.looseOpEquivConjoint f F).unit = F.unit.unlop := (rfl)

@[simp]
theorem Companion.looseOpEquivConjoint_symm_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.looseOpEquivConjoint f).symm G).loose = LooseOp.lopLoose G.loose := (rfl)

@[simp]
theorem Companion.looseOpEquivConjoint_symm_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.looseOpEquivConjoint f).symm G).counit = LooseOp.Cell.lop G.counit := (rfl)

@[simp]
theorem Companion.looseOpEquivConjoint_symm_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.looseOpEquivConjoint f).symm G).unit = LooseOp.Cell.lop G.unit := (rfl)

/-- A conjoint of `LooseOp.lopHom f` in `LooseOp D` is equivalently a companion of `f` in `D`.
Exposed so consumers can compute `unit`/`counit` types from the underlying loose arrow. -/
@[expose]
def Conjoint.looseOpEquivCompanion {a b : D} (f : a ⟶ b) :
    Conjoint (LooseOp.lopHom f) ≃ Companion f where
  toFun G :=
    { loose := G.loose.unlop
      counit := G.counit.unlop
      unit := G.unit.unlop
      unit_vcomp_counit := congrArg LooseOp.Cell.unlop G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :=
        congrArg LooseOp.Cell.unlop G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  invFun F :=
    { loose := LooseOp.lopLoose F.loose
      counit := LooseOp.Cell.lop F.counit
      unit := LooseOp.Cell.lop F.unit
      unit_vcomp_counit := LooseOp.cell_ext F.unit_vcomp_counit
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :=
        LooseOp.cell_ext F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor }
  left_inv G := by
    cases G
    rfl
  right_inv F := by
    cases F
    rfl

@[simp]
theorem Conjoint.looseOpEquivCompanion_loose {a b : D} {f : a ⟶ b}
    (G : Conjoint (LooseOp.lopHom f)) :
    (Conjoint.looseOpEquivCompanion f G).loose = G.loose.unlop := (rfl)

@[simp]
theorem Conjoint.looseOpEquivCompanion_counit {a b : D} {f : a ⟶ b}
    (G : Conjoint (LooseOp.lopHom f)) :
    (Conjoint.looseOpEquivCompanion f G).counit = G.counit.unlop := (rfl)

@[simp]
theorem Conjoint.looseOpEquivCompanion_unit {a b : D} {f : a ⟶ b}
    (G : Conjoint (LooseOp.lopHom f)) :
    (Conjoint.looseOpEquivCompanion f G).unit = G.unit.unlop := (rfl)

@[simp]
theorem Conjoint.looseOpEquivCompanion_symm_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.looseOpEquivCompanion f).symm F).loose = LooseOp.lopLoose F.loose := (rfl)

@[simp]
theorem Conjoint.looseOpEquivCompanion_symm_counit {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.looseOpEquivCompanion f).symm F).counit = LooseOp.Cell.lop F.counit := (rfl)

@[simp]
theorem Conjoint.looseOpEquivCompanion_symm_unit {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.looseOpEquivCompanion f).symm F).unit = LooseOp.Cell.lop F.unit := (rfl)

@[simp]
theorem hasCompanions_looseOp_iff : HasCompanions (LooseOp D) ↔ HasConjoints D := by
  constructor
  · intro _
    exact ⟨fun {a b} f => ⟨Companion.looseOpEquivConjoint f (Companion.choose (LooseOp.lopHom f))⟩⟩
  · intro _
    exact ⟨fun {a b} f =>
      ⟨((Companion.looseOpEquivConjoint f.hom).symm (Conjoint.choose f.hom)).cast
        (LooseOp.lopHom_hom f)⟩⟩

@[simp]
theorem hasConjoints_looseOp_iff : HasConjoints (LooseOp D) ↔ HasCompanions D := by
  constructor
  · intro _
    exact ⟨fun {a b} f => ⟨Conjoint.looseOpEquivCompanion f (Conjoint.choose (LooseOp.lopHom f))⟩⟩
  · intro _
    exact ⟨fun {a b} f =>
      ⟨((Conjoint.looseOpEquivCompanion f.hom).symm (Companion.choose f.hom)).cast
        (LooseOp.lopHom_hom f)⟩⟩

instance LooseOp.hasCompanions [HasConjoints D] : HasCompanions (LooseOp D) :=
  (hasCompanions_looseOp_iff (D := D)).mpr inferInstance

instance LooseOp.hasConjoints [HasCompanions D] : HasConjoints (LooseOp D) :=
  (hasConjoints_looseOp_iff (D := D)).mpr inferInstance

end LooseOp

/-! ### Loose opposite and canonical companion constructions -/

section LooseOpCanonical

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Loose opposite duality preserves the identity conjoint. -/
theorem Companion.looseOpEquivConjoint_symm_id (a : D) :
    (Companion.looseOpEquivConjoint (𝟙 a)).symm (Conjoint.id a) =
      Companion.id (LooseOp.lop a) :=
  -- Both identity units are cellId; the LooseOp cellId is defined by applying Cell.lop.
  Companion.ext_of_unit rfl HEq.rfl

/-- Loose opposite duality preserves composition of conjoints. -/
theorem Companion.looseOpEquivConjoint_symm_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Conjoint f) (G : Conjoint g) :
    (Companion.looseOpEquivConjoint (f ≫ g)).symm (F.comp G) =
      ((Companion.looseOpEquivConjoint f).symm F).comp
        ((Companion.looseOpEquivConjoint g).symm G) :=
  -- LooseOp reverses hcomp and exchanges left/right unitors by definition, so both counits
  -- reduce to Cell.lop of the conjoint composite counit.
  Companion.ext_of_counit rfl HEq.rfl

/-- Loose opposite duality preserves the canonical comparison of conjoints. -/
theorem Companion.looseOpEquivConjoint_symm_uniqueUpToIso_hom {a b : D}
    {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    LooseOp.Cell.lop (G₁.uniqueUpToIso G₂).hom =
      (((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
        ((Companion.looseOpEquivConjoint f).symm G₂)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit (D := LooseOp D) _ _ _ ?_
  exact LooseOp.cell_ext (G₁.unit_vcomp_uniqueUpToIso_hom G₂)

/-- Loose opposite duality preserves the identity companion. -/
theorem Conjoint.looseOpEquivCompanion_symm_id (a : D) :
    (Conjoint.looseOpEquivCompanion (𝟙 a)).symm (Companion.id a) =
      Conjoint.id (LooseOp.lop a) :=
  -- Both identity units are cellId; the LooseOp cellId is defined by applying Cell.lop.
  Conjoint.ext_of_unit rfl HEq.rfl

/-- Loose opposite duality preserves composition of companions. -/
theorem Conjoint.looseOpEquivCompanion_symm_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    (Conjoint.looseOpEquivCompanion (f ≫ g)).symm (F.comp G) =
      ((Conjoint.looseOpEquivCompanion f).symm F).comp
        ((Conjoint.looseOpEquivCompanion g).symm G) :=
  -- LooseOp reverses hcomp and exchanges left/right unitors by definition, so both counits
  -- reduce to Cell.lop of the companion composite counit.
  Conjoint.ext_of_counit rfl HEq.rfl

/-- Loose opposite duality preserves the canonical comparison of companions. -/
theorem Conjoint.looseOpEquivCompanion_symm_uniqueUpToIso_hom {a b : D}
    {f : a ⟶ b} (G₁ G₂ : Companion f) :
    LooseOp.Cell.lop (G₁.uniqueUpToIso G₂).hom =
      (((Conjoint.looseOpEquivCompanion f).symm G₁).uniqueUpToIso
        ((Conjoint.looseOpEquivCompanion f).symm G₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit (D := LooseOp D) _ _ _ ?_
  exact LooseOp.cell_ext (G₁.unit_vcomp_uniqueUpToIso_hom G₂)

end LooseOpCanonical

/-! ### Tight opposite -/

section TightOp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- A companion of `f.op` in `Dᵒᵖ` is equivalently a conjoint of `f` in `D`, with unit and counit
interchanged. Exposed so consumers can compute `unit`/`counit` types from the underlying loose
arrow. -/
@[expose]
def Companion.tightOpEquivConjoint {a b : D} (f : a ⟶ b) :
    Companion f.op ≃ Conjoint f where
  toFun F :=
    { loose := F.loose.unop
      counit := F.unit.unop
      unit := F.counit.unop
      unit_vcomp_counit := congrArg TightOp.Cell.unop F.unit_vcomp_counit
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
        have h := congrArg TightOp.Cell.unop
          F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor
        simp only [TightOp.unop_vcomp, TightOp.unop_rightUnitor, TightOp.unop_hcomp,
          TightOp.unop_leftUnitorInv, TightOp.unop_cellId, unop_id, unop_op] at h
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a)]
        exact h }
  invFun G :=
    { loose := TightOp.opLoose G.loose
      counit := TightOp.Cell.op G.unit
      unit := TightOp.Cell.op G.counit
      unit_vcomp_counit := TightOp.cell_ext G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
        refine TightOp.cell_ext ?_
        simp only [TightOp.unop_vcomp, TightOp.unop_rightUnitor, TightOp.unop_hcomp,
          TightOp.unop_leftUnitorInv, TightOp.unop_cellId, unop_id, unop_op]
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a)]
        exact G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor }
  left_inv F := by
    cases F
    rfl
  right_inv G := by
    cases G
    rfl

@[simp]
theorem Companion.tightOpEquivConjoint_loose {a b : D} {f : a ⟶ b} (F : Companion f.op) :
    (Companion.tightOpEquivConjoint f F).loose = F.loose.unop := (rfl)

@[simp]
theorem Companion.tightOpEquivConjoint_counit {a b : D} {f : a ⟶ b} (F : Companion f.op) :
    (Companion.tightOpEquivConjoint f F).counit = F.unit.unop := (rfl)

@[simp]
theorem Companion.tightOpEquivConjoint_unit {a b : D} {f : a ⟶ b} (F : Companion f.op) :
    (Companion.tightOpEquivConjoint f F).unit = F.counit.unop := (rfl)

@[simp]
theorem Companion.tightOpEquivConjoint_symm_loose {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.tightOpEquivConjoint f).symm G).loose = TightOp.opLoose G.loose := (rfl)

@[simp]
theorem Companion.tightOpEquivConjoint_symm_counit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.tightOpEquivConjoint f).symm G).counit = TightOp.Cell.op G.unit := (rfl)

@[simp]
theorem Companion.tightOpEquivConjoint_symm_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    ((Companion.tightOpEquivConjoint f).symm G).unit = TightOp.Cell.op G.counit := (rfl)

/-- A conjoint of `f.op` in `Dᵒᵖ` is equivalently a companion of `f` in `D`, with unit and counit
interchanged. Exposed so consumers can compute `unit`/`counit` types from the underlying loose
arrow. -/
@[expose]
def Conjoint.tightOpEquivCompanion {a b : D} (f : a ⟶ b) :
    Conjoint f.op ≃ Companion f where
  toFun G :=
    { loose := G.loose.unop
      counit := G.unit.unop
      unit := G.counit.unop
      unit_vcomp_counit := congrArg TightOp.Cell.unop G.unit_vcomp_counit
      leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by
        have h := congrArg TightOp.Cell.unop
          G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor
        simp only [TightOp.unop_vcomp, TightOp.unop_leftUnitor, TightOp.unop_hcomp,
          TightOp.unop_rightUnitorInv, TightOp.unop_cellId, unop_id, unop_op] at h
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
        exact h }
  invFun F :=
    { loose := TightOp.opLoose F.loose
      counit := TightOp.Cell.op F.unit
      unit := TightOp.Cell.op F.counit
      unit_vcomp_counit := TightOp.cell_ext F.unit_vcomp_counit
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
        refine TightOp.cell_ext ?_
        simp only [TightOp.unop_vcomp, TightOp.unop_leftUnitor, TightOp.unop_hcomp,
          TightOp.unop_rightUnitorInv, TightOp.unop_cellId, unop_id, unop_op]
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b)]
        exact F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor }
  left_inv G := by
    cases G
    rfl
  right_inv F := by
    cases F
    rfl

@[simp]
theorem Conjoint.tightOpEquivCompanion_loose {a b : D} {f : a ⟶ b} (G : Conjoint f.op) :
    (Conjoint.tightOpEquivCompanion f G).loose = G.loose.unop := (rfl)

@[simp]
theorem Conjoint.tightOpEquivCompanion_counit {a b : D} {f : a ⟶ b} (G : Conjoint f.op) :
    (Conjoint.tightOpEquivCompanion f G).counit = G.unit.unop := (rfl)

@[simp]
theorem Conjoint.tightOpEquivCompanion_unit {a b : D} {f : a ⟶ b} (G : Conjoint f.op) :
    (Conjoint.tightOpEquivCompanion f G).unit = G.counit.unop := (rfl)

@[simp]
theorem Conjoint.tightOpEquivCompanion_symm_loose {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.tightOpEquivCompanion f).symm F).loose = TightOp.opLoose F.loose := (rfl)

@[simp]
theorem Conjoint.tightOpEquivCompanion_symm_counit {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.tightOpEquivCompanion f).symm F).counit = TightOp.Cell.op F.unit := (rfl)

@[simp]
theorem Conjoint.tightOpEquivCompanion_symm_unit {a b : D} {f : a ⟶ b} (F : Companion f) :
    ((Conjoint.tightOpEquivCompanion f).symm F).unit = TightOp.Cell.op F.counit := (rfl)

@[simp]
theorem hasCompanions_tightOp_iff : HasCompanions Dᵒᵖ ↔ HasConjoints D := by
  constructor
  · intro _
    exact ⟨fun {a b} f => ⟨Companion.tightOpEquivConjoint f (Companion.choose f.op)⟩⟩
  · intro _
    exact ⟨fun {a b} f => ⟨(Companion.tightOpEquivConjoint f.unop).symm (Conjoint.choose f.unop)⟩⟩

@[simp]
theorem hasConjoints_tightOp_iff : HasConjoints Dᵒᵖ ↔ HasCompanions D := by
  constructor
  · intro _
    exact ⟨fun {a b} f => ⟨Conjoint.tightOpEquivCompanion f (Conjoint.choose f.op)⟩⟩
  · intro _
    exact ⟨fun {a b} f => ⟨(Conjoint.tightOpEquivCompanion f.unop).symm (Companion.choose f.unop)⟩⟩

instance TightOp.hasCompanions [HasConjoints D] : HasCompanions Dᵒᵖ :=
  (hasCompanions_tightOp_iff (D := D)).mpr inferInstance

instance TightOp.hasConjoints [HasCompanions D] : HasConjoints Dᵒᵖ :=
  (hasConjoints_tightOp_iff (D := D)).mpr inferInstance

end TightOp

end TauCeti
