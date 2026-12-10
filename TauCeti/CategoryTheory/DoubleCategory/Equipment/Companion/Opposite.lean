/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Basic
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
  equivalences exchanging companions and conjoints under `LooseOp D`, with compatibility with
  `cast`; `uniqueUpToIso` compatibility is provided for `Companion.looseOpEquivConjoint`.
* `TauCeti.LooseOp.hasCompanions`, `TauCeti.LooseOp.hasConjoints`,
  `TauCeti.hasCompanions_looseOp_iff`, and `TauCeti.hasConjoints_looseOp_iff`.
* `TauCeti.Companion.tightOpEquivConjoint` and `TauCeti.Conjoint.tightOpEquivCompanion`:
  equivalences exchanging companions and conjoints under `Dᵒᵖ`, with compatibility with
  `uniqueUpToIso`, `cast`, and `comp`.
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

/-- Transporting a companion along `congrArg LooseOp.lopHom h` commutes with
`Companion.looseOpEquivConjoint`. -/
@[simp]
theorem Companion.looseOpEquivConjoint_cast {a b : D} {f g : a ⟶ b}
    (C : Companion (LooseOp.lopHom f)) (h : f = g) :
    Companion.looseOpEquivConjoint g (C.cast (congrArg LooseOp.lopHom h)) =
      (Companion.looseOpEquivConjoint f C).cast h := by
  subst h; simp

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

section LooseOpLawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- `LooseOp.Cell.unlop` carries the canonical comparison between companions in `LooseOp D` to
the canonical comparison between their corresponding conjoints in `D`. -/
@[simp]
theorem Companion.unlop_uniqueUpToIso_hom {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion (LooseOp.lopHom f)) :
    ((C₁.uniqueUpToIso C₂).hom).unlop =
      ((Companion.looseOpEquivConjoint f C₁).uniqueUpToIso
        (Companion.looseOpEquivConjoint f C₂)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit
    (Companion.looseOpEquivConjoint f C₁) (Companion.looseOpEquivConjoint f C₂) _ ?_
  exact congrArg LooseOp.Cell.unlop (Companion.unit_vcomp_uniqueUpToIso_hom C₁ C₂)

/-- `LooseOp.Cell.unlop` of the canonical comparison between companions transferred via
`Companion.looseOpEquivConjoint.symm` recovers the canonical comparison between the original
conjoints. -/
theorem Companion.unlop_uniqueUpToIso_hom_symm {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    ((((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
      ((Companion.looseOpEquivConjoint f).symm G₂)).hom).unlop =
      (G₁.uniqueUpToIso G₂).hom :=
  Companion.unlop_uniqueUpToIso_hom _ _

/-- Transport of conjoints commutes with loose duality. -/
@[simp]
theorem Conjoint.looseOpEquivCompanion_cast {a b : D} {f g : a ⟶ b}
    (C : Conjoint (LooseOp.lopHom f)) (h : f = g) :
    Conjoint.looseOpEquivCompanion g (C.cast (congrArg LooseOp.lopHom h)) =
      (Conjoint.looseOpEquivCompanion f C).cast h := by
  subst h; simp


end LooseOpLawful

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

/-- Transporting a companion along `congrArg Quiver.Hom.op h` commutes with
`Companion.tightOpEquivConjoint`. -/
@[simp]
theorem Companion.tightOpEquivConjoint_cast {a b : D} {f g : a ⟶ b}
    (C : Companion f.op) (h : f = g) :
    Companion.tightOpEquivConjoint g (C.cast (congrArg Quiver.Hom.op h)) =
      (Companion.tightOpEquivConjoint f C).cast h := by
  subst h; simp

/-- `TightOp.Cell.unop` carries the canonical comparison between companions in `Dᵒᵖ` to the
reversed canonical comparison between their corresponding conjoints in `D`. -/
@[simp]
theorem Companion.unop_uniqueUpToIso_hom {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f.op) :
    ((C₁.uniqueUpToIso C₂).hom).unop =
      ((Companion.tightOpEquivConjoint f C₂).uniqueUpToIso
        (Companion.tightOpEquivConjoint f C₁)).hom := by
  refine Conjoint.eq_uniqueUpToIso_hom_of_counit
    (Companion.tightOpEquivConjoint f C₂) (Companion.tightOpEquivConjoint f C₁) _ ?_
  exact congrArg TightOp.Cell.unop (Companion.unit_vcomp_uniqueUpToIso_hom C₁ C₂)

/-- `TightOp.Cell.unop` of the canonical comparison between companions transferred via
`Companion.tightOpEquivConjoint.symm` recovers the reversed canonical comparison between the
original conjoints. -/
theorem Companion.unop_uniqueUpToIso_hom_symm {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) :
    ((((Companion.tightOpEquivConjoint f).symm G₁).uniqueUpToIso
      ((Companion.tightOpEquivConjoint f).symm G₂)).hom).unop =
      (G₂.uniqueUpToIso G₁).hom :=
  Companion.unop_uniqueUpToIso_hom _ _

/-- `Companion.tightOpEquivConjoint` sends a composite of companions in `Dᵒᵖ` to the reversed
composite of their corresponding conjoints in `D`. -/
@[simp↓]
theorem Companion.tightOpEquivConjoint_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (C₁ : Companion f.op) (C₂ : Companion g.op) :
    Companion.tightOpEquivConjoint (f ≫ g) (C₂.comp C₁) =
      (Companion.tightOpEquivConjoint f C₁).comp (Companion.tightOpEquivConjoint g C₂) := by
  refine Conjoint.ext_of_counit rfl (heq_of_eq ?_)
  -- In `Dᵒᵖ`, `(C₂.comp C₁).unit.unop` is right-associated while `Conjoint.comp.counit` is
  -- left-associated.
  simp only [Companion.tightOpEquivConjoint_counit, Companion.comp_unit, Conjoint.comp_counit,
    TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_cellId, TightOp.unop_rightUnitorInv]
  exact PseudoDoubleCategory.vcomp_assoc_globular_middle _ _ _ _ _ _ _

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

/-- Transporting a conjoint along `congrArg Quiver.Hom.op h` commutes with
`Conjoint.tightOpEquivCompanion`. -/
@[simp]
theorem Conjoint.tightOpEquivCompanion_cast {a b : D} {f g : a ⟶ b}
    (G : Conjoint f.op) (h : f = g) :
    Conjoint.tightOpEquivCompanion g (G.cast (congrArg Quiver.Hom.op h)) =
      (Conjoint.tightOpEquivCompanion f G).cast h := by
  subst h; simp

/-- `TightOp.Cell.unop` carries the canonical comparison between conjoints in `Dᵒᵖ` to the
reversed canonical comparison between their corresponding companions in `D`. -/
@[simp]
theorem Conjoint.unop_uniqueUpToIso_hom {a b : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f.op) :
    ((G₁.uniqueUpToIso G₂).hom).unop =
      ((Conjoint.tightOpEquivCompanion f G₂).uniqueUpToIso
        (Conjoint.tightOpEquivCompanion f G₁)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit
    (Conjoint.tightOpEquivCompanion f G₂) (Conjoint.tightOpEquivCompanion f G₁) _ ?_
  exact congrArg TightOp.Cell.unop (Conjoint.unit_vcomp_uniqueUpToIso_hom G₁ G₂)

/-- `TightOp.Cell.unop` of the canonical comparison between conjoints transferred via
`Conjoint.tightOpEquivCompanion.symm` recovers the reversed canonical comparison between the
original companions. -/
theorem Conjoint.unop_uniqueUpToIso_hom_symm {a b : D} {f : a ⟶ b}
    (C₁ C₂ : Companion f) :
    ((((Conjoint.tightOpEquivCompanion f).symm C₁).uniqueUpToIso
      ((Conjoint.tightOpEquivCompanion f).symm C₂)).hom).unop =
      (C₂.uniqueUpToIso C₁).hom :=
  Conjoint.unop_uniqueUpToIso_hom _ _

/-- `Conjoint.tightOpEquivCompanion` sends a composite of conjoints in `Dᵒᵖ` to the reversed
composite of their corresponding companions in `D`. -/
@[simp↓]
theorem Conjoint.tightOpEquivCompanion_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (G₁ : Conjoint f.op) (G₂ : Conjoint g.op) :
    Conjoint.tightOpEquivCompanion (f ≫ g) (G₂.comp G₁) =
      (Conjoint.tightOpEquivCompanion f G₁).comp (Conjoint.tightOpEquivCompanion g G₂) := by
  refine Companion.ext_of_counit rfl (heq_of_eq ?_)
  -- In `Dᵒᵖ`, `(G₂.comp G₁).unit.unop` is right-associated while `Companion.comp.counit` is
  -- left-associated.
  simp only [Conjoint.tightOpEquivCompanion_counit, Conjoint.comp_unit, Companion.comp_counit,
    TightOp.unop_vcomp, TightOp.unop_hcomp, TightOp.unop_cellId, TightOp.unop_leftUnitorInv]
  exact PseudoDoubleCategory.vcomp_assoc_globular_middle _ _ _ _ _ _ _

/-- Tight duality preserves identity companions. -/
@[simp↓]
theorem Companion.tightOpEquivConjoint_id (a : D) :
    Companion.tightOpEquivConjoint (𝟙 a) (Companion.id (op a)) = Conjoint.id a := (rfl)

/-- The inverse tight duality preserves identity conjoints. -/
theorem Companion.tightOpEquivConjoint_symm_id (a : D) :
    (Companion.tightOpEquivConjoint (𝟙 a)).symm (Conjoint.id a) = Companion.id (op a) := (rfl)

/-- The inverse tight duality reverses composition of conjoints. -/
theorem Companion.tightOpEquivConjoint_symm_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (C₁ : Conjoint f) (C₂ : Conjoint g) :
    (Companion.tightOpEquivConjoint (f ≫ g)).symm (C₁.comp C₂) =
      ((Companion.tightOpEquivConjoint g).symm C₂).comp
        ((Companion.tightOpEquivConjoint f).symm C₁) :=
  ((Companion.tightOpEquivConjoint (f ≫ g)).eq_symm_apply.mpr
    ((Companion.tightOpEquivConjoint_comp ((Companion.tightOpEquivConjoint f).symm C₁)
      ((Companion.tightOpEquivConjoint g).symm C₂)).trans (by simp))).symm

/-- Tight duality preserves identity conjoints. -/
@[simp↓]
theorem Conjoint.tightOpEquivCompanion_id (a : D) :
    Conjoint.tightOpEquivCompanion (𝟙 a) (Conjoint.id (op a)) = Companion.id a := (rfl)

/-- The inverse tight duality preserves identity companions. -/
theorem Conjoint.tightOpEquivCompanion_symm_id (a : D) :
    (Conjoint.tightOpEquivCompanion (𝟙 a)).symm (Companion.id a) = Conjoint.id (op a) := (rfl)

/-- The inverse tight duality reverses composition of companions. -/
theorem Conjoint.tightOpEquivCompanion_symm_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (C₁ : Companion f) (C₂ : Companion g) :
    (Conjoint.tightOpEquivCompanion (f ≫ g)).symm (C₁.comp C₂) =
      ((Conjoint.tightOpEquivCompanion g).symm C₂).comp
        ((Conjoint.tightOpEquivCompanion f).symm C₁) :=
  ((Conjoint.tightOpEquivCompanion (f ≫ g)).eq_symm_apply.mpr
    ((Conjoint.tightOpEquivCompanion_comp ((Conjoint.tightOpEquivCompanion f).symm C₁)
      ((Conjoint.tightOpEquivCompanion g).symm C₂)).trans (by simp))).symm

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
