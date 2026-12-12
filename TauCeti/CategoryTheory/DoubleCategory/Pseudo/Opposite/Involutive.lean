/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Involutivity of double category duals

Taking the tight opposite twice, or the loose opposite twice, recovers a pseudo double
category by a strict double isomorphism. The tight and loose opposites also commute by a
strict double isomorphism. These comparisons retain the underlying objects, arrows and cells;
their loose identity and composition comparisons are identities.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace TightOp

/-- Remove two tight opposites, preserving both compositions strictly. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def unopUnop : StrictPseudoDoubleFunctor Dᵒᵖᵒᵖ D where
  toFunctor := CategoryTheory.unopUnop D
  mapLoose m := m.unop.unop
  mapCell α := α.unop.unop
  mapCell_id m := by simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by simp
  mapComp_naturality α β := by simp
  mapComp_assoc m n p := by
    simp [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left m := by
    simp [Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right m := by
    simp [Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem unopUnop_obj (a : Dᵒᵖᵒᵖ) : (unopUnop D).obj a = a.unop.unop := (rfl)

@[simp]
theorem unopUnop_map {a b : Dᵒᵖᵒᵖ} (f : a ⟶ b) :
    (unopUnop D).map f = f.unop.unop := (rfl)

@[simp]
theorem unopUnop_mapLoose {a b : Dᵒᵖᵒᵖ} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (unopUnop D).mapLoose m = m.unop.unop := (rfl)

@[simp]
theorem unopUnop_mapCell {a b c d : Dᵒᵖᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (unopUnop D).mapCell α = α.unop.unop := (rfl)

/-- Insert two tight opposites, preserving both compositions strictly. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def opOp : StrictPseudoDoubleFunctor D Dᵒᵖᵒᵖ where
  toFunctor := CategoryTheory.opOp D
  mapLoose m := ⟨⟨m⟩⟩
  mapCell α := ⟨⟨α⟩⟩
  mapCell_id m := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapComp_naturality α β := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapComp_assoc m n p := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left m := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp [Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right m := by
    apply TightOp.cell_ext
    apply TightOp.cell_ext
    simp [Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem opOp_obj (a : D) : (opOp D).obj a = op (op a) := (rfl)

@[simp]
theorem opOp_map {a b : D} (f : a ⟶ b) :
    (opOp D).map f = f.op.op := (rfl)

@[simp]
theorem opOp_mapLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (opOp D).mapLoose m = ⟨⟨m⟩⟩ := (rfl)

@[simp]
theorem opOp_mapCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (opOp D).mapCell α = ⟨⟨α⟩⟩ := (rfl)

/-- The strict double isomorphism removing two tight opposites. -/
def unopUnopIso : PseudoDoubleIso Dᵒᵖᵒᵖ D where
  hom := unopUnop D
  inv := opOp D
  -- Opposite constructor/projection pairs reduce by eta; cell casts reduce to rfl.
  hom_inv_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  inv_hom_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem unopUnopIso_hom : (unopUnopIso D).hom = unopUnop D := (rfl)

@[simp]
theorem unopUnopIso_inv : (unopUnopIso D).inv = opOp D := (rfl)

end TightOp

namespace LooseOp

/-- Remove two loose opposites, preserving both compositions strictly. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def unlopUnlop : StrictPseudoDoubleFunctor (LooseOp (LooseOp D)) D where
  toFunctor := LooseOp.unlopFunctor ⋙ LooseOp.unlopFunctor
  -- Normalize these tight maps before using cell lemmas with dependent boundary types.
  mapLoose m := m.unlop.unlop
  mapCell α := α.unlop.unlop
  mapCell_id m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp
  mapComp_naturality α β := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp
  mapComp_assoc m n p := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_left m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp [Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapUnit_right m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor]
    simp [Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem unlopUnlop_obj (a : LooseOp (LooseOp D)) : (unlopUnlop D).obj a = a.unlop.unlop := (rfl)

@[simp]
theorem unlopUnlop_map {a b : LooseOp (LooseOp D)} (f : a ⟶ b) :
    (unlopUnlop D).map f = f.hom.hom := (rfl)

@[simp]
theorem unlopUnlop_mapLoose {a b : LooseOp (LooseOp D)} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (unlopUnlop D).mapLoose m = m.unlop.unlop := (rfl)

@[simp]
theorem unlopUnlop_mapCell {a b c d : LooseOp (LooseOp D)}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (unlopUnlop D).mapCell α = α.unlop.unlop := (rfl)

/-- Insert two loose opposites, preserving both compositions strictly. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def lopLop : StrictPseudoDoubleFunctor D (LooseOp (LooseOp D)) where
  toFunctor := LooseOp.lopFunctor ⋙ LooseOp.lopFunctor
  -- Normalize these tight maps before using cell lemmas with dependent boundary types.
  mapLoose m := ⟨⟨m⟩⟩
  mapCell α := ⟨⟨α⟩⟩
  mapCell_id m := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapComp_naturality α β := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapComp_assoc m n p := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp,
      vcomp_id, LooseOp.unlop_cast, LooseOp.unlop_associator, LooseOp.unlop_associatorInv]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_left m := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, LooseOp.unlop_cast,
      LooseOp.unlop_leftUnitor, LooseOp.unlop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_right m := by
    dsimp [Functor.comp, LooseOp.lopFunctor, LooseOp.lopHom, InducedCategory.homMk]
    apply LooseOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, LooseOp.unlop_cast,
      LooseOp.unlop_leftUnitor, LooseOp.unlop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem lopLop_obj (a : D) : (lopLop D).obj a = lop (lop a) := (rfl)

@[simp]
theorem lopLop_map {a b : D} (f : a ⟶ b) :
    (lopLop D).map f = lopHom (lopHom f) := (rfl)

@[simp]
theorem lopLop_mapLoose {a b : D} (m : PseudoDoubleCategoryStruct.Loose a b) :
    (lopLop D).mapLoose m = ⟨⟨m⟩⟩ := (rfl)

@[simp]
theorem lopLop_mapCell {a b c d : D}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (lopLop D).mapCell α = ⟨⟨α⟩⟩ := (rfl)

/-- The strict double isomorphism removing two loose opposites. -/
def unlopUnlopIso : PseudoDoubleIso (LooseOp (LooseOp D)) D where
  hom := unlopUnlop D
  inv := lopLop D
  -- LooseOp constructor/projection pairs reduce by eta; cell casts reduce to rfl.
  hom_inv_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  inv_hom_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem unlopUnlopIso_hom : (unlopUnlopIso D).hom = unlopUnlop D := (rfl)

@[simp]
theorem unlopUnlopIso_inv : (unlopUnlopIso D).inv = lopLop D := (rfl)

end LooseOp

/-- Exchange a tight opposite of a loose opposite for a loose opposite of a tight opposite. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def tightLooseToLooseTight : StrictPseudoDoubleFunctor (LooseOp D)ᵒᵖ (LooseOp Dᵒᵖ) where
  toFunctor := (LooseOp.unlopFunctor (D := D)).op ⋙ LooseOp.lopFunctor
  -- Normalize these tight maps before using cell lemmas with dependent boundary types.
  mapLoose m := ⟨⟨m.unop.unlop⟩⟩
  mapCell α := ⟨⟨α.unop.unlop⟩⟩
  mapCell_id m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapComp_naturality α β := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp
  mapComp_assoc m n p := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp,
      vcomp_id, unop_id, LooseOp.unlop_cast, LooseOp.unlop_associator,
      LooseOp.unlop_associatorInv, TightOp.unop_cast, TightOp.unop_associator,
      TightOp.unop_associatorInv]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_left m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, unop_id, LooseOp.unlop_cast,
      LooseOp.unlop_leftUnitor, LooseOp.unlop_leftUnitorInv, TightOp.unop_cast,
      TightOp.unop_leftUnitor, TightOp.unop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_right m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply LooseOp.cell_ext
    apply TightOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, unop_id, LooseOp.unlop_cast,
      LooseOp.unlop_rightUnitor, LooseOp.unlop_rightUnitorInv, TightOp.unop_cast,
      TightOp.unop_leftUnitor, TightOp.unop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem tightLooseToLooseTight_obj (a : (LooseOp D)ᵒᵖ) :
    (tightLooseToLooseTight D).obj a = LooseOp.lop (op a.unop.unlop) := (rfl)

@[simp]
theorem tightLooseToLooseTight_map {a b : (LooseOp D)ᵒᵖ} (f : a ⟶ b) :
    (tightLooseToLooseTight D).map f = LooseOp.lopHom f.unop.hom.op := (rfl)

@[simp]
theorem tightLooseToLooseTight_mapLoose {a b : (LooseOp D)ᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) :
    (tightLooseToLooseTight D).mapLoose m = ⟨⟨m.unop.unlop⟩⟩ := (rfl)

@[simp]
theorem tightLooseToLooseTight_mapCell {a b c d : (LooseOp D)ᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (tightLooseToLooseTight D).mapCell α = ⟨⟨α.unop.unlop⟩⟩ := (rfl)

/-- Exchange a loose opposite of a tight opposite for a tight opposite of a loose opposite. -/
-- The endpoint and loose maps must compute in dependent cell formulas.
@[expose]
def looseTightToTightLoose : StrictPseudoDoubleFunctor (LooseOp Dᵒᵖ) (LooseOp D)ᵒᵖ where
  toFunctor := LooseOp.unlopFunctor ⋙ (LooseOp.lopFunctor (D := D)).op
  -- Normalize these tight maps before using cell lemmas with dependent boundary types.
  mapLoose m := ⟨⟨m.unlop.unop⟩⟩
  mapCell α := ⟨⟨α.unlop.unop⟩⟩
  mapCell_id m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapCell_vcomp α β hf hg := rfl
  mapUnit a := CellIso.refl _
  mapComp m n := CellIso.refl _
  mapUnit_naturality f := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapComp_naturality α β := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp
  mapComp_assoc m n p := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp,
      vcomp_id, unop_id, Quiver.Hom.unop_op, LooseOp.unlop_cast, LooseOp.unlop_associator,
      LooseOp.unlop_associatorInv, TightOp.unop_cast, TightOp.unop_associator,
      TightOp.unop_associatorInv]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_left m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, unop_id, Quiver.Hom.unop_op,
      LooseOp.unlop_cast, LooseOp.unlop_leftUnitor, LooseOp.unlop_leftUnitorInv,
      TightOp.unop_cast, TightOp.unop_leftUnitor, TightOp.unop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapUnit_right m := by
    dsimp [Functor.comp, LooseOp.unlopFunctor, LooseOp.lopFunctor, LooseOp.lopHom,
      InducedCategory.homMk, Functor.op]
    apply TightOp.cell_ext
    apply LooseOp.cell_ext
    simp only [CellIso.refl_hom, Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def, hcomp_cellId, id_vcomp, unop_id, Quiver.Hom.unop_op,
      LooseOp.unlop_cast, LooseOp.unlop_rightUnitor, LooseOp.unlop_rightUnitorInv,
      TightOp.unop_cast, TightOp.unop_leftUnitor, TightOp.unop_rightUnitor]
    exact PseudoDoubleCategoryStruct.Cell.cast_rfl _
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem looseTightToTightLoose_obj (a : LooseOp Dᵒᵖ) :
    (looseTightToTightLoose D).obj a = op (LooseOp.lop a.unlop.unop) := (rfl)

@[simp]
theorem looseTightToTightLoose_map {a b : LooseOp Dᵒᵖ} (f : a ⟶ b) :
    (looseTightToTightLoose D).map f = (LooseOp.lopHom f.hom.unop).op := (rfl)

@[simp]
theorem looseTightToTightLoose_mapLoose {a b : LooseOp Dᵒᵖ}
    (m : PseudoDoubleCategoryStruct.Loose a b) :
    (looseTightToTightLoose D).mapLoose m = ⟨⟨m.unlop.unop⟩⟩ := (rfl)

@[simp]
theorem looseTightToTightLoose_mapCell {a b c d : LooseOp Dᵒᵖ}
    {m : PseudoDoubleCategoryStruct.Loose a b} {n : PseudoDoubleCategoryStruct.Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : PseudoDoubleCategoryStruct.Cell m n f g) :
    (looseTightToTightLoose D).mapCell α = ⟨⟨α.unlop.unop⟩⟩ := (rfl)

/-- The tight and loose duals commute by a strict double isomorphism. -/
def tightLooseIso : PseudoDoubleIso (LooseOp D)ᵒᵖ (LooseOp Dᵒᵖ) where
  hom := tightLooseToLooseTight D
  inv := looseTightToTightLoose D
  -- Opposite and LooseOp constructor/projection pairs reduce by eta; cell casts reduce to rfl.
  hom_inv_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  inv_hom_id := StrictPseudoDoubleFunctor.comp_eq_id rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem tightLooseIso_hom : (tightLooseIso D).hom = tightLooseToLooseTight D := (rfl)

@[simp]
theorem tightLooseIso_inv : (tightLooseIso D).inv = looseTightToTightLoose D := (rfl)

end TauCeti
