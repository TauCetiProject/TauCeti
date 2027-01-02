/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
public import TauCeti.CategoryTheory.Linear.Basic
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.DualBasis

/-!
# Split simple families in the opposite category

If `S` is a split simple family of an `R`-linear category `C`, the objects `op (S i)` form a split
simple family of `Cᵒᵖ`. A basis of `S i ⟶ X` is a basis of `op X ⟶ op (S i)`, and passing to the
opposite category exchanges a basis with its dual basis.

## Main results

* `TauCeti.IsSplitSimpleFamily.op`: the opposite of a split simple family.
* `TauCeti.IsSplitSimpleFamily.homToDual_op`: the dual basis of the opposite of the dual basis of
  `c` is the opposite of `c`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Linear Opposite

universe w v u

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- The opposite of a split simple family is a split simple family of the opposite category. -/
protected theorem op : IsSplitSimpleFamily R fun i ↦ op (S i) where
  bijective_algebraMap i := bijective_algebraMap_of_linearEquiv <|
    LinearEquiv.ofBijective (Algebra.linearMap R (End (S i))) (hS.bijective_algebraMap i) ≪≫ₗ
      End.linearEquiv ≪≫ₗ opLinearEquiv R (S i) (S i) ≪≫ₗ End.linearEquiv.symm
  homOrthogonal i j hij := by
    have := hS.homOrthogonal hij.symm
    exact (opLinearEquiv R (S j) (S i)).symm.injective.subsingleton
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X.unop
    -- `op` turns the biproduct, as a coproduct, into a product of the opposite objects.
    exact ⟨κ, inferInstance, f, ⟨e.op.symm ≪≫ opCoproductIsoProduct'
      (biproduct.isColimit fun k ↦ S (f k)) (biproduct.isLimit fun k ↦ op (S (f k)))⟩⟩

/-- **Opposite of dual bases.** The dual basis `hS.homToDual c` of `S i ⟶ X` is a basis of
`op X ⟶ op (S i)`, and its dual basis in the opposite category is `c`, as a basis of
`op (S i) ⟶ op X`. -/
@[simp]
theorem homToDual_op {i : ι} {X : C} {κ : Type*} [Finite κ] (c : Module.Basis κ R (X ⟶ S i)) :
    hS.op.homToDual ((hS.homToDual c).map (opLinearEquiv R (S i) X)) =
      c.map (opLinearEquiv R X (S i)) := by
  classical
  refine DFunLike.coe_injective (hS.op.eq_homToDual fun j k ↦ ?_).symm
  simp only [Module.Basis.map_apply, opLinearEquiv_apply, ← op_comp, homToDual_comp]
  split_ifs <;> simp_all

end TauCeti.IsSplitSimpleFamily
