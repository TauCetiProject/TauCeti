/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.DualBasis

/-!
# Split simple families in the opposite category

If `S` is a split simple family of an `R`-linear category `C`, the objects `op (S i)` form a split
simple family of `Cᵒᵖ`. A basis of `S i ⟶ X` is a basis of `op X ⟶ op (S i)`, and passing to the
opposite category exchanges a basis with its dual basis.

## Main definitions

* `TauCeti.opLinearEquiv`: morphisms `X ⟶ Y` are morphisms `op Y ⟶ op X`, linearly.

## Main results

* `TauCeti.IsSplitSimpleFamily.op`: the opposite of a split simple family.
* `TauCeti.IsSplitSimpleFamily.homToDual_op`: the dual basis of the opposite of the dual basis of
  `c` is the opposite of `c`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphisms `X ⟶ Y` of `C` are the morphisms `op Y ⟶ op X` of `Cᵒᵖ`, as a linear equivalence
with underlying map `Quiver.Hom.op`. -/
def opLinearEquiv (R : Type w) [Semiring R] [Linear R C] (X Y : C) :
    (X ⟶ Y) ≃ₗ[R] (op Y ⟶ op X) where
  toFun f := f.op
  invFun f := f.unop
  map_add' _ _ := op_add _ _ _
  map_smul' _ _ := Linear.op_smul _ _
  left_inv _ := Quiver.Hom.unop_op _
  right_inv _ := Quiver.Hom.op_unop _

@[simp]
theorem opLinearEquiv_apply (R : Type w) [Semiring R] [Linear R C] {X Y : C} (f : X ⟶ Y) :
    opLinearEquiv R X Y f = f.op := (rfl)

@[simp]
theorem opLinearEquiv_symm_apply (R : Type w) [Semiring R] [Linear R C] {X Y : C}
    (f : op Y ⟶ op X) : (opLinearEquiv R X Y).symm f = f.unop := (rfl)

namespace IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] [Linear R C] [HasFiniteBiproducts C] {ι : Type*} {S : ι → C}
  (hS : IsSplitSimpleFamily R S)
include hS

/-- The opposite of a split simple family is a split simple family of the opposite category. -/
protected theorem op : IsSplitSimpleFamily R fun i ↦ op (S i) where
  bijective_algebraMap i := by
    let e := End.linearEquiv (R := R) (X := S i) ≪≫ₗ opLinearEquiv R (S i) (S i) ≪≫ₗ
      (End.linearEquiv (R := R) (X := op (S i))).symm
    have he : ⇑(algebraMap R (End (op (S i)))) = e ∘ algebraMap R (End (S i)) := by
      funext r
      apply End.ext
      simp [e, End.algebraMap_asHom]
    rw [he]
    exact e.bijective.comp (hS.bijective_algebraMap i)
  homOrthogonal i j hij := by
    have := hS.homOrthogonal hij.symm
    exact (opLinearEquiv R (S j) (S i)).symm.injective.subsingleton
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X.unop
    -- `op` turns the biproduct, as a coproduct, into a product of the opposite objects.
    exact ⟨κ, inferInstance, f, ⟨e.op.symm ≪≫ (biproduct.isoCoproduct _).op.symm ≪≫
      opCoproductIsoProduct _ ≪≫ (biproduct.isoProduct _).symm⟩⟩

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

end IsSplitSimpleFamily

end TauCeti
