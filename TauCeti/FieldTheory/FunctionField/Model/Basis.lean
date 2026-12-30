/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree
public import TauCeti.FieldTheory.FunctionField.Model.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Addition
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Models from complete linear systems

When the ratios of sections of a divisor `D` generate the function field, any basis of
`L(D)` gives a birational model. Its divisor is `D` minus the fixed part of the complete
linear system. Thus the original divisor is recovered exactly in the base-point-free case.
-/

public section

namespace TauCeti.FunctionField.Model

open AlgebraicGeometry _root_.IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
  (hF : IsFunctionField k F) (x : Model k F n) {D : Divisor k F}

/-- The coordinates of a complete model span all sections of its divisor. -/
def IsComplete : Prop := x.coordSpan = riemannRochSpace (x.divisor hF)

theorem isComplete_iff : x.IsComplete hF ↔ x.coordSpan = riemannRochSpace (x.divisor hF) :=
  Iff.rfl

/-- Common rescaling preserves completeness by transporting both spaces of sections. -/
theorem IsComplete.smul {x : Model k F n} {hF : IsFunctionField k F}
    (hx : x.IsComplete hF) (c : Fˣ) : (c • x).IsComplete hF := by
  rw [isComplete_iff, coordSpan_smul, (x.isComplete_iff hF).mp hx, divisor_smul]
  apply SetLike.coe_injective
  rw [Submodule.coe_pointwise_smul, ← Set.image_smul]
  simpa only [smul_eq_mul, div_eq_inv_mul, Units.val_inv_eq_inv_val, inv_inv, Divisor.principal_inv,
    sub_eq_add_neg] using image_div_riemannRochSpace hF c⁻¹ (x.divisor hF)

@[simp]
theorem isComplete_smul_iff (c : Fˣ) : (c • x).IsComplete hF ↔ x.IsComplete hF :=
  ⟨fun h => by simpa only [inv_smul_smul] using h.smul c⁻¹, fun h => h.smul c⟩

open scoped MatrixGroups in
@[simp]
theorem isComplete_smul_matrix_iff (A : GL (Fin (n + 1)) k) :
    (A • x).IsComplete hF ↔ x.IsComplete hF := by
  rw [isComplete_iff, coordSpan_smul_matrix, divisor_smul_matrix, isComplete_iff]

/-- A model divisor has no base points, even when the coordinates span a proper subsystem. -/
theorem isBasePointFree_divisor : (x.divisor hF).IsBasePointFree := by
  rw [Divisor.isBasePointFree_iff]
  intro P
  have hle := riemannRochSpace_mono (sub_le_self (x.divisor hF) (WeilDivisor.ofPoint_nonneg P))
  rw [Divisor.dim_lt_dim_iff_riemannRochSpace_lt hF hle]
  refine lt_of_le_not_ge hle fun h => ?_
  have hsub := (x.divisor_le_iff hF).mpr fun i => h (x.coords_mem_riemannRochSpace hF i)
  have hc := WeilDivisor.le_iff.mp hsub P
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hc
  omega

/-- If the coordinates span the sections of `D`, removing its base divisor leaves the
space of sections unchanged. -/
theorem isComplete_of_coordSpan_eq (h : x.coordSpan = riemannRochSpace D) :
    x.IsComplete hF := by
  have hle : x.divisor hF ≤ D := (x.divisor_le_iff hF).mpr (x.coordSpan_le_iff.mp h.le)
  exact (x.isComplete_iff hF).mpr (le_antisymm (x.coordSpan_le_riemannRochSpace hF)
    ((riemannRochSpace_mono hle).trans h.ge))

/-- The divisor cut out by a spanning family coincides with the original divisor precisely
when the complete linear system has no base points. -/
theorem divisor_eq_iff_isBasePointFree (h : x.coordSpan = riemannRochSpace D) :
    x.divisor hF = D ↔ D.IsBasePointFree := by
  refine ⟨fun he => he ▸ x.isBasePointFree_divisor hF, fun hD => ?_⟩
  exact le_antisymm ((x.divisor_le_iff hF).mpr (x.coordSpan_le_iff.mp h.le))
    (hD.le_of_riemannRochSpace_le (h.ge.trans (x.coordSpan_le_riemannRochSpace hF)))

/-- The base divisor removed by the model is the fixed part of the complete linear system,
the greatest divisor contained in every effective representative of the class. -/
theorem sub_divisor_eq_fixedPart (h : x.coordSpan = riemannRochSpace D) :
    D - x.divisor hF = WeilDivisor.fixedPart ((Place.orderSystem hF).completeLinearSystem D)
      (fun _ => (Place.orderSystem hF).nonneg_of_mem_completeLinearSystem) := by
  let S := Place.orderSystem hF
  have hmem (z : Fˣ) (hz : (z : F) ∈ riemannRochSpace D) :
      Divisor.principal hF z + D ∈ S.completeLinearSystem D := by
    have he : 0 ≤ D + S.principalDivisor (Additive.ofMul z) := by
      rw [Divisor.principalDivisor_eq, toMul_ofMul, add_comm]
      exact (mem_riemannRochSpace_units_iff hF).mp hz
    simpa only [S, Divisor.principalDivisor_eq, toMul_ofMul, add_comm D] using
      S.add_principalDivisor_mem_completeLinearSystem D (Additive.ofMul z) he
  have hcoords := x.coordSpan_le_iff.mp h.le
  obtain ⟨j, hj⟩ := Function.ne_iff.mp x.coords_ne_zero
  have hne : (S.completeLinearSystem D).Nonempty :=
    ⟨_, hmem (Units.mk0 _ hj) (hcoords j)⟩
  apply le_antisymm
  · rw [WeilDivisor.le_fixedPart_iff hne]
    intro E hE
    obtain ⟨he, z, hz⟩ := S.mem_completeLinearSystem_iff_exists_principalDivisor.mp hE
    rw [Divisor.principalDivisor_eq, add_comm] at hz
    rw [hz] at he ⊢
    have hzD := (mem_riemannRochSpace_units_iff hF (z := z.toMul) (D := D)).mpr he
    have hzX := x.coordSpan_le_riemannRochSpace hF (h.ge hzD)
    rw [mem_riemannRochSpace_units_iff hF] at hzX
    exact sub_le_iff_le_add.mpr (by rw [add_right_comm]; exact le_add_of_nonneg_left hzX)
  · rw [le_sub_comm, divisor_le_iff]
    intro i
    by_cases hi : x.coords i = 0
    · rw [hi]
      exact zero_mem _
    let z := Units.mk0 _ hi
    have hle := WeilDivisor.fixedPart_le (fun _ => S.nonneg_of_mem_completeLinearSystem)
      (hmem z (hcoords i))
    apply (mem_riemannRochSpace_units_iff hF (z := z)).mpr
    rw [← add_sub_assoc, sub_nonneg]
    exact hle

section Basis

variable (D : Divisor k F) (b : Module.Basis (Fin (n + 1)) k (riemannRochSpace D))
  (hg : adjoin k {z : F | ∃ a ∈ riemannRochSpace D,
    ∃ c ∈ riemannRochSpace D, c ≠ 0 ∧ z = a / c} = ⊤)

/-- The birational model associated to a basis of a complete linear system whose section
ratios generate the function field. The basis index determines the ambient dimension. -/
noncomputable def ofBasis : Model k F n where
  coords i := b i
  coords_ne_zero := fun he => b.ne_zero 0 (Submodule.coe_eq_zero.mp (congrFun he 0))
  generates := by
    rw [← adjoin_div_span_range, b.span_range_coe]
    exact hg

@[simp]
theorem coords_ofBasis (i) : (ofBasis D b hg).coords i = (b i : F) := (rfl)

/-- A basis model spans the original space of sections. -/
@[simp]
theorem coordSpan_ofBasis : (ofBasis D b hg).coordSpan = riemannRochSpace D := by
  rw [coordSpan_eq, funext (coords_ofBasis D b hg), b.span_range_coe]

/-- A basis gives a complete model even if the original divisor has base points. -/
theorem isComplete_ofBasis : (ofBasis D b hg).IsComplete hF :=
  (ofBasis D b hg).isComplete_of_coordSpan_eq hF (coordSpan_ofBasis D b hg)

end Basis

end TauCeti.FunctionField.Model
