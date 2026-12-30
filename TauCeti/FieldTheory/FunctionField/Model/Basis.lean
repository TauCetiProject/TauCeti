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

/-- A model divisor has no base points, even when the coordinates span a proper subsystem. -/
@[simp]
theorem isBasePointFree_divisor : (x.divisor hF).IsBasePointFree := by
  rw [Divisor.isBasePointFree_iff_forall_exists_ord_eq hF]
  intro P
  obtain ⟨i, hi, hord⟩ := x.exists_coord_ord_eq hF P
  exact ⟨_, x.coords_mem_riemannRochSpace hF i, hi, hord⟩

/-- Among divisors with the same sections as the model divisor, equality with the
model divisor is equivalent to base-point-freeness. -/
theorem divisor_eq_iff_isBasePointFree
    (h : riemannRochSpace (x.divisor hF) = riemannRochSpace D) :
    x.divisor hF = D ↔ D.IsBasePointFree :=
  ⟨fun he => he ▸ x.isBasePointFree_divisor hF, fun hD =>
    le_antisymm ((x.isBasePointFree_divisor hF).le_of_riemannRochSpace_le h.le)
      (hD.le_of_riemannRochSpace_le h.ge)⟩

/-- The base divisor removed by the model is the fixed part of the complete linear system,
the greatest divisor contained in every effective representative of the class. -/
theorem sub_divisor_eq_fixedPart
    (h : riemannRochSpace (x.divisor hF) = riemannRochSpace D) :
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
  have hcoords := fun i => h.le (x.coords_mem_riemannRochSpace hF i)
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
    have hzX := h.ge hzD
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
    rw [← TauCeti.IntermediateField.adjoin_div_span_range, b.span_range_coe]
    exact hg

@[simp]
theorem coords_ofBasis (i) : (ofBasis D b hg).coords i = (b i : F) := (rfl)

/-- A basis model spans the original space of sections. -/
@[simp]
theorem coordSpan_ofBasis : (ofBasis D b hg).coordSpan = riemannRochSpace D := by
  rw [coordSpan_eq, funext (coords_ofBasis D b hg), b.span_range_coe]

/-- A basis gives a complete model even if the original divisor has base points. -/
@[simp]
theorem isComplete_ofBasis : (ofBasis D b hg).IsComplete hF :=
  (ofBasis D b hg).isComplete_of_coordSpan_eq hF (coordSpan_ofBasis D b hg)

end Basis

end TauCeti.FunctionField.Model
