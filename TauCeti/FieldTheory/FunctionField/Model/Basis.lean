/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree
public import TauCeti.FieldTheory.FunctionField.Model.Basic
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

private theorem riemannRochSpace_divisor_of_coordSpan_eq
    (h : x.coordSpan = riemannRochSpace D) :
    riemannRochSpace (x.divisor hF) = riemannRochSpace D := by
  rw [← (x.isComplete_iff hF).mp (x.isComplete_of_coordSpan_eq hF h), h]

/-- When the coordinates span the sections of `D`, the model divisor equals `D` exactly
when `D` is base-point-free. -/
theorem divisor_eq_iff_isBasePointFree
    (h : x.coordSpan = riemannRochSpace D) :
    x.divisor hF = D ↔ D.IsBasePointFree :=
  (x.isBasePointFree_divisor hF).eq_iff_isBasePointFree
    (x.riemannRochSpace_divisor_of_coordSpan_eq hF h)

/-- When the coordinates span the sections of `D`, the model removes exactly the fixed
part of the complete linear system. -/
theorem sub_divisor_eq_fixedPart
    (h : x.coordSpan = riemannRochSpace D) :
    D - x.divisor hF = WeilDivisor.fixedPart ((Place.orderSystem hF).completeLinearSystem D)
      (fun _ => (Place.orderSystem hF).nonneg_of_mem_completeLinearSystem) :=
  (x.isBasePointFree_divisor hF).sub_eq_fixedPart hF
    (x.riemannRochSpace_divisor_of_coordSpan_eq hF h)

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
  rw [coordSpan_def, funext (coords_ofBasis D b hg), b.span_range_coe]

/-- A basis gives a complete model even if the original divisor has base points. -/
@[simp]
theorem isComplete_ofBasis : (ofBasis D b hg).IsComplete hF :=
  (ofBasis D b hg).isComplete_of_coordSpan_eq hF (coordSpan_ofBasis D b hg)

end Basis

end TauCeti.FunctionField.Model
