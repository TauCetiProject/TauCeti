/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic
import TauCeti.Data.ZMod.Two

/-!
# Square-zero cycles in hyperbolic planes

The hyperbolic plane and its orthogonal sum with itself admit square-zero cycles of lengths
one and two, respectively.
-/

public section

namespace TauCeti.IntegralLattice

/-- A single vector `e₁` in `U` forms a square-zero cycle of length `1` (`D_0² = 0`). -/
noncomputable def hyperbolicPlaneCycle : SquareZeroCycle hyperbolicPlane 1 where
  comp _ := hyperbolicPlaneBasis 0
  integralForm_comp i j := by
    fin_cases i; fin_cases j; rw [integralForm_hyperbolicPlaneBasis_apply]; decide
  isPrimitive_sum := by simpa using (hyperbolicPlaneBasis.isPrimitive 0)

/-- The sole component of the cycle in `U` is the first hyperbolic basis vector. -/
@[simp] theorem hyperbolicPlaneCycle_comp (i : ZMod 1) :
    hyperbolicPlaneCycle.comp i = hyperbolicPlaneBasis 0 := (rfl)

/-- In `U ⊕ U`, `(0, e₂ - f₂)` and `(e₁, f₂ - e₂)` form a square-zero cycle of length `2`. -/
noncomputable def doubleHyperbolicPlaneCycle :
    SquareZeroCycle (hyperbolicPlane.orthogonalSum hyperbolicPlane) 2 :=
  let e := hyperbolicPlaneBasis 0; let f := hyperbolicPlaneBasis 1
  let v0 := orthogonalSumInr hyperbolicPlane hyperbolicPlane (e - f)
  let v1 := orthogonalSumInl hyperbolicPlane hyperbolicPlane e +
    orthogonalSumInr hyperbolicPlane hyperbolicPlane (f - e)
  { comp := fun i ↦ if i = 0 then v0 else v1
    integralForm_comp i j := by
      rcases i.eq_zero_or_eq_one with rfl | rfl <;>
        rcases j.eq_zero_or_eq_one with rfl | rfl <;>
        simp +decide [v0, v1, e, f, integralForm_orthogonalSum]
    isPrimitive_sum := by
      have hsum : (∑ i : ZMod 2, if i = 0 then v0 else v1) =
          orthogonalSumInl hyperbolicPlane hyperbolicPlane e := by
        simp only [ZMod.sum_univ_two, v0, v1, map_sub, ite_true, one_ne_zero, ite_false]
        abel
      rw [hsum]
      exact isPrimitive_def.mpr
        ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane hyperbolicPlane), by
          simp [e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]⟩ }

/-- The first component of the cycle in `U ⊕ U` is `(0, e₂ - f₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_zero :
    doubleHyperbolicPlaneCycle.comp 0 =
      orthogonalSumInr hyperbolicPlane hyperbolicPlane
        (hyperbolicPlaneBasis 0 - hyperbolicPlaneBasis 1) := by
  simp [doubleHyperbolicPlaneCycle]

/-- The second component of the cycle in `U ⊕ U` is `(e₁, f₂ - e₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_one :
    doubleHyperbolicPlaneCycle.comp 1 =
      orthogonalSumInl hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 0) +
        orthogonalSumInr hyperbolicPlane hyperbolicPlane
          (hyperbolicPlaneBasis 1 - hyperbolicPlaneBasis 0) := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [doubleHyperbolicPlaneCycle, h]

end TauCeti.IntegralLattice
