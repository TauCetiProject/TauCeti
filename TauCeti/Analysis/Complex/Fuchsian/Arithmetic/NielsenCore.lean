/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.Analysis.Complex.Fuchsian.NielsenCore

/-!
# Limit sets and Nielsen cores of finite-index modular groups

The cusp points of a finite-index subgroup of `SL(2, ℤ)`, acting through its effective image in
`PSL(2, ℝ)`, are the rational points of the ideal boundary `∂ℍ = OnePoint ℝ`, together with `∞`.
They are dense, and cusp points are limit points, so the limit set of such a group is the whole
circle: it is a Fuchsian group of the first kind. Its Nielsen hull is therefore the whole upper
half-plane, and its coarse Nielsen core is the whole quotient, with no boundary. At level one this
is the full modular group, whose quotient has no funnels.

## Main statements

* `Subgroup.dense_setOf_isCuspPoint_map_sl2zToPSL2R`: the cusp points are dense.
* `Subgroup.limitSet_map_sl2zToPSL2R`: the limit set is the whole ideal boundary.
* `Subgroup.nielsenCore_map_sl2zToPSL2R`: the coarse Nielsen core is the whole quotient.
* `TauCeti.ModularGroup.limitSet_psl2zToPSL2RRange`,
  `TauCeti.ModularGroup.nielsenCore_psl2zToPSL2RRange`: the same for the effective level-one group.

## References

* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §§3.4 and 4.5 (groups of the first kind).
* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990, §2 (the Nielsen region of a group of the first kind).
-/

public section

open Set
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- The cusp points of the effective image of a finite-index subgroup of `SL(2, ℤ)` are dense in
the ideal boundary: they are the rational points and `∞`. -/
theorem dense_setOf_isCuspPoint_map_sl2zToPSL2R :
    Dense {c | (H.map sl2zToPSL2R).IsCuspPoint c} := by
  have hcusp : {c | (H.map sl2zToPSL2R).IsCuspPoint c} = range (OnePoint.map Rat.cast) :=
    Set.ext H.isCuspPoint_map_sl2zToPSL2R_iff_rat
  rw [hcusp]
  refine Dense.mono ?_ (OnePoint.denseRange_coe.comp Rat.denseRange_cast OnePoint.continuous_coe)
  rintro _ ⟨q, rfl⟩
  exact ⟨q, rfl⟩

/-- **A finite-index modular group is of the first kind**: the limit set of the effective image
of a finite-index subgroup of `SL(2, ℤ)` is the whole ideal boundary. -/
theorem limitSet_map_sl2zToPSL2R : (H.map sl2zToPSL2R).limitSet = univ :=
  limitSet_eq_univ_of_dense_setOf_isCuspPoint H.dense_setOf_isCuspPoint_map_sl2zToPSL2R

/-- The coarse Nielsen core of the effective image of a finite-index subgroup of `SL(2, ℤ)` is the
whole quotient of the upper half-plane. -/
theorem nielsenCore_map_sl2zToPSL2R : (H.map sl2zToPSL2R).nielsenCore = univ :=
  (nielsenCore_eq_univ_iff _).2 H.limitSet_map_sl2zToPSL2R

end Subgroup

namespace TauCeti.ModularGroup

/-- **The limit set of the modular group is the whole circle**: the effective level-one group
`PSL(2, ℤ) ≤ PSL(2, ℝ)` is of the first kind. -/
theorem limitSet_psl2zToPSL2RRange : psl2zToPSL2R.range.limitSet = univ := by
  rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R, MonoidHom.range_eq_map]
  exact Subgroup.limitSet_map_sl2zToPSL2R ⊤

/-- The coarse Nielsen core of the effective level-one group is the whole modular quotient. -/
theorem nielsenCore_psl2zToPSL2RRange : psl2zToPSL2R.range.nielsenCore = univ :=
  (Subgroup.nielsenCore_eq_univ_iff _).2 limitSet_psl2zToPSL2RRange

end TauCeti.ModularGroup
