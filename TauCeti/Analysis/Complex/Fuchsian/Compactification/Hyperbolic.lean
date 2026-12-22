/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq

import TauCeti.Analysis.Complex.Fuchsian.Elliptic.TorsionFree

/-!
# Hyperbolic elements of compact Fuchsian quotients

A parabolic element gives a cusp orbit, which compactness of the upper-half-plane quotient
excludes. Discreteness and torsion-freeness exclude elliptic elements, so every nonidentity
element of a discrete torsion-free subgroup with compact quotient is hyperbolic.

## Main declarations

* `Subgroup.not_isParabolic_of_mem_of_compactSpace` excludes parabolic elements in discrete
  subgroups with compact quotient.
* `Subgroup.four_lt_traceSq_of_mem_of_compactSpace` gives the strict squared trace bound for
  nonidentity elements when the subgroup is also torsion-free.

## References

* Yoichi Imayoshi and Masahiko Taniguchi, *An Introduction to Teichmüller Spaces*, Springer,
  1992, Lemma 2.11 and Theorem 2.22. [Book](https://doi.org/10.1007/978-4-431-68174-8)
* The class exclusion argument follows the disc action result
  `FuchsianDisc.hyperbolic_of_compact_quotient` in lean-low-dimensional-topology.
  [Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/CompactFuchsianQuotient.lean#L33)
  [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Matrix.ProjectiveSpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- A discrete subgroup with compact upper-half-plane quotient contains no parabolic elements. -/
theorem not_isParabolic_of_mem_of_compactSpace (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)] {g : PSL(2, ℝ)} (hg : g ∈ Γ) :
    ¬ IsParabolic g := by
  intro hpar
  have hc : Γ.IsCuspPoint (parabolicFixedPoint g) :=
    isCuspPoint_iff_exists_parabolicFixedPoint_eq.mpr ⟨⟨g, hg⟩, hpar, rfl⟩
  exact (CompactifiedQuotient.isEmpty_cuspOrbit_of_compactSpace (Γ := Γ)).false
    (Γ.cuspOrbitMk ⟨_, mem_cuspPoints.mpr hc⟩)

/-- Every nonidentity element of a discrete torsion-free subgroup with compact upper-half-plane
quotient is hyperbolic, expressed by its squared trace exceeding four. -/
theorem four_lt_traceSq_of_mem_of_compactSpace (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] [CompactSpace (orbitRel.Quotient Γ ℍ)]
    {g : PSL(2, ℝ)} (hg : g ∈ Γ) (hne : g ≠ 1) : 4 < traceSq g := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  apply (four_lt_traceSq_mk_iff A).mpr
  refine lt_of_le_of_ne (Γ.two_le_abs_trace_of_mem_of_isMulTorsionFree hg) ?_
  intro htrace
  have hsq : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
    rw [← sq_abs, ← htrace]
    norm_num
  exact (eq_one_or_isParabolic_of_trace_sq_eq_four hsq).elim
    hne (Γ.not_isParabolic_of_mem_of_compactSpace hg)

end Subgroup
