/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Neat
public import TauCeti.MeasureTheory.Group.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.MeasureTheory.Group.Lattice.Commensurable
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Neat lattices in `PU(p, q)`

A finitely generated lattice in `PU(p, q)` over `ℂ` has a normal subgroup of finite index which is
neat (`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsNeat`), and which is again a lattice since
its index is finite. If the lattice is uniform, so is the subgroup. A neat subgroup is torsion
free, so a neat discrete subgroup of `PU(1, q)` acts freely on the open unit ball `B`. Hence the
quotient of `B` by a finitely generated lattice is the quotient, by a finite group, of the quotient
of `B` by a lattice acting freely.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `IsNeat.isCancelSMul_ball`: a neat discrete subgroup of `PU(1, q)` acts freely on the ball.
* `exists_normal_finiteIndex_isNeat_isLattice`, `exists_normal_finiteIndex_isNeat_isUniformLattice`:
  a finitely generated (uniform) lattice in `PU(p, q)` contains a neat (uniform) lattice as a normal
  subgroup of finite index.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1 and §4.8.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 3.3.
-/

public section

open MeasureTheory Metric

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- **A neat discrete subgroup of `PU(1, q)` acts freely on the open unit ball.** -/
theorem IsNeat.isCancelSMul_ball {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
    [DiscreteTopology Γ] (h : IsNeat Γ) : IsCancelSMul Γ (ball (0 : EuclideanSpace ℂ q) 1) :=
  have := h.isMulTorsionFree
  isCancelSMul_ball_of_isMulTorsionFree Γ

variable [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup p q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup p q ℂ)]
  {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup p q ℂ)}
  {μ : Measure (ProjectiveIndefiniteUnitaryGroup p q ℂ)}

/-- **Finitely generated lattices in `PU(p, q)` are virtually neat**: such a lattice contains a neat
lattice as a normal subgroup of finite index. -/
theorem exists_normal_finiteIndex_isNeat_isLattice (hΓ : Γ.IsLattice μ) (hfg : Γ.FG) :
    ∃ Γ' ≤ Γ, (Γ'.subgroupOf Γ).Normal ∧ (Γ'.subgroupOf Γ).FiniteIndex ∧ IsNeat Γ' ∧
      Γ'.IsLattice μ := by
  obtain ⟨Γ', hle, hnormal, hindex, hneat⟩ := exists_normal_finiteIndex_isNeat hfg
  have := Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hindex
  exact ⟨Γ', hle, hnormal, hindex, hneat, hΓ.of_le hle⟩

/-- **Finitely generated uniform lattices in `PU(p, q)` are virtually neat**: such a lattice
contains a neat uniform lattice as a normal subgroup of finite index. -/
theorem exists_normal_finiteIndex_isNeat_isUniformLattice (hΓ : Γ.IsUniformLattice μ)
    (hfg : Γ.FG) :
    ∃ Γ' ≤ Γ, (Γ'.subgroupOf Γ).Normal ∧ (Γ'.subgroupOf Γ).FiniteIndex ∧ IsNeat Γ' ∧
      Γ'.IsUniformLattice μ := by
  obtain ⟨Γ', hle, hnormal, hindex, hneat⟩ := exists_normal_finiteIndex_isNeat hfg
  have hrel := Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hindex
  have hcomm : Subgroup.Commensurable Γ' Γ :=
    ⟨hrel, Subgroup.isFiniteRelIndex_of_le_right Γ hle⟩
  exact ⟨Γ', hle, hnormal, hindex, hneat, hcomm.isUniformLattice_iff.mpr hΓ⟩

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
