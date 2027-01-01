/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BoundaryStabilizer.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Cusp.Basic
public import TauCeti.MeasureTheory.Group.Lattice
import TauCeti.MeasureTheory.Group.Lattice.Map
import TauCeti.Topology.Algebra.Group.ContinuousAut.ClosedSubgroup

/-!
# Cusp points and the Heisenberg groups of boundary points

Let `Γ` be a subgroup of `PU(1, q)` and let `N_b` be the Heisenberg group of a boundary point `b`
(`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.heisenbergSubgroup`). The nontrivial elements of
`N_b` are parabolic and fix `b`. So `b` is a cusp point of `Γ` if `Γ ∩ N_b` is not trivial, in
particular if `Γ ∩ N_b` is a lattice in `N_b`. This condition is transported to conjugate subgroups:
`g Γ g⁻¹ ∩ N_(g • b)` is a lattice in `N_(g • b)` exactly when `Γ ∩ N_b` is one in `N_b`. In
particular, it depends only on the `Γ`-orbit of `b`.

## Main results

* `Subgroup.isBallCuspPoint_of_inf_heisenbergSubgroup_ne_bot`: a criterion for cusp points.
* `Subgroup.IsLattice.inf_heisenbergSubgroup_ne_bot`: if `Γ ∩ N_b` is a lattice in `N_b`, it is not
  trivial.
* `Subgroup.isLattice_subgroupOf_heisenbergSubgroup_smul_iff_of_conjAct_smul_eq`: transport of the
  lattice condition to a conjugate subgroup.
* `Subgroup.isLattice_subgroupOf_heisenbergSubgroup_smul_iff`: invariance under `Γ`.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open MeasureTheory Metric TauCeti TauCeti.Matrix
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
open scoped Pointwise

namespace Subgroup

variable {q : Type*} [Fintype q] [DecidableEq q]
  {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
  {b : sphere (0 : EuclideanSpace ℂ q) 1}

/-- A point whose Heisenberg group meets `Γ` nontrivially is a cusp point of `Γ`. -/
theorem isBallCuspPoint_of_inf_heisenbergSubgroup_ne_bot (h : Γ ⊓ heisenbergSubgroup b ≠ ⊥) :
    Γ.IsBallCuspPoint b := by
  obtain ⟨γ, ⟨hγ, hγb⟩, h1⟩ := Γ ⊓ heisenbergSubgroup b |>.bot_or_exists_ne_one.resolve_left h
  exact isBallCuspPoint_iff.2
    ⟨γ, hγ, isParabolic_of_mem_heisenbergSubgroup hγb h1, smul_eq_of_mem_heisenbergSubgroup hγb⟩

section Lattice

variable [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]

/-- If `Γ` meets the Heisenberg group of `b` in a lattice, then it meets it nontrivially. -/
theorem IsLattice.inf_heisenbergSubgroup_ne_bot {μ : Measure (heisenbergSubgroup b)}
    (h : (Γ.subgroupOf (heisenbergSubgroup b)).IsLattice μ) : Γ ⊓ heisenbergSubgroup b ≠ ⊥ := by
  intro hbot
  have hinf := h.infinite
  rw [subgroupOf_eq_bot.2 (disjoint_iff.2 hbot)] at hinf
  exact not_finite (⊥ : Subgroup (heisenbergSubgroup b))

/-- **The lattice condition for conjugate subgroups.** If `Γ' = g Γ g⁻¹`, then `Γ'` meets the
Heisenberg group of `g • b` in a lattice exactly when `Γ` meets that of `b` in a lattice. The Haar
measures on the two groups are arbitrary. -/
theorem isLattice_subgroupOf_heisenbergSubgroup_smul_iff_of_conjAct_smul_eq
    {Γ' : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
    {g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} (h : ConjAct.toConjAct g • Γ = Γ')
    {μ : Measure (heisenbergSubgroup b)} [μ.IsHaarMeasure]
    {ν : Measure (heisenbergSubgroup (g • b))} [ν.IsHaarMeasure] :
    (Γ'.subgroupOf (heisenbergSubgroup (g • b))).IsLattice ν ↔
      (Γ.subgroupOf (heisenbergSubgroup b)).IsLattice μ := by
  let f : heisenbergSubgroup b ≃ₜ* heisenbergSubgroup (g • b) :=
    ContinuousAut.conjOfSubgroups g fun x ↦ by
      rw [← conjAct_smul_heisenbergSubgroup, mem_conjAct_smul_iff]
  have hmap : (Γ.subgroupOf (heisenbergSubgroup b)).map
      (f : heisenbergSubgroup b →* heisenbergSubgroup (g • b)) =
        Γ'.subgroupOf (heisenbergSubgroup (g • b)) := by
    ext δ
    obtain ⟨δ, rfl⟩ := f.surjective δ
    rw [mem_subgroupOf, ContinuousAut.coe_conjOfSubgroups_apply, eq_conjAct_smul_iff.1 h.symm]
    exact (mem_map_iff_mem f.injective).trans mem_subgroupOf
  rw [← hmap]
  exact f.isLattice_map_iff

/-- Whether `Γ` meets the Heisenberg group of `b` in a lattice depends only on the `Γ`-orbit of `b`.
The Haar measures on the two groups are arbitrary. -/
theorem isLattice_subgroupOf_heisenbergSubgroup_smul_iff
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} (hγ : γ ∈ Γ)
    {μ : Measure (heisenbergSubgroup b)} [μ.IsHaarMeasure]
    {ν : Measure (heisenbergSubgroup (γ • b))} [ν.IsHaarMeasure] :
    (Γ.subgroupOf (heisenbergSubgroup (γ • b))).IsLattice ν ↔
      (Γ.subgroupOf (heisenbergSubgroup b)).IsLattice μ :=
  isLattice_subgroupOf_heisenbergSubgroup_smul_iff_of_conjAct_smul_eq
    (conjAct_pointwise_smul_eq_self (Γ.le_normalizer hγ))

end Lattice

end Subgroup
