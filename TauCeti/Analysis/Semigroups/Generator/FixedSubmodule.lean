/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Orbit.Continuity

/-!
# The fixed vectors of a semigroup and the kernel of its generator

For a strongly continuous semigroup `S` on a real normed space `X`, the vectors fixed by every
operator `S t` form a closed submodule
(`TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule`). On a Banach space it is the
kernel of the generator `A`: `S t x = x` for every `t ≥ 0` exactly when `x ∈ D(A)` and `A x = 0`
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`).
Completeness only serves to make the orbits continuous, so a growth bound can replace it
(`TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.mem_fixedSubmodule_iff_mem_graph_generator`).
On a real Hilbert space it admits an orthogonal projection, which is the long-time limit of a
symmetric contraction semigroup.

## Main definitions and results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule`: the submodule of vectors fixed
  by every `S t`, with `mem_fixedSubmodule_iff`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_fixedSubmodule`: it is closed.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`:
  on a Banach space it is the kernel of the generator.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.mem_fixedSubmodule_iff_mem_graph_generator`:
  the same on a normed space, for a semigroup with a growth bound.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, Lemma II.1.3 (the orbit of a vector of the generator domain is differentiable, with
  derivative `S t (A x)`).
-/

public section

noncomputable section

open Set
open scoped NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X)

/-- The submodule of vectors fixed by every operator `S t` of a strongly continuous semigroup. On a
Banach space it is the kernel of the generator
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`). -/
def fixedSubmodule : Submodule ℝ X :=
  ⨅ t : ℝ≥0, LinearMap.fixedSubmodule (S t : X →ₗ[ℝ] X)

/-- Membership in `fixedSubmodule` means being fixed by `S t` at every time `t ≥ 0`. -/
@[simp]
theorem mem_fixedSubmodule_iff {x : X} : x ∈ S.fixedSubmodule ↔ ∀ t : ℝ≥0, S t x = x := by
  simp [fixedSubmodule, LinearMap.mem_fixedSubmodule_iff]

/-- The vectors fixed by a strongly continuous semigroup form a closed submodule. -/
theorem isClosed_fixedSubmodule : IsClosed (S.fixedSubmodule : Set X) := by
  have h : (S.fixedSubmodule : Set X) = {x : X | ∀ t : ℝ≥0, S t x = x} := by
    ext x
    simp
  rw [h]
  exact S.isClosed_common_fixed_set

/-- **The fixed vectors are the kernel of the generator**, for a semigroup with a growth bound on a
normed space: `S t x = x` for every `t ≥ 0` exactly when `x` lies in the domain of the generator `A`
and `A x = 0`. -/
theorem HasGrowthBound.mem_fixedSubmodule_iff_mem_graph_generator
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M) {x : X} :
    x ∈ S.fixedSubmodule ↔ (x, 0) ∈ S.generator.graph := by
  rw [mem_fixedSubmodule_iff, mem_graph_generator_iff_tendsto]
  constructor
  · -- A fixed vector has vanishing difference quotients.
    intro h
    refine tendsto_const_nhds.congr fun t ↦ ?_
    rw [realOperator_def, h, sub_self, smul_zero]
  · -- A vector in the kernel has a constant orbit: its right derivative `S t (A x)` vanishes.
    intro h
    have hx : x ∈ S.domain := (S.mem_domain_iff_tendsto x).2 ⟨0, h⟩
    have hAx : S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩ = 0 :=
      S.generator_eq_of_tendsto hx h
    intro t
    have hconst := constant_of_has_deriv_right_zero
      ((hb.continuous_realOperator_apply x).continuousOn (s := Icc 0 (t : ℝ)))
      (fun s hs ↦ by
        simpa only [hAx, ContinuousLinearMap.map_zero] using
          S.realOperator_hasDerivWithinAt_map_generator ⟨x, hx⟩ hs.1)
      t ⟨t.zero_le_coe, le_rfl⟩
    simpa only [realOperator_coe, realOperator_zero_apply] using hconst

/-- **The fixed vectors are the kernel of the generator.** On a Banach space, `S t x = x` for every
`t ≥ 0` exactly when `x` lies in the domain of the generator `A` and `A x = 0`. -/
theorem mem_fixedSubmodule_iff_mem_graph_generator [CompleteSpace X] {x : X} :
    x ∈ S.fixedSubmodule ↔ (x, 0) ∈ S.generator.graph := by
  obtain ⟨_, _, hb⟩ := S.existsGrowthBound
  exact hb.mem_fixedSubmodule_iff_mem_graph_generator

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The fixed vectors of a strongly continuous semigroup on a real Hilbert space admit an
orthogonal projection. -/
instance hasOrthogonalProjection_fixedSubmodule (S : StronglyContinuousSemigroup H) :
    S.fixedSubmodule.HasOrthogonalProjection :=
  have := S.isClosed_fixedSubmodule.completeSpace_coe
  inferInstance

end Hilbert

end TauCeti.Semigroups.StronglyContinuousSemigroup
