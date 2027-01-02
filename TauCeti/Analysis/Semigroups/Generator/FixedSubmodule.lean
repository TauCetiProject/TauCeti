/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Orbit.Continuity

/-!
# The fixed vectors of a semigroup and the kernel of its generator

For a strongly continuous semigroup `S` on a real normed space `X`, the vectors fixed by every
operator `S t` form a closed submodule
(`TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule`).
On a Banach space it is the kernel of the generator `A`: `S t x = x` for every `t ≥ 0` exactly
when `x ∈ D(A)` and `A x = 0`
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`). On
a real Hilbert space it admits an orthogonal projection, which is the long-time limit of a
symmetric contraction semigroup.

## Main definitions and results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule`: the submodule of vectors fixed
  by every `S t`, with `mem_fixedSubmodule_iff`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_fixedSubmodule`: it is closed.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.apply_eq_self_of_mem_graph_generator`: a vector of
  the kernel of the generator with a continuous orbit is fixed, on any normed space.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff_mem_graph_generator`:
  on a Banach space it is the kernel of the generator.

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

/-- A vector `x` of the kernel of the generator is fixed by the semigroup if its orbit `t ↦ S t x`
is continuous on `[0, ∞)`: the right derivative `S t (A x)` of the orbit vanishes. The continuity is
automatic on a Banach space
(`TauCeti.Semigroups.StronglyContinuousSemigroup.continuous_realOperator_apply`) and for a semigroup
with a growth bound
(`TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.continuous_realOperator_apply`). -/
theorem apply_eq_self_of_mem_graph_generator {x : X} (hx : (x, 0) ∈ S.generator.graph)
    (hc : ContinuousOn (fun t ↦ S.realOperator t x) (Ici 0)) (t : ℝ≥0) : S t x = x := by
  obtain ⟨⟨x, hxD⟩, rfl, hx0⟩ := (LinearPMap.mem_graph_iff _).1 hx
  rw [S.generator_domain] at hxD
  have h := constant_of_has_deriv_right_zero (b := (t : ℝ)) (hc.mono Icc_subset_Ici_self)
    (fun s hs ↦ by simpa only [hx0, ContinuousLinearMap.map_zero] using
      S.realOperator_hasDerivWithinAt_map_generator ⟨x, hxD⟩ hs.1) t ⟨t.coe_nonneg, le_rfl⟩
  simpa only [realOperator_coe, realOperator_zero_apply] using h

/-- **The fixed vectors are the kernel of the generator.** On a Banach space, `S t x = x` for every
`t ≥ 0` exactly when `x` lies in the domain of the generator `A` and `A x = 0`. -/
theorem mem_fixedSubmodule_iff_mem_graph_generator [CompleteSpace X] {x : X} :
    x ∈ S.fixedSubmodule ↔ (x, 0) ∈ S.generator.graph := by
  rw [mem_fixedSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h ↦
    S.apply_eq_self_of_mem_graph_generator h (S.continuous_realOperator_apply x).continuousOn⟩
  -- A fixed vector has vanishing difference quotients.
  rw [mem_graph_generator_iff_tendsto]
  refine tendsto_const_nhds.congr fun t ↦ ?_
  rw [realOperator_def, h, sub_self, smul_zero]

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
