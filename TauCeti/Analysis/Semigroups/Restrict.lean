/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Restricting a strongly continuous semigroup to an invariant subspace

Let `S` be a strongly continuous semigroup on a normed space `X` and let `K` be a subspace of `X`
with `S t K ⊆ K` for every `t ≥ 0`. The restrictions of the operators `S t` to `K` form a strongly
continuous semigroup on `K`, the *subspace semigroup*. If `A` is the generator of `S`, the generator
of the subspace semigroup is the *part* of `A` in `K`: its graph consists of the pairs of elements
of `K` in the graph of `A`. If `K` is closed, `A x` lies in `K` for every `x ∈ D(A) ∩ K`, so the
domain of the part of `A` in `K` is the whole of `D(A) ∩ K`.

This is how an evolution equation is restricted to a closed linear constraint that its flow
preserves. For example, the Stokes semigroup is the restriction of the heat semigroup to the
divergence-free vector fields.

## Main definitions and results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.restrict`: the subspace semigroup, and
  `TauCeti.Semigroups.ContractionSemigroup.restrict`: the subspace semigroup of a contraction
  semigroup is a contraction semigroup.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_graph_generator_restrict_iff`: the generator
  of the subspace semigroup is the part of `A` in `K`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_of_mem_graph_generator`: if `K` is closed,
  `A` maps `D(A) ∩ K` into `K`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_restrict_iff`: if `K` is closed, the
  domain of the generator of the subspace semigroup is `D(A) ∩ K`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Section II.2.3 (subspace semigroups and the part of a generator in a subspace).
-/

public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Submodule ℝ X}

namespace StronglyContinuousSemigroup

/-- The **subspace semigroup**: the restriction of a strongly continuous semigroup `S` to a
subspace `K` that every `S t` maps into itself. -/
def restrict (S : StronglyContinuousSemigroup X) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K) :
    StronglyContinuousSemigroup K where
  toFun t := (S t).restrict (hK t)
  map_zero' := by
    ext x
    simp
  map_add' s t := by
    ext x
    simp
  continuousAt_zero' x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 (S.continuousAt_zero (x : X))

variable (S : StronglyContinuousSemigroup X) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K)

/-- The operators of the subspace semigroup are the restrictions of those of `S`.

This is not a `simp` lemma: the simp normal form evaluates the subspace semigroup by
`TauCeti.Semigroups.StronglyContinuousSemigroup.coe_restrict_apply`. -/
theorem restrict_apply (t : ℝ≥0) : S.restrict hK t = (S t).restrict (hK t) :=
  (rfl)

/-- The operators of the subspace semigroup act as those of `S`. -/
@[simp]
theorem coe_restrict_apply (t : ℝ≥0) (x : K) : (S.restrict hK t x : X) = S t x :=
  (rfl)

/-- In real time the subspace semigroup is the restriction of `S` as well. -/
@[simp]
theorem coe_realOperator_restrict_apply (t : ℝ) (x : K) :
    ((S.restrict hK).realOperator t x : X) = S.realOperator t x := by
  rw [realOperator_def, realOperator_def, coe_restrict_apply]

/-- **The generator of a subspace semigroup is the part of the generator in the subspace.** For
`x, y ∈ K`, the generator of `S.restrict hK` sends `x` to `y` if and only if the generator of `S`
does. -/
theorem mem_graph_generator_restrict_iff {x y : K} :
    (x, y) ∈ (S.restrict hK).generator.graph ↔ ((x : X), (y : X)) ∈ S.generator.graph := by
  rw [mem_graph_generator_iff_tendsto, mem_graph_generator_iff_tendsto,
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  simp [Function.comp_def]

/-- A vector of the domain of the generator of a subspace semigroup lies in the domain of the
generator of `S`. If the subspace is closed, the converse holds
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_restrict_iff`). -/
theorem coe_mem_domain_of_mem_domain_restrict {x : K} (hx : x ∈ (S.restrict hK).domain) :
    (x : X) ∈ S.domain := by
  rw [← generator_domain] at hx ⊢
  exact LinearPMap.mem_domain_of_mem_graph
    ((S.mem_graph_generator_restrict_iff hK).1 (LinearPMap.mem_graph _ ⟨x, hx⟩))

/-- On its domain, the generator of a subspace semigroup agrees with the generator of `S`. -/
theorem coe_generator_restrict_apply {x : K} (hx : x ∈ (S.restrict hK).domain) :
    ((S.restrict hK).generator ⟨x, by rw [generator_domain]; exact hx⟩ : X) =
      S.generator ⟨x, by
        rw [generator_domain]
        exact S.coe_mem_domain_of_mem_domain_restrict hK hx⟩ := by
  rw [← generator_domain] at hx
  exact (LinearPMap.image_iff _).2
    ((S.mem_graph_generator_restrict_iff hK).1 (LinearPMap.mem_graph _ ⟨x, hx⟩))

/-- **The generator preserves closed invariant subspaces.** If `K` is closed and every `S t` maps
`K` into itself, then the generator of `S` sends the elements of its domain that lie in `K` to
elements of `K`. -/
theorem mem_of_mem_graph_generator (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K)
    (hKc : IsClosed (K : Set X)) {x y : X} (h : (x, y) ∈ S.generator.graph) (hx : x ∈ K) :
    y ∈ K := by
  refine hKc.mem_of_tendsto (S.mem_graph_generator_iff_tendsto.1 h)
    (Eventually.of_forall fun t ↦ K.smul_mem _ (K.sub_mem ?_ hx))
  rw [realOperator_def]
  exact hK _ _ hx

/-- **The domain of the generator of a subspace semigroup.** If `K` is closed, an element of `K`
lies in the domain of the generator of `S.restrict hK` if and only if it lies in the domain of the
generator of `S`. -/
theorem mem_domain_restrict_iff (hKc : IsClosed (K : Set X)) {x : K} :
    x ∈ (S.restrict hK).domain ↔ (x : X) ∈ S.domain := by
  refine ⟨S.coe_mem_domain_of_mem_domain_restrict hK, fun hx ↦ ?_⟩
  rw [← generator_domain] at hx ⊢
  obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.1 hx
  exact LinearPMap.mem_domain_of_mem_graph
    (y := ⟨y, S.mem_of_mem_graph_generator hK hKc hy x.property⟩)
    ((S.mem_graph_generator_restrict_iff hK).2 hy)

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- The **subspace semigroup** of a contraction semigroup `S`: its restriction to a subspace `K`
that every `S t` maps into itself, which is again a contraction semigroup. -/
def restrict (S : ContractionSemigroup X) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K) :
    ContractionSemigroup K where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.restrict hK
  contracting t := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (S t).le_of_opNorm_le (S.contracting t) x

variable (S : ContractionSemigroup X) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x ∈ K)

@[simp]
theorem toStronglyContinuousSemigroup_restrict :
    (S.restrict hK).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.restrict hK :=
  (rfl)

/-- The operators of the subspace semigroup are the restrictions of those of `S`.

This is not a `simp` lemma: the simp normal form evaluates the subspace semigroup by
`TauCeti.Semigroups.ContractionSemigroup.coe_restrict_apply`. -/
theorem restrict_apply (t : ℝ≥0) : S.restrict hK t = (S t).restrict (hK t) :=
  S.toStronglyContinuousSemigroup.restrict_apply hK t

/-- The operators of the subspace semigroup act as those of `S`. -/
@[simp]
theorem coe_restrict_apply (t : ℝ≥0) (x : K) : (S.restrict hK t x : X) = S t x :=
  (rfl)

end ContractionSemigroup

end TauCeti.Semigroups
