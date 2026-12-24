/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.ClosedGraph
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Orbit.Continuity

/-!
# Bounded operators approximating the generator of a semigroup

Let `S` be a strongly continuous semigroup on a real Banach space with generator `A`. Discretised
evolution equations replace `A` by bounded operators `B i` with `B i x → A x` for every `x` in the
domain of `A`, for instance the difference quotients `(C τ - 1) / τ` of a time-stepping scheme
`C`. An estimate of the resulting error needs this convergence along a whole orbit of `S`,
uniformly in the time.

This uniformity is automatic. For `x` in the domain of `A` the curve `t ↦ (S t x, A (S t x))` is
continuous in the graph of `A`, because `A (S t x) = S t (A x)`. So it maps a bounded set of times
into a compact subset of the graph, on which the convergence is uniform by the Banach–Steinhaus
theorem, as `A` is closed (`LinearPMap.IsClosed.tendstoUniformlyOn_of_tendsto_pointwise`).

## Main results

* `StronglyContinuousSemigroup.tendstoUniformlyOn_apply_of_tendsto_generator`: if `B i x → A x` for
  every `x` in the domain of `A`, along a countably generated filter, then
  `B i (S t x) → S t (A x)` uniformly for `t` in a bounded set of times.
* `StronglyContinuousSemigroup.tendstoUniformlyOn_inv_smul_sub_of_tendsto_generator`: the case of
  difference quotients `B τ = (C τ - 1) / τ` as `τ → 0⁺`.
* `StronglyContinuousSemigroup.generator_tendstoUniformlyOn`: for `x` in the domain of `A`, the
  difference quotients `(S τ (S t x) - S t x) / τ` of the orbit of `x` tend to `S t (A x)` as
  `τ → 0⁺`, uniformly for `t` in a bounded set of times.

## References

* A. Bátkai, P. Csomós, B. Farkas and A. Ostermann, *Operator Semigroups for Numerical Analysis*,
  lecture notes of the 15th Internet Seminar, 2011/12, Proposition 4.5, pp. 40–41, whose proof
  gives the uniform convergence along orbits.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Lemma II.1.3, for the invariance of the domain and the derivative of an orbit.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The form of `StronglyContinuousSemigroup.generator_tendsto` for nonnegative times: for `x` in
the domain of the generator `A` of `S`, the difference quotient `(S τ x - x) / τ` tends to `A x` as
`τ → 0⁺` in `ℝ≥0`. -/
theorem generator_tendsto_nnreal (S : StronglyContinuousSemigroup X) (x : S.generator.domain) :
    Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • (S τ x - x)) (𝓝[>] 0) (𝓝 (S.generator x)) := by
  simpa only [Function.comp_def, S.realOperator_coe, one_div] using
    (S.generator_tendsto ⟨x, S.generator_domain.le x.property⟩).comp (NNReal.map_coe_nhdsGT 0).le

variable [CompleteSpace X]

/-- **Operators approximating the generator approximate it uniformly along orbits.** Let the bounded
operators `B i` satisfy `B i x → A x` for every `x` in the domain of the generator `A` of `S`, along
a countably generated filter. Then, for `x` in the domain, `B i (S t x) → S t (A x) = A (S t x)`
uniformly for `t` in a bounded set of times. -/
theorem tendstoUniformlyOn_apply_of_tendsto_generator (S : StronglyContinuousSemigroup X)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → X →L[ℝ] X}
    (hB : ∀ x : S.generator.domain, Tendsto (fun i ↦ B i x) l (𝓝 (S.generator x)))
    (x : S.generator.domain) {K : Set ℝ≥0} (hK : BddAbove K) :
    TendstoUniformlyOn (fun i t ↦ B i (S t x)) (fun t ↦ S t (S.generator x)) l K := by
  obtain ⟨T, hT⟩ := hK
  have hx : (x : X) ∈ S.domain := S.generator_domain.le x.property
  have hgraph (t : ℝ≥0) : (S t x, S t (S.generator x)) ∈ S.generator.graph :=
    S.generator.mem_graph_iff.2
      ⟨⟨S t x, S.generator_domain.ge (S.map_mem_domain t hx)⟩, rfl, S.generator_map t ⟨x, hx⟩⟩
  -- The orbit over `[0, T]` is a compact subset of the graph of the closed operator `A`.
  have h := S.isClosed_generator.tendstoUniformlyOn_of_tendsto_pointwise hB
    ((isCompact_Icc (a := 0) (b := T)).image
      ((S.continuous_orbit x).prodMk (S.continuous_orbit (S.generator x))))
    (image_subset_iff.2 fun t _ ↦ hgraph t)
  exact fun u hu ↦ (h u hu).mono fun i hi t ht ↦ hi _ (mem_image_of_mem _ ⟨zero_le, hT ht⟩)

/-- **Difference quotients converging to the generator converge uniformly along orbits.** Let the
bounded operators `C τ` satisfy `(C τ - 1) x / τ → A x` as `τ → 0⁺` for every `x` in the domain of
the generator `A` of `S`. Then, for `x` in the domain, `(C τ - 1) (S t x) / τ` tends to
`S t (A x) = A (S t x)` uniformly for `t` in a bounded set of times. -/
theorem tendstoUniformlyOn_inv_smul_sub_of_tendsto_generator (S : StronglyContinuousSemigroup X)
    {C : ℝ≥0 → X →L[ℝ] X}
    (hC : ∀ x : S.generator.domain,
      Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • (C τ x - x)) (𝓝[>] 0) (𝓝 (S.generator x)))
    (x : S.generator.domain) {K : Set ℝ≥0} (hK : BddAbove K) :
    TendstoUniformlyOn (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (C τ (S t x) - S t x))
      (fun t ↦ S t (S.generator x)) (𝓝[>] 0) K := by
  simpa only [smul_apply, sub_apply, one_apply_eq_self] using
    S.tendstoUniformlyOn_apply_of_tendsto_generator (B := fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • (C τ - 1))
      (by simpa only [smul_apply, sub_apply, one_apply_eq_self] using hC) x hK

/-- **Orbits in the domain of the generator are right-differentiable uniformly on bounded time
sets.** For `x` in the domain of the generator `A` of `S`, the difference quotients
`(S τ (S t x) - S t x) / τ` tend to `S t (A x) = A (S t x)` as `τ → 0⁺`, uniformly for `t` in a
bounded set of times. -/
theorem generator_tendstoUniformlyOn (S : StronglyContinuousSemigroup X)
    (x : S.generator.domain) {K : Set ℝ≥0} (hK : BddAbove K) :
    TendstoUniformlyOn (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (S τ (S t x) - S t x))
      (fun t ↦ S t (S.generator x)) (𝓝[>] 0) K :=
  S.tendstoUniformlyOn_inv_smul_sub_of_tendsto_generator S.generator_tendsto_nnreal x hK

end TauCeti.Semigroups.StronglyContinuousSemigroup
