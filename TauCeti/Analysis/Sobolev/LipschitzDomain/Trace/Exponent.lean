/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.Exponent

/-!
# The trace of a bounded Lipschitz domain does not depend on the exponent

Let `U` be a bounded Lipschitz domain (`Set.IsLipschitzDomain`) of a nontrivial finite-dimensional
real inner product space, such as `EuclideanSpace ℝ (Fin (n + 1))`, with an additive Haar measure,
and let `1 ≤ p ≤ q < ∞`. Since `U` has finite measure, `W^{1,q}(U) ⊆ W^{1,p}(U)`, and each of the
two spaces has its trace operator `TauCeti.W1p.frontierTraceOfIsLipschitzDomain` onto the frontier.
This file proves that they agree: if `u ∈ W^{1,q}(U)` and `v ∈ W^{1,p}(U)` have the same value
almost everywhere on `U`, then their traces agree almost everywhere on the frontier for surface
measure (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq`). Both traces are
limits of the boundary values of the same test functions, which approximate `u` in `W^{1,q}(U)` and
hence also in `W^{1,p}(U)`, and limits in measure are unique. A bounded Lipschitz domain `Ω` of the
model space `ℝ × E` (`Set.IsLipschitzDomainWith`) is such a `U`
(`Set.IsLipschitzDomainWith.isLipschitzDomain`).

Since `W^{1,p}_0(U)` is the kernel of the trace, zero boundary values pass from the smaller exponent
to the larger one (`TauCeti.W1p.mem_w1p0Submodule_of_value_ae_eq`): if the value of
`u ∈ W^{1,q}(U)` is that of some `v ∈ W^{1,p}_0(U)`, then `u ∈ W^{1,q}_0(U)`. This is the form in
which boundary conditions survive the gain of integrability in regularity theory. The other
direction, from `W^{1,q}_0(U)` to `W^{1,p}_0(U)`, holds on every open set of finite measure
(`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`).

On a bounded Lipschitz domain the gain of integrability itself is automatic: a function
`v ∈ W^{1,p}_0(U)` whose weak gradient lies in `L^q(U)`, `q < ∞`, is an element of `W^{1,q}_0(U)`
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain`), since the
Sobolev embedding puts its value in `L^q(U)`
(`TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`). This is the form in which a
weak solution in `H¹₀(U)` whose gradient has been shown to lie in `L^q(U)` becomes a solution in
`W^{1,q}_0(U)`, and it identifies the test functions `v ∈ H¹₀(U)` with `∇v ∈ L^q(U)` of duality
arguments for elliptic equations with `W^{1,q}_0(U)`. The boundary regularity is needed: on the
punctured disc `U = B(0, 1) ∖ {0}` of `ℝ²`, a smooth function compactly supported in `B(0, 1)` with
value `1` at `0` lies in `W^{1,2}_0(U)`, since a point has zero capacity, but not in
`W^{1,q}_0(U)` for `q > 2`, whose elements are continuous and vanish at `0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorems 1 and 2 (the trace
  operator and its kernel).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Opens F}

/-- The traces at two exponents `p ≤ q` agree: the restrictions `aₖ` of test functions that tend
to `u` in `W^{1,q}(U)` tend to `v` in `W^{1,p}(U)`, and both traces of `aₖ` are the restrictions
of the test functions to the frontier. -/
private theorem frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_of_le (hp : p ≠ ∞)
    (hq : q ≠ ∞) (hpq : p ≤ q) (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) {u : W1p mu U q} {v : W1p mu U p}
    (huv : W1p.value v =ᵐ[mu.restrict (U : Set F)] W1p.value u) :
    W1p.frontierTraceOfIsLipschitzDomain hp hU hb v =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (U : Set F))] W1p.frontierTraceOfIsLipschitzDomain hq hU hb u := by
  have : IsFiniteMeasure (mu.restrict (U : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨a, ha, hau⟩ := mem_closure_iff_seq_limit.1
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain hq hU hb u)
  choose φ hφ using ha
  have hv : W1p.ofExponentLEL hpq u = v := W1p.ext_value <| Lp.ext <| by
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact huv.symm
  have hav := ((W1p.ofExponentLEL hpq).continuous.tendsto u).comp hau
  rw [hv] at hav
  have hφa : ∀ k, (W1p.frontierTraceOfIsLipschitzDomain hp hU hb (W1p.ofExponentLEL hpq (a k)) :
      F → ℝ) =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (U : Set F))]
        W1p.frontierTraceOfIsLipschitzDomain hq hU hb (a k) := fun k => by
    have hval : W1p.value (a k) =ᵐ[mu.restrict (U : Set F)] φ k := by
      rw [← hφ k]
      exact W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ k)
    refine (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hU hb
      (φ k).continuous.continuousOn ?_).trans
      (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hq hU hb
        (φ k).continuous.continuousOn hval).symm
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact hval
  have hp' := tendstoInMeasure_of_tendsto_Lp
    (((W1p.frontierTraceOfIsLipschitzDomain hp hU hb).continuous.tendsto v).comp hav)
  have hq' := tendstoInMeasure_of_tendsto_Lp
    (((W1p.frontierTraceOfIsLipschitzDomain hq hU hb).continuous.tendsto u).comp hau)
  exact tendstoInMeasure_ae_unique (hp'.congr_left fun k => hφa k) hq'

/-- **The trace does not depend on the exponent**, on a bounded Lipschitz domain `U` of a
nontrivial finite-dimensional real inner product space, for every additive Haar measure. Let
`1 ≤ p, q < ∞`. If `u ∈ W^{1,q}(U)` and `v ∈ W^{1,p}(U)` have almost everywhere equal values on
`U`, then their traces agree almost everywhere on the frontier for surface measure. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u : W1p mu U q} {v : W1p mu U p} (huv : W1p.value v =ᵐ[mu.restrict (U : Set F)] W1p.value u) :
    W1p.frontierTraceOfIsLipschitzDomain hp hU hb v =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (U : Set F))] W1p.frontierTraceOfIsLipschitzDomain hq hU hb u := by
  rcases le_total p q with hpq | hqp
  · exact frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_of_le hp hq hpq hU hb huv
  · exact (frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq_of_le hq hp hqp hU hb
      huv.symm).symm

/-- **Zero boundary values do not depend on the exponent**, on a bounded Lipschitz domain `U` of a
nontrivial finite-dimensional real inner product space, for every additive Haar measure. Let
`1 ≤ p` and `1 ≤ q < ∞`. If `u ∈ W^{1,q}(U)` has almost everywhere the value of some
`v ∈ W^{1,p}_0(U)`, then `u ∈ W^{1,q}_0(U)`. For `q ≤ p` this holds on every open set of finite
measure (`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`); for `p < q` it is the gain of
integrability of zero boundary values, through the trace. -/
theorem W1p.mem_w1p0Submodule_of_value_ae_eq (hq : q ≠ ∞)
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u : W1p mu U q} {v : W1p mu U p} (hv : v ∈ w1p0Submodule mu U p)
    (huv : W1p.value v =ᵐ[mu.restrict (U : Set F)] W1p.value u) :
    u ∈ w1p0Submodule mu U q := by
  have : IsFiniteMeasure (mu.restrict (U : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rcases le_total p q with hpq | hqp
  · have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
    rw [W1p.mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero hq hU hb]
    rw [W1p.mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero hp hU hb] at hv
    refine Lp.ext ((W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq hp hq hU hb
      huv).symm.trans ?_)
    rw [hv]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  · -- Lowering the exponent of `v` gives `u` itself.
    have hvu : W1p.ofExponentLE hqp v = u := W1p.ext_value <| Lp.ext <| by
      rw [W1p.coeFn_value_ofExponentLE]
      exact huv
    exact hvu ▸ W1p.ofExponentLE_mem_w1p0Submodule hqp hv


/-- **A function of `W^{1,p}_0` with an `L^q` gradient lies in `W^{1,q}_0`.** Let `U` be a bounded
Lipschitz domain of a nontrivial finite-dimensional real inner product space, with an additive Haar
measure, and let `1 ≤ p` and `1 ≤ q < ∞`. If `v ∈ W^{1,p}_0(U)` has its weak gradient in
`L^q(U)`, then `v` is an element `u` of `W^{1,q}_0(U)`: `u` has the value and the weak gradient of
`v`. -/
theorem W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_isLipschitzDomain (hq : q ≠ ∞)
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {v : W1p mu U p} (hv : v ∈ w1p0Submodule mu U p)
    (hvq : MemLp (W1p.gradient v) q (mu.restrict (U : Set F))) :
    ∃ u : W1p mu U q, u ∈ w1p0Submodule mu U q ∧
      W1p.value u =ᵐ[mu.restrict (U : Set F)] W1p.value v ∧
      W1p.gradient u =ᵐ[mu.restrict (U : Set F)] W1p.gradient v := by
  obtain ⟨u, hu1, hu2⟩ := W1p.exists_value_gradient_ae_eq_of_memLp v
    (W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain hq hU hb hvq) hvq
  exact ⟨u, W1p.mem_w1p0Submodule_of_value_ae_eq hq hU hb hv hu1.symm, hu1, hu2⟩

end Intrinsic

end TauCeti

end
