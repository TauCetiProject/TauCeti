/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# The trace of a bounded Lipschitz domain does not depend on the exponent

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain and `1 ≤ p ≤ q < ∞`. Since `Ω` has finite measure,
`W^{1,q}(Ω) ⊆ W^{1,p}(Ω)`, and each of the two spaces has its trace operator
`TauCeti.W1p.frontierTrace` onto the frontier. This file proves that they agree: if `u ∈ W^{1,q}(Ω)`
and `v ∈ W^{1,p}(Ω)` have the same value almost everywhere on `Ω`, then their traces agree almost
everywhere on the frontier for surface measure
(`TauCeti.W1p.frontierTrace_ae_eq_of_value_ae_eq`). Both traces are limits of the boundary values
of the same test functions, which approximate `u` in `W^{1,q}(Ω)` and hence also in `W^{1,p}(Ω)`,
and limits in measure are unique.

The same holds on a bounded Lipschitz domain `U` of any nontrivial finite-dimensional real inner
product space, such as `EuclideanSpace ℝ (Fin (n + 1))`, for the intrinsic predicate
`Set.IsLipschitzDomain` and every additive Haar measure, with the trace
`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_value_ae_eq`). Since `W^{1,p}_0(U)` is the
kernel of the trace, zero boundary values pass from the smaller exponent to the larger one
(`TauCeti.W1p.mem_w1p0Submodule_of_value_ae_eq`): if the value of `u ∈ W^{1,q}(U)` is that of
some `v ∈ W^{1,p}_0(U)`, then `u ∈ W^{1,q}_0(U)`. This is the form in which boundary conditions
survive the gain of integrability in regularity theory. The other direction, from `W^{1,q}_0(U)`
to `W^{1,p}_0(U)`, holds on every open set of finite measure
(`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`). A bounded Lipschitz domain `Ω` of the model space
`ℝ × E` (`Set.IsLipschitzDomainWith`) is such a `U` (`Set.IsLipschitzDomainWith.isLipschitzDomain`).

On a bounded Lipschitz domain `U ⊆ ℝ^{n+1}` the integrability of the value need not be assumed:
an element of `W^{1,p}_0(U)` whose weak gradient lies in `L^q(U)` is represented by an element of
`W^{1,q}_0(U)` (`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_memLp_gradient`). For
a nonnegative function the truncations `min(v, k)` are bounded, so they lie in `W^{1,q}(U)`, hence
in `W^{1,q}_0(U)`; the Poincaré inequality bounds their `L^q` norms by `‖∇v‖_{L^q}` uniformly in
`k`, and Fatou's lemma passes the bound to `v`. This is the form in which a weak solution in
`H¹₀(U)` whose gradient has been shown to lie in `L^q(U)` becomes a solution in `W^{1,q}_0(U)`.
The boundary regularity is needed: on the punctured disc `U = B(0, 1) ∖ {0}` of `ℝ²`, a smooth
function compactly supported in `B(0, 1)` with value `1` at `0` lies in `W^{1,2}_0(U)`, since a
point has zero capacity, but not in `W^{1,q}_0(U)` for `q > 2`, whose elements are continuous and
vanish at `0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorems 1 and 2 (the trace
  operator and its kernel).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **The trace does not depend on the exponent.** Let `Ω` be a bounded Lipschitz domain and
`1 ≤ p ≤ q < ∞`. If `u ∈ W^{1,q}(Ω)` and `v ∈ W^{1,p}(Ω)` have almost everywhere equal values on
`Ω`, then their traces agree almost everywhere on the frontier for surface measure. -/
theorem W1p.frontierTrace_ae_eq_of_value_ae_eq (hp : p ≠ ∞) (hq : q ≠ ∞) (hpq : p ≤ q)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω q}
    {v : W1p volume Ω p}
    (huv : W1p.value v =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u) :
    W1p.frontierTrace hp hΩ hb v =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] W1p.frontierTrace hq hΩ hb u := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- Test functions `φₖ` whose restrictions `aₖ` tend to `u` in `W^{1,q}(Ω)`.
  obtain ⟨a, ha, hau⟩ := mem_closure_iff_seq_limit.1
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top hq hΩ hb u)
  choose φ hφ using ha
  -- Lowering the exponent, the same functions tend to `v` in `W^{1,p}(Ω)`.
  have hv : W1p.ofExponentLEL hpq u = v := W1p.ext_value <| Lp.ext <| by
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact huv.symm
  have hav := ((W1p.ofExponentLEL hpq).continuous.tendsto u).comp hau
  rw [hv] at hav
  -- Both traces of `aₖ` are the restrictions of `φₖ` to the frontier.
  have hφa : ∀ k, (W1p.frontierTrace hp hΩ hb (W1p.ofExponentLEL hpq (a k)) :
      WithLp 2 (ℝ × E) → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] W1p.frontierTrace hq hΩ hb (a k) := fun k => by
    have hval : W1p.value (a k) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] φ k := by
      rw [← hφ k]
      exact W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ k)
    refine (W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb (φ k).continuous.continuousOn ?_).trans
      (W1p.frontierTrace_ae_eq_of_continuousOn hq hΩ hb (φ k).continuous.continuousOn hval).symm
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact hval
  have hp' := tendstoInMeasure_of_tendsto_Lp
    (((W1p.frontierTrace hp hΩ hb).continuous.tendsto v).comp hav)
  have hq' := tendstoInMeasure_of_tendsto_Lp
    (((W1p.frontierTrace hq hΩ hb).continuous.tendsto u).comp hau)
  exact tendstoInMeasure_ae_unique (hp'.congr_left fun k => hφa k) hq'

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

end Intrinsic

/-! ### Gaining integrability of the value -/

section Euclidean

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E']

local notation "Eₙ" => EuclideanSpace ℝ (Fin (n + 1))

/-- The Poincaré bound for the truncation `min(w, k)`, `k ≥ 0`, of a nonnegative
`w ∈ W^{1,p}_0(U)` with `∇w ∈ L^q(U)`, on a Lipschitz domain `U ⊆ B(0, R)`:
`‖min(w, k)‖_{L^q} ≤ 2R ‖∇w‖_{L^q}`. The truncation `w - (w - k)⁺` is bounded, so it lies in
`W^{1,q}(U)`, hence in `W^{1,q}_0(U)`, where the Poincaré inequality applies. -/
private theorem eLpNorm_min_value_le_of_ae_nonneg (hq : q ≠ ∞) (hpq : p ≤ q)
    (hU : (U : Set Eₙ).IsLipschitzDomain E') {R : ℝ} (hR : (U : Set Eₙ) ⊆ Metric.ball 0 R)
    {w : W1p volume U p} (hw : w ∈ w1p0Submodule volume U p)
    (hw0 : ∀ᵐ x ∂volume.restrict (U : Set Eₙ), 0 ≤ W1p.value w x)
    (hg : MemLp (W1p.gradient w) q (volume.restrict (U : Set Eₙ))) {k : ℝ} (hk : 0 ≤ k) :
    eLpNorm (fun x => min (W1p.value w x) k) q (volume.restrict (U : Set Eₙ)) ≤
      ENNReal.ofReal (2 * R) * eLpNorm (W1p.gradient w) q (volume.restrict (U : Set Eₙ)) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  set μ := volume.restrict (U : Set Eₙ)
  have hb : Bornology.IsBounded (U : Set Eₙ) := Metric.isBounded_ball.subset hR
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set T := w - W1p.posPartAbove hp hk w
  have hT0 : T ∈ w1p0Submodule volume U p :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 <| Submodule.sub_mem _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (W1p.posPartAbove_mem_w1p0Submodule hp _ hw))
  have hTv : W1p.value T =ᵐ[μ] fun x => min (W1p.value w x) k := by
    filter_upwards [W1p.value_sub_ae w (W1p.posPartAbove hp hk w),
      W1p.value_posPartAbove_ae hp hk w] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    rcases le_total (W1p.value w x) k with h | h
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h, sub_sub_cancel]
  have hTg : ∀ᵐ x ∂μ, ‖W1p.gradient T x‖ ≤ ‖W1p.gradient w x‖ := by
    filter_upwards [W1p.gradient_sub_ae w (W1p.posPartAbove hp hk w),
      W1p.gradient_posPartAbove_ae hp hk w] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases hx : k < W1p.value w x <;> simp [Set.indicator, hx]
  -- `T` is bounded, so it lies in `W^{1,q}(U)`, and then in `W^{1,q}_0(U)`.
  have hTvq : MemLp (W1p.value T) q μ := by
    refine MemLp.of_bound (Lp.aestronglyMeasurable _) k ?_
    filter_upwards [hTv, hw0] with x hx h0
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (le_min h0 hk)]
    exact min_le_right _ _
  obtain ⟨S, hSv, hSg⟩ := W1p.exists_value_gradient_ae_eq_of_memLp T hTvq
    (hg.of_le (Lp.aestronglyMeasurable _) hTg)
  have hS0 : S ∈ w1p0Submodule volume U q :=
    W1p.mem_w1p0Submodule_of_value_ae_eq hq hU hb hT0 hSv.symm
  -- The Poincaré inequality for `S`.
  have hP := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR hS0
  calc eLpNorm (fun x => min (W1p.value w x) k) q μ = ‖W1p.value S‖ₑ := by
        rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (hSv.trans hTv).symm
    _ = ENNReal.ofReal ‖W1p.value S‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (2 * R * ‖W1p.gradient S‖) := ENNReal.ofReal_le_ofReal hP
    _ = ENNReal.ofReal (2 * R) * eLpNorm (W1p.gradient T) q μ := by
        rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm, Lp.eNorm_def]
        exact congrArg _ (eLpNorm_congr_ae hSg)
    _ ≤ ENNReal.ofReal (2 * R) * eLpNorm (W1p.gradient w) q μ := by
        gcongr
        exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hTg

/-- The Poincaré bound for a nonnegative function: if `w ∈ W^{1,p}_0(U)` is nonnegative and
`∇w ∈ L^q(U)`, on a Lipschitz domain `U ⊆ B(0, R)`, then `‖w‖_{L^q} ≤ 2R ‖∇w‖_{L^q}`, by Fatou's
lemma applied to the truncations `min(w, k) → w`. -/
private theorem eLpNorm_value_le_of_ae_nonneg (hq : q ≠ ∞) (hpq : p ≤ q)
    (hU : (U : Set Eₙ).IsLipschitzDomain E') {R : ℝ} (hR : (U : Set Eₙ) ⊆ Metric.ball 0 R)
    {w : W1p volume U p} (hw : w ∈ w1p0Submodule volume U p)
    (hw0 : ∀ᵐ x ∂volume.restrict (U : Set Eₙ), 0 ≤ W1p.value w x)
    (hg : MemLp (W1p.gradient w) q (volume.restrict (U : Set Eₙ))) :
    eLpNorm (W1p.value w) q (volume.restrict (U : Set Eₙ)) ≤
      ENNReal.ofReal (2 * R) * eLpNorm (W1p.gradient w) q (volume.restrict (U : Set Eₙ)) := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop) (Filter.Eventually.of_forall fun k : ℕ =>
      eLpNorm_min_value_le_of_ae_nonneg hq hpq hU hR hw hw0 hg (Nat.cast_nonneg k))
    (fun k => ((Lp.aestronglyMeasurable (W1p.value w)).inf aestronglyMeasurable_const))
    (Lp.aestronglyMeasurable _) (ae_of_all _ fun x => tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop ⌈W1p.value w x⌉₊] with k hk
  exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hk))).symm

/-- **A function of `W^{1,p}_0(U)` with gradient in `L^q(U)` lies in `W^{1,q}_0(U)`.** Let `U` be
a bounded Lipschitz domain of `ℝ^{n+1}` and `1 ≤ p ≤ q < ∞`. If `v ∈ W^{1,p}_0(U)` has its weak
gradient in `L^q(U)`, then `v` is represented by an element of `W^{1,q}_0(U)` with the same value
and weak gradient. The integrability of the value of `v` in `L^q(U)` is part of the conclusion:
it follows from the Poincaré inequality. -/
theorem W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_memLp_gradient (hq : q ≠ ∞)
    (hpq : p ≤ q) (hU : (U : Set Eₙ).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set Eₙ))
    {v : W1p volume U p} (hv : v ∈ w1p0Submodule volume U p)
    (hg : MemLp (W1p.gradient v) q (volume.restrict (U : Set Eₙ))) :
    ∃ w : W1p volume U q, w ∈ w1p0Submodule volume U q ∧
      W1p.value w =ᵐ[volume.restrict (U : Set Eₙ)] W1p.value v ∧
      W1p.gradient w =ᵐ[volume.restrict (U : Set Eₙ)] W1p.gradient v := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  set μ := volume.restrict (U : Set Eₙ)
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  -- The positive part of a function of `W^{1,p}_0(U)` with gradient in `L^q(U)` lies in `L^q(U)`.
  have hpos {u : W1p volume U p} (hu : u ∈ w1p0Submodule volume U p)
      (hug : MemLp (W1p.gradient u) q μ) : MemLp (W1p.value (W1p.posPart hp u)) q μ := by
    have hg' : MemLp (W1p.gradient (W1p.posPart hp u)) q μ := by
      refine hug.of_le (Lp.aestronglyMeasurable _) ?_
      filter_upwards [W1p.gradient_posPart_ae hp u] with x hx
      rw [hx]
      by_cases h : 0 < W1p.value u x <;> simp [Set.indicator, h]
    exact (eLpNorm_value_le_of_ae_nonneg hq hpq hU hR (W1p.posPart_mem_w1p0Submodule hp hu)
      (W1p.value_posPart_nonneg_ae hp u) hg').trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg'.eLpNorm_lt_top)
  have hneg : MemLp (W1p.gradient (-v)) q μ := by
    rw [W1p.gradient_neg]
    exact hg.neg.ae_eq (Lp.coeFn_neg _).symm
  -- `|v| = v⁺ + (-v)⁺` lies in `L^q(U)`, hence so does `v`.
  have habs : MemLp (fun x => |W1p.value v x|) q μ :=
    (((hpos hv hg).add (hpos ((ClosedSubmodule.mem_toSubmodule_iff _ _).1
      (Submodule.neg_mem _ ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv))) hneg)).ae_eq
      (W1p.value_add_ae _ _).symm).ae_eq (W1p.value_posPart_add_posPart_neg_ae hp v)
  have hval : MemLp (W1p.value v) q μ :=
    (memLp_norm_iff (Lp.aestronglyMeasurable _)).1 (by simpa only [Real.norm_eq_abs] using habs)
  obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_memLp v hval hg
  exact ⟨w, W1p.mem_w1p0Submodule_of_value_ae_eq hq hU hb hv hwv.symm, hwv, hwg⟩

end Euclidean

end TauCeti

end
