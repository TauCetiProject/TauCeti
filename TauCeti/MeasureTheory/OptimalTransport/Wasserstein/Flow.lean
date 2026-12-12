/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Sampling error for flows

Two flows started from the same law can be coupled by using the same initial point. If the
second field is uniformly Lipschitz in space, the Wasserstein distance between the transported
laws is bounded by the time integral of the field error along the first flow, with the
exponential weight from Grönwall's inequality. Only the second field needs to be Lipschitz.

`TauCeti.IsFlowOn.eLpNorm_dist_le_lintegral` gives the corresponding bound for the distance
between paired trajectories. `TauCeti.wassersteinEDist_map_flow_le` states the bound in terms
of the field error under the transported law. All bounds take values in `ℝ≥0∞`, so no moment
or error-integrability assumption is needed.

The proof combines `TauCeti.IsFlowOn.dist_le_integral`, the coupling induced by the two time
maps, and Minkowski's integral inequality `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`.

## References

The quadratic-error precedents are the following results for probability laws and `p = 2`.
The bound here extends the constant-Lipschitz setting to every `1 ≤ p < ∞` and s-finite
initial measures, retaining the time-dependent exponential weight inside the integral.

* J. Benton, G. Deligiannidis and A. Doucet, *Error bounds for flow matching methods*,
  Transactions on Machine Learning Research, 2024,
  [arXiv:2305.16860v2](https://arxiv.org/abs/2305.16860v2), Theorem 1
  (which also allows a time-dependent Lipschitz constant).
* M. S. Albergo and E. Vanden-Eijnden, *Building normalizing flows with stochastic interpolants*,
  ICLR 2023, [arXiv:2209.15571v3](https://arxiv.org/abs/2209.15571v3), Proposition 3, equation (26).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {u w φ ψ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0} {p : ℝ≥0∞}
  {μ : Measure E} [SFinite μ]

/-- **Wasserstein sampling error.** If `φ` and `ψ` are flows of `u` and `w` on `[a, b]`, `u` is
jointly continuous there, `φ` is jointly measurable, and `w` is continuous in time and
`K`-Lipschitz in space, then their pushforwards of the same initial measure differ by at most
the exponentially weighted time integral of the `Lᵖ` field error under the laws `μ.map (φ t)`.
This holds for every s-finite initial measure and `1 ≤ p < ∞`, without moment assumptions. -/
theorem wassersteinEDist_map_flow_le (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hw : ∀ x, ContinuousOn (w · x) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (w t)) (hφm : Measurable (uncurry φ))
    (hab : a ≤ b) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    wassersteinEDist p (μ.map (φ b)) (μ.map (ψ b)) ≤
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (K * (b - t))) *
        (∫⁻ x, ‖u t x - w t x‖ₑ ^ p.toReal ∂(μ.map (φ t))) ^ (1 / p.toReal) := by
  have hφb : Measurable (φ b) := hφm.comp (measurable_const.prodMk measurable_id)
  have hψb := (hψ.lipschitzWith hLip (right_mem_Icc.mpr hab)).continuous.measurable
  calc wassersteinEDist p (μ.map (φ b)) (μ.map (ψ b))
      ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) p
          (μ.map fun x ↦ (φ b x, ψ b x)) :=
        wassersteinEDist_le (isCoupling_map_prodMk_of_measurePreserving
          ⟨hφb, rfl⟩ ⟨hψb, rfl⟩) p
    _ = eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (hφb.prodMk hψb).aemeasurable]
        exact eLpNorm_congr_eNorm_ae (hφb.edist hψb).aestronglyMeasurable
          (hφb.dist hψb).aestronglyMeasurable (.of_forall fun x ↦ by
            simp [edist_dist, Real.eNorm_of_nonneg dist_nonneg])
    _ ≤ _ := (hφ.eLpNorm_dist_le_lintegral hψ hu hw hLip hφm hab hp hp_top).trans_eq (by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hut : Continuous (u t) := hu.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
        have hwt := (hLip t (Ioo_subset_Icc_self ht)).continuous
        have heq := eLpNorm_map_measure (g := fun x ↦ u t x - w t x) (f := φ t)
          (p := p) (μ := μ) (hut.sub hwt).measurable.aestronglyMeasurable
          (hφm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        simp only [Function.comp_def] at heq
        rw [← heq,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ u t x - w t x)
            (zero_lt_one.trans_le hp).ne' hp_top (by fun_prop)])

end TauCeti
