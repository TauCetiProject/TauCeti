/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Geometric
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.ImproperGeometric

/-!
# Logarithmic averages of dyadic convolutions

For an integrable real or complex kernel, a uniform bound on consecutive finite sums of its
dyadic dilates, with the base dilation in `[1, 2)`, bounds every continuous scale average with
the factor `log 2`, for finite exponents `1 ≤ p < ∞`. The cutoffs are arbitrary positive scales.
The averages exist both as Bochner `Lᵖ` integrals and almost everywhere as ordinary integrals,
and these agree.

This is the passage from consecutive dyadic convolution estimates to continuous scale
estimates in Haar representations of singular integrals. The finite dyadic estimate is
an explicit input; integrability and the logarithmic averaging factor are conclusions.

Short logarithmic averages also vanish uniformly over bounded radius ratios: at zero for
any integrable kernel of integral zero and `1 ≤ p < ∞`, and at infinity for any integrable
kernel and `1 < p < ∞` on a nonzero finite-dimensional space. The limit at zero also holds
on the zero space. These limits control the incomplete end intervals left when a scale
average is split into complete dyadic cells. For `1 < p < ∞` on a nonzero finite-dimensional
space, geometric cutoffs therefore suffice to test convergence in `Lᵖ` norm for integrable
kernels of integral zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (continuous averaging of dyadic shifts).
-/

public noncomputable section

open MeasureTheory Set Module Filter
open scoped ENNReal Convolution Topology

namespace MeasureTheory.Integrable

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : E → 𝕜} {a b : ℝ}

/-- The dilated convolution, weighted by inverse scale, is Bochner integrable on each
compact interval of positive scales, for finite `p`. -/
theorem intervalIntegrable_inv_smul_addConvolutionL_comp_inv_smul
    (hk : Integrable k μ) (hp : p ≠ ∞) (ha : 0 < a) (hb : 0 < b) (f : Lp F p μ) :
    IntervalIntegrable (fun r : ℝ ↦ r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f) volume a b := by
  have hs : uIcc a b ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact lt_of_lt_of_le (lt_min ha hb) hr.1
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_inv₀.mono (fun _ hr ↦ ne_of_gt (hs hr))).smul
    ((TauCeti.continuousOn_addConvolutionL_comp_inv_smul hp hk f).mono hs)

/-- A uniform consecutive finite dyadic convolution bound gives a continuous scale bound with the
factor `log 2`, for arbitrary positive cutoffs and Banach-valued finite-exponent `Lᵖ` inputs. -/
theorem norm_integral_inv_smul_addConvolutionL_le_of_dyadic_sum_le
    (hk : Integrable k μ) (hp : p ≠ ∞) (ha : 0 < a) (hab : a ≤ b)
    (f : Lp F p μ) {C : ℝ}
    (hC : ∀ (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL μ p
        ((hk.inv_pow_finrank_smul_comp_inv_smul ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ C) :
    ‖∫ r in a..b, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f‖ ≤ Real.log 2 * C :=
  TauCeti.intervalIntegral.norm_integral_inv_smul_le_of_sum_zpow_le (by norm_num) ha hab _
    (hk.intervalIntegrable_inv_smul_addConvolutionL_comp_inv_smul hp ha (ha.trans_le hab) f) hC

variable [CompleteSpace F]

/-- Almost everywhere in space the logarithmic scale integral of the classical convolution
exists, and it represents the corresponding Bochner `Lᵖ` integral. -/
theorem ae_integrableOn_and_coeFn_integral_inv_smul_addConvolutionL
    (hk : Integrable k μ) (hp : p ≠ ∞) (ha : 0 < a) (hab : a ≤ b)
    {f : E → F} (hf : MemLp f p μ) :
    (∀ᵐ x ∂μ, IntegrableOn (fun r : ℝ ↦ r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x) (Ioc a b)) ∧
    ⇑(∫ r in a..b, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) (hf.toLp f)) =ᵐ[μ]
      fun x ↦ ∫ r in a..b, r⁻¹ •
        ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x := by
  have hi := (hk.intervalIntegrable_inv_smul_addConvolutionL_comp_inv_smul
    hp ha (ha.trans_le hab) (hf.toLp f)).1
  have hpos : ∀ᵐ r ∂(volume.restrict (Ioc a b)), 0 < r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ha.trans hr.1
  have hm := (measurable_fst.inv.aestronglyMeasurable.smul
    (hk.aestronglyMeasurable.convolution_inv_pow_finrank_smul_comp_inv_smul
      hpos hf.aestronglyMeasurable))
  have heq : ∀ᵐ r ∂(volume.restrict (Ioc a b)),
      ⇑(r⁻¹ • Lp.addConvolutionL μ p
        ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) (hf.toLp f)) =ᵐ[μ]
      fun x ↦ r⁻¹ • ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x := by
    apply Filter.Eventually.of_forall
    intro r
    exact (Lp.coeFn_smul _ _).trans
      ((Lp.coeFn_addConvolutionL_toL1_toLp
        (hk.inv_pow_finrank_smul_comp_inv_smul r) hf).mono fun x hx ↦ congrArg (r⁻¹ • ·) hx)
  refine ⟨hi.ae_integrable_of_ae_eq_Lp hm heq, ?_⟩
  simpa only [_root_.intervalIntegral.integral_of_le hab] using
    hi.coeFn_integral_Lp (X := fun r x ↦ r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x) hm heq

/-- The ordinary logarithmic convolution average belongs to `Lᵖ` and inherits any uniform
consecutive finite dyadic bound, with exactly the factor `log 2`. -/
theorem memLp_and_eLpNorm_integral_inv_smul_convolution_le_of_dyadic_sum_le
    (hk : Integrable k μ) (hp : p ≠ ∞) (ha : 0 < a) (hab : a ≤ b)
    {f : E → F} (hf : MemLp f p μ) {C : ℝ}
    (hC : ∀ (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL μ p
        ((hk.inv_pow_finrank_smul_comp_inv_smul ((2 : ℝ) ^ j * r)).toL1 _) (hf.toLp f)‖ ≤ C) :
    MemLp (fun x ↦ ∫ r in a..b, r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x) p μ ∧
    eLpNorm (fun x ↦ ∫ r in a..b, r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x) p μ ≤
        ENNReal.ofReal (Real.log 2 * C) := by
  have heq := (hk.ae_integrableOn_and_coeFn_integral_inv_smul_addConvolutionL hp ha hab hf).2
  refine ⟨(memLp_congr_ae heq).mp (Lp.memLp _), ?_⟩
  rw [← eLpNorm_congr_ae heq, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (hk.norm_integral_inv_smul_addConvolutionL_le_of_dyadic_sum_le hp ha hab (hf.toLp f) hC)

end MeasureTheory.Integrable

namespace MeasureTheory.Integrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Short logarithmic convolution averages vanish uniformly in Bochner `Lᵖ` at zero
for any integrable kernel of integral zero and every finite exponent at least one. -/
theorem tendstoUniformlyOn_integral_inv_smul_addConvolutionL_nhdsGT_zero
    {k : E → 𝕜} (hk : Integrable k μ) (hk0 : ∫ y, k y ∂μ = 0)
    (hp : p ≠ ∞) (f : Lp V p μ) (C : ℝ) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 C) := by
  apply TauCeti.intervalIntegral.tendstoUniformlyOn_integral_inv_smul_nhdsGT_zero
  simpa only [hk0, zero_smul] using TauCeti.tendsto_addConvolutionL_comp_inv_smul hp hk f

omit [CompleteSpace V] in
/-- Short logarithmic convolution averages vanish uniformly in Bochner `Lᵖ` at infinity
for every integrable kernel and `1 < p < ∞` on a nonzero finite-dimensional space,
without a cancellation assumption. -/
theorem tendstoUniformlyOn_integral_inv_smul_addConvolutionL_atTop [Nontrivial E]
    {k : E → 𝕜} (hk : Integrable k μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp V p μ) (C : ℝ) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • Lp.addConvolutionL μ p
      ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f)
      (fun _ ↦ 0) atTop (Icc 1 C) :=
  TauCeti.intervalIntegral.tendstoUniformlyOn_integral_inv_smul_atTop
    (hk.tendsto_addConvolutionL_inv_pow_finrank_smul_comp_inv_smul_atTop hp hp_top f) C

omit [Fact (1 ≤ p)] in
/-- For `1 < p < ∞` on a nonzero finite-dimensional space, let the kernel be integrable
with integral zero. Convergence of the logarithmic convolution averages in `Lᵖ` norm can
be tested on geometric cutoffs of any fixed ratio greater than one. The two endpoints
vary independently, and both tests use the same limit. -/
theorem tendsto_eLpNorm_integral_inv_smul_convolution_iff_geometric_cutoffs
    [Nontrivial E] [IsScalarTower ℝ 𝕜 V] {k : E → 𝕜} (hk : Integrable k μ)
    (hk0 : ∫ y, k y ∂μ = 0) (hp : 1 < p) (ht : p ≠ ∞)
    {f g : E → V} (hf : MemLp f p μ) (hg : MemLp g p μ) {q : ℝ} (hq : 1 < q) :
    let S := fun a b x ↦ ∫ r in a..b, r⁻¹ •
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[.lsmul 𝕜 𝕜, μ] f) x
    Tendsto (fun u : ℝ × ℝ ↦ eLpNorm (S u.1 u.2 - g) p μ) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ↔
      Tendsto (fun u : ℤ × ℤ ↦ eLpNorm (S (q ^ u.1) (q ^ u.2) - g) p μ)
        (atBot ×ˢ atTop) (𝓝 0) := by
  intro S
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  let T (r : ℝ) := r⁻¹ • Lp.addConvolutionL μ p
    ((hk.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) (hf.toLp f)
  have heq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      eLpNorm (S a b - g) p μ = eLpNorm (⇑(∫ r in a..b, T r) - g) p μ :=
    eLpNorm_congr_ae (((hk.ae_integrableOn_and_coeFn_integral_inv_smul_addConvolutionL
      ht ha hab hf).2.symm).sub .rfl)
  have h := TauCeti.intervalIntegral.tendsto_integral_iff_geometric_cutoffs
    (f := T) hq (fun _ _ ha hb ↦
      hk.intervalIntegrable_inv_smul_addConvolutionL_comp_inv_smul ht ha hb (hf.toLp f))
    (hk.tendstoUniformlyOn_integral_inv_smul_addConvolutionL_nhdsGT_zero hk0 ht (hf.toLp f) q)
    (hk.tendstoUniformlyOn_integral_inv_smul_addConvolutionL_atTop hp ht (hf.toLp f) q)
    (hg.toLp g)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg, Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg] at h
  refine Iff.trans (tendsto_congr' ?_) (h.trans (tendsto_congr' ?_))
  · filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT zero_lt_one),
      tendsto_snd.eventually (eventually_ge_atTop (1 : ℝ))] with u ha hb
    exact heq ha.1 (ha.2.le.trans hb)
  · filter_upwards [(eventually_le_atBot (0 : ℤ)).prod_mk (eventually_ge_atTop (0 : ℤ))]
      with u hu
    exact (heq (zpow_pos (zero_lt_one.trans hq) _)
      (zpow_le_zpow_right₀ hq.le (hu.1.trans hu.2))).symm

end MeasureTheory.Integrable
