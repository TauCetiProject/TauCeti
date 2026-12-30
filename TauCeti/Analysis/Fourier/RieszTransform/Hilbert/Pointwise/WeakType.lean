/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Holder
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel

/-!
# The weak type (1, 1) bound for the maximal Hilbert transform

For integrable `f` on the line with values in a complex inner product space, the maximal truncation
`H^* f (x) = sup_{ε > 0} ‖H^{(ε)} f (x)‖` satisfies `t |{H^* f > t}| ≤ C ‖f‖₁`, and the principal
value `H f (x)` exists for almost every `x`.

The bound is first proved for `f = g ∈ L²` of compact support. Let `R` be the Hilbert transform on
`L²` and `M` the Hardy–Littlewood maximal function. Cut `g` at the distance `r` from `x` into a near
part `g₁` and a far part `g₂`. For almost every `y` with `|y - x| < r / 4`, the value `R g₂ (y)` is
an absolutely convergent integral. It differs from `H^{(r)} g (x) = ∫ g₂(z) / (π (x - z)) dz` by at
most `M g (x)`, because the difference of the two kernels is dominated by the Cauchy density of
scale `r`, which is radially decreasing with integral `1`. Hence

`‖H^{(r)} g (x)‖ ≤ ‖R g (y)‖ + ‖R g₁ (y)‖ + M g (x)`.

If `H^{(r)} g (x)` is large and `M g (x)` is small, then by the weak type bound of `R` the middle
term is small on half of the interval, so `R g` is large on the other half, and the maximal function
of the indicator of `{‖R g‖ > s}` is at least `1 / 2` at `x`. The weak type bounds of `M` and `R`
conclude. Approximation in `L¹` gives the bound for integrable `f`, and the bound together with the
convergence for smooth functions of compact support gives the convergence almost everywhere.

## Main results

* `TauCeti.exists_mul_volume_lt_maximalHilbertTransform_le`: the weak type `(1, 1)` bound for the
  maximal Hilbert transform.
* `TauCeti.exists_mul_volume_lt_enorm_hilbertTransform_le`: Kolmogorov's weak type `(1, 1)` bound
  for the principal value.
* `TauCeti.ae_hasHilbertTransformAt_of_integrable`: the principal value of an integrable function
  exists almost everywhere.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, §5.1 and §5.3.
* B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>, commit `d474a06`), file
  `CKMA/Analysis/Fourier/HilbertTransform/Endpoint.lean`, whose decomposition into a near and a
  far part is followed here.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A truncation at `r` is bounded by `‖f‖₁ / (π r)`. -/
private theorem enorm_hilbertTruncated_le {r : ℝ} (hr : 0 < r) (f : ℝ → E) (x : ℝ) :
    ‖hilbertTruncated f r x‖ₑ ≤ ENNReal.ofReal r⁻¹ * ∫⁻ y, ‖f y‖ₑ := by
  have hS : MeasurableSet {y : ℝ | r < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  have hπ : ‖Real.pi⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  rw [hilbertTruncated_def, eNorm_smul]
  refine (mul_le_of_le_one_left' hπ).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hS fun y (hy : r < |x - y|) ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [eNorm_smul, ← ofReal_norm (x - y)⁻¹, norm_inv, Real.norm_eq_abs]
  gcongr

/-- For `|y - x| < r / 4` and `|x - z| > r`, the Hilbert kernels at `x` and at `y` differ by at most
the Cauchy density of scale `r`. -/
private theorem enorm_inv_pi_mul_sub_le_cauchyPDF {r : ℝ≥0} {x y z : ℝ}
    (hy : |y - x| < r / 4) (hz : r < |x - z|) :
    ‖(Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹‖ₑ ≤ cauchyPDF 0 r (dist z x) := by
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hyz : 3 / 4 * |x - z| ≤ |y - z| := by
    have := abs_sub_abs_le_abs_sub (x - z) (x - y)
    rw [sub_sub_sub_cancel_left, abs_sub_comm x y] at this
    linarith [abs_sub_comm z y, show |x - z - (x - y)| = |y - z| by ring_nf]
  have hx0 : 0 < |x - z| := hr.trans_lt hz
  have hy0 : 0 < |y - z| := by linarith
  have key : |y - x| / (|x - z| * |y - z|) ≤ r * (|x - z| ^ 2 + (r : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |x - z| ^ 2 + (r : ℝ) ^ 2 ≤ 2 * |x - z| ^ 2 := by nlinarith
    calc |y - x| * (|x - z| ^ 2 + (r : ℝ) ^ 2) ≤ r / 4 * (2 * |x - z| ^ 2) := by gcongr
      _ ≤ r * (|x - z| * (3 / 4 * |x - z|)) := by nlinarith [mul_nonneg hr (sq_nonneg |x - z|)]
      _ ≤ r * (|x - z| * |y - z|) := by gcongr
  have heq : (Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹ =
      Real.pi⁻¹ * ((y - x) / ((x - z) * (y - z))) := by
    field [abs_pos.1 hx0, abs_pos.1 hy0]
  rw [cauchyPDF_def, cauchyPDFReal_def, ← ofReal_norm, heq, norm_mul, norm_div, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le), dist_comm, Real.dist_eq, sub_zero, mul_assoc]
  simp only [Real.norm_eq_abs]
  gcongr

/-- Integration of `‖g‖` against the difference of the Hilbert kernels at `x` and at `y` over the
points at distance more than `r > 4 |y - x|` from `x` is controlled by the maximal function. -/
private theorem setLIntegral_enorm_inv_pi_mul_sub_smul_le {g : ℝ → E}
    (hg : AEMeasurable fun z ↦ ‖g z‖ₑ) {r x y : ℝ} (hy : |y - x| < r / 4) :
    ∫⁻ z in {z | r < |x - z|}, ‖((Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹) • g z‖ₑ ≤
      maximalFunction volume g x := by
  have hr : 0 < r := by linarith [abs_nonneg (y - x)]
  lift r to ℝ≥0 using hr.le
  have hanti : AntitoneOn (cauchyPDF 0 r) (Ici 0) := fun a (ha : 0 ≤ a) b _ hab ↦ by
    simp only [cauchyPDF_def, cauchyPDFReal_def, sub_zero]
    have : (0 : ℝ) < r := hr
    gcongr
  have hmass : ∫⁻ z, cauchyPDF 0 r (dist z x) = 1 := by
    have h : ∀ z, cauchyPDF 0 r (dist z x) = cauchyPDF x r z := fun z ↦ by
      simp [cauchyPDF_def, cauchyPDFReal_def, Real.dist_eq, sq_abs]
    simp_rw [h]
    exact lintegral_cauchyPDF_eq_one x (NNReal.coe_pos.1 hr).ne'
  calc _ ≤ ∫⁻ z in {z | (r : ℝ) < |x - z|}, cauchyPDF 0 r (dist z x) * ‖g z‖ₑ := by
        refine setLIntegral_mono' (measurableSet_lt measurable_const (by fun_prop)) fun z hz ↦ ?_
        rw [eNorm_smul]
        gcongr
        exact enorm_inv_pi_mul_sub_le_cauchyPDF hy hz
    _ ≤ ∫⁻ z, cauchyPDF 0 r (dist z x) * ‖g z‖ₑ := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        simpa only [hmass, one_mul] using
          lintegral_mul_le_lintegral_mul_maximalFunction (μ := volume) hanti hg x

/-- If the truncations of `g` converge at `x`, and the maximal Hilbert transform of `f - g` at `x`
is at most `δ`, then the truncations of `f` oscillate by less than `3 δ` near the cutoff `0`. -/
private theorem eventually_dist_hilbertTruncated_lt {f g : ℝ → E} {L : E} {x : ℝ} {δ : ℝ≥0}
    (hf : MemLp f 1) (hg : MemLp g 1) (hgL : HasHilbertTransformAt g L x) (hδ : 0 < δ)
    (hfg : maximalHilbertTransform (f - g) x ≤ δ) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      dist (hilbertTruncated f p.1 x) (hilbertTruncated f p.2 x) < 3 * δ := by
  have hclose (r : ℝ) (hr : 0 < r) :
      dist (hilbertTruncated f r x) (hilbertTruncated g r x) ≤ δ := by
    rw [dist_eq_norm, ← hilbertTruncated_sub
      (integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top hf x hr)
      (integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top hg x hr)]
    exact eNorm_le_coe.1 ((enorm_hilbertTruncated_le_maximalHilbertTransform _ r x).trans hfg)
  have hδ' : (0 : ℝ) < δ := hδ
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (hilbertTruncated f r x) L < 3 / 2 * δ := by
    filter_upwards [(hasHilbertTransformAt_iff_tendsto.1 hgL).eventually
      (ball_mem_nhds L (half_pos hδ')), self_mem_nhdsWithin] with r hr hr0
    linarith [dist_triangle (hilbertTruncated f r x) (hilbertTruncated g r x) L,
      hclose r hr0, mem_ball.1 hr]
  filter_upwards [h.prod_mk h] with p hp
  linarith [dist_triangle_right (hilbertTruncated f p.1 x) (hilbertTruncated f p.2 x) L]

/-- If `f - g` is small in `L¹` compared with `r t` and the truncation of `f` at `r` exceeds `2 t`,
then the maximal Hilbert transform of `g` exceeds `t`. -/
private theorem lt_maximalHilbertTransform_of_lt_enorm_hilbertTruncated {f g : ℝ → E}
    (hf : MemLp f 1) (hg : MemLp g 1) {r x : ℝ} (hr : 0 < r) {t : ℝ≥0∞}
    (hfg : ENNReal.ofReal r⁻¹ * ∫⁻ y, ‖(f - g) y‖ₑ ≤ t) (hx : 2 * t < ‖hilbertTruncated f r x‖ₑ) :
    t < maximalHilbertTransform g x := by
  refine lt_of_lt_of_le ?_ (enorm_hilbertTruncated_le_maximalHilbertTransform g r x)
  by_contra! hle
  refine hx.not_ge ?_
  rw [← sub_add_cancel f g, hilbertTruncated_add
    (integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top (hf.sub hg) x hr)
    (integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top hg x hr), two_mul]
  exact (eNorm_add_le _ _).trans (add_le_add ((enorm_hilbertTruncated_le hr _ x).trans hfg) hle)

/-- For the maximal Hilbert transform a function with finite norm in `L¹` may be replaced by an
integrable function: if a truncation of `f` is an absolutely convergent integral, then `f` is
almost everywhere strongly measurable on the open set of integration, and `f` may be replaced by `0`
off the union of all open sets with this property. -/
private theorem exists_integrable_maximalHilbertTransform_le {f : ℝ → E}
    (hf : ∫⁻ x, ‖f x‖ₑ ≠ ∞) : ∃ g : ℝ → E, Integrable g ∧ ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      ∀ x, maximalHilbertTransform f x ≤ maximalHilbertTransform g x := by
  set S := {V : Set ℝ | IsOpen V ∧ AEStronglyMeasurable f (volume.restrict V)}
  have hUo : IsOpen (⋃₀ S) := isOpen_sUnion fun V hV ↦ hV.1
  have hU : AEStronglyMeasurable f (volume.restrict (⋃₀ S)) := by
    obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S fun V hV ↦ hV.1
    have := hTc.to_subtype
    rw [← hTU, sUnion_eq_iUnion]
    exact aestronglyMeasurable_iUnion_iff.2 fun V ↦ (hTS V.property).2
  have hle : ∫⁻ x, ‖(⋃₀ S).indicator f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ :=
    lintegral_mono fun x ↦ eNorm_indicator_le_eNorm_self f x
  refine ⟨(⋃₀ S).indicator f, ⟨(aestronglyMeasurable_indicator_iff hUo.measurableSet).2 hU,
    hle.trans_lt hf.lt_top⟩, hle, fun x ↦ maximalHilbertTransform_le_iff.2 fun r hr ↦ ?_⟩
  by_cases hint : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y | r < |x - y|}
  · have hS : IsOpen {y : ℝ | r < |x - y|} := isOpen_lt continuous_const (by fun_prop)
    have hSU : {y : ℝ | r < |x - y|} ⊆ ⋃₀ S := by
      refine subset_sUnion_of_mem ⟨hS, ?_⟩
      refine ((by fun_prop : AEStronglyMeasurable (fun y ↦ x - y) _).smul
        hint.aestronglyMeasurable).congr
        ((ae_restrict_iff' hS.measurableSet).2 (.of_forall fun y (hy : r < |x - y|) ↦ ?_))
      exact smul_inv_smul₀ (abs_pos.1 (hr.trans hy)) (f y)
    refine le_of_eq_of_le ?_ (enorm_hilbertTruncated_le_maximalHilbertTransform _ r x)
    rw [hilbertTruncated_def, hilbertTruncated_def]
    congr 2
    exact setIntegral_congr_fun hS.measurableSet fun y hy ↦ by simp only [indicator_of_mem (hSU hy)]
  · rw [hilbertTruncated_def, integral_undef hint]
    simp

/-- If a set `E` fills at least half of an interval around `x`, the maximal function of its
indicator exceeds `1 / 4` at `x`. -/
private theorem lt_maximalFunction_indicator_of_le_volume_inter_ball {E : Set ℝ}
    (hE : MeasurableSet E) {x ρ : ℝ} (hρ : 0 < ρ)
    (h : ENNReal.ofReal ρ ≤ volume (E ∩ ball x ρ)) :
    4⁻¹ < maximalFunction volume (E.indicator fun _ ↦ (1 : ℝ)) x := by
  have hb : ENNReal.ofReal ρ ≠ 0 := by simpa using hρ
  refine lt_of_lt_of_le ?_ (setLAverage_le_maximalFunction volume _ x hρ)
  simp only [eNorm_indicator_eq_indicator_eNorm, eNorm_one]
  rw [setLAverage_eq, lintegral_indicator_const hE, one_mul, Measure.restrict_apply hE,
    Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.lt_div_iff_mul_lt (.inl (by simp [hb])) (.inl (by finiteness))]
  refine lt_of_lt_of_le ?_ h
  rw [← mul_assoc]
  refine (ENNReal.mul_lt_mul_left hb ENNReal.ofReal_ne_top ?_).trans_eq (one_mul _)
  rw [← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_lt_of_lt_mul (by norm_num)

end Normed

section Complete

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {g : ℝ → F}

/-- The Hilbert transform on `L²` of the part of `g` far from `x`, near `x`, compared with the
truncation of `g` at `x`: they differ by at most the maximal function of `g` at `x`. -/
private theorem ae_enorm_hilbertTruncated_le_add_maximalFunction (hg : MemLp g 2)
    (hgc : HasCompactSupport g) (r x : ℝ)
    (hfar : MemLp ({z | r < |x - z|}.indicator g) 2) :
    ∀ᵐ y, y ∈ ball x (r / 4) → ‖hilbertTruncated g r x‖ₑ ≤
      ‖rieszTransform F (1 : ℝ) (hfar.toLp _) y‖ₑ + maximalFunction volume g x := by
  have hS : MeasurableSet {z : ℝ | r < |x - z|} := measurableSet_lt measurable_const (by fun_prop)
  have hK : IsCompact (tsupport g ∩ {z | r ≤ |x - z|}) :=
    hgc.isCompact.inter_right (isClosed_le continuous_const (by fun_prop))
  have hzero : ∀ᵐ z, z ∉ tsupport g ∩ {z | r ≤ |x - z|} → hfar.toLp _ z = 0 := by
    filter_upwards [hfar.coeFn_toLp] with z hz hzK
    rw [hz]
    by_cases hzr : r < |x - z|
    · rw [indicator_of_mem hzr]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hzK ⟨h, hzr.le⟩
    · exact indicator_of_notMem hzr g
  filter_upwards [ae_rieszTransform_eq_integral (1 : ℝ) (hfar.toLp _) hK hzero] with y hy hyx
  rw [mem_ball, Real.dist_eq] at hyx
  have hr : 0 < r := by linarith [abs_nonneg (y - x)]
  have hyS (z : ℝ) (hz : r < |x - z|) : r / 2 ≤ |y - z| := by
    linarith [abs_sub_le x y z, abs_sub_comm x y]
  have hRy : rieszTransform F (1 : ℝ) (hfar.toLp _) y =
      ∫ z in {z | r < |x - z|}, (Real.pi * (y - z))⁻¹ • g z := by
    rw [hy fun h ↦ by linarith [h.2.out, abs_sub_comm x y], ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hfar.coeFn_toLp] with z hz
    rw [hz, rieszKernel_real, one_div]
    by_cases hzr : z ∈ {z | r < |x - z|} <;> simp [hzr]
  have hgi : Integrable g := memLp_one_iff_integrable.1
    (hg.mono_exponent_of_measure_support_ne_top
      (fun _ ↦ image_eq_zero_of_notMem_tsupport) hgc.isCompact.measure_lt_top.ne one_le_two)
  have hint₁ : IntegrableOn (fun z ↦ (Real.pi * (x - z))⁻¹ • g z) {z | r < |x - z|} := by
    simp only [mul_inv, mul_smul]
    exact (integrableOn_inv_sub_smul_of_memLp one_le_two ENNReal.ofNat_ne_top hg x hr).smul
      Real.pi⁻¹
  have hint₂ : IntegrableOn (fun z ↦ (Real.pi * (y - z))⁻¹ • g z) {z | r < |x - z|} := by
    refine hgi.integrableOn.bdd_smul (φ := fun z ↦ (Real.pi * (y - z))⁻¹) (Real.pi * (r / 2))⁻¹
      (by fun_prop) ?_
    refine (ae_restrict_iff' hS).2 (.of_forall fun z hz ↦ ?_)
    rw [norm_inv, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    gcongr
    exact hyS z hz
  have hsub : hilbertTruncated g r x - rieszTransform F (1 : ℝ) (hfar.toLp _) y =
      ∫ z in {z | r < |x - z|}, ((Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹) • g z := by
    simp only [sub_smul]
    rw [integral_sub hint₁ hint₂, hRy, hilbertTruncated_def, ← integral_smul]
    simp only [mul_inv, mul_smul]
  rw [← sub_add_cancel (hilbertTruncated g r x), add_comm ‖_‖ₑ]
  refine (eNorm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [hsub]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_enorm_inv_pi_mul_sub_smul_le hg.aestronglyMeasurable.eNorm hyx)

/-- **The local comparison.** A truncation of `g` at `x` is controlled by the maximal function at
`x` and, at almost every point close to `x`, by the `L²` Hilbert transforms of `g` and of the part
of `g` near `x`. -/
private theorem ae_enorm_hilbertTruncated_le (hg : MemLp g 2) (hgc : HasCompactSupport g)
    (r x : ℝ) (hnear : MemLp ((closedBall x r).indicator g) 2) :
    ∀ᵐ y, y ∈ ball x (r / 4) → ‖hilbertTruncated g r x‖ₑ ≤
      ‖rieszTransform F (1 : ℝ) (hg.toLp g) y‖ₑ +
        ‖rieszTransform F (1 : ℝ) (hnear.toLp _) y‖ₑ + maximalFunction volume g x := by
  have hset : {z : ℝ | r < |x - z|} = (closedBall x r)ᶜ := by
    ext z
    simp [Real.dist_eq, abs_sub_comm x z]
  have hfar : MemLp ({z | r < |x - z|}.indicator g) 2 :=
    hg.indicator (hset ▸ measurableSet_closedBall.compl.nullMeasurableSet)
  have hsub : hfar.toLp _ = hg.toLp g - hnear.toLp _ := by
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    rw [hset, indicator_compl]
  filter_upwards [ae_enorm_hilbertTruncated_le_add_maximalFunction hg hgc r x hfar,
    Lp.coeFn_sub (rieszTransform F (1 : ℝ) (hg.toLp g)) (rieszTransform F (1 : ℝ) (hnear.toLp _))]
    with y hy hRy hyx
  refine (hy hyx).trans ?_
  rw [hsub, map_sub, hRy, Pi.sub_apply]
  gcongr
  exact eNorm_sub_le

/-- The two bounds for the auxiliary constant `η = (8 (A + 1))⁻¹` in the next lemma. -/
private theorem inv_le_one_and_mul_mul_inv_le_one (A : ℝ≥0) :
    (8 * (A + 1))⁻¹ ≤ 1 ∧ A * (8 * (8 * (A + 1))⁻¹) ≤ 1 := by
  constructor
  · refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ≥0) ≤ 8 * 1 := by norm_num
      _ ≤ 8 * (A + 1) := by gcongr; exact le_add_self
  · calc A * (8 * (8 * (A + 1))⁻¹) ≤ (A + 1) * (8 * (8 * (A + 1))⁻¹) := by gcongr; exact le_self_add
      _ = 1 := by field

/-- If the maximal Hilbert transform of `g` at `x` exceeds `4 s` while the maximal function of `g`
at `x` is at most a small multiple of `s`, then the set where the `L²` Hilbert transform of `g`
exceeds `s` has density at least `1 / 2` in an interval around `x`, so that the maximal function of
its indicator exceeds `1 / 4` at `x`. Here `A` is a weak type constant of the `L²` Hilbert
transform. -/
private theorem lt_maximalFunction_indicator_of_lt_maximalHilbertTransform {A s : ℝ≥0}
    (hA : ∀ (f : Lp F 2 (volume : Measure ℝ)) (t : ℝ≥0∞),
      t * volume {x | t < ‖rieszTransform F (1 : ℝ) f x‖ₑ} ≤ A * eLpNorm f 1 volume)
    (hg : MemLp g 2) (hgc : HasCompactSupport g) {x : ℝ}
    (hx : 4 * (s : ℝ≥0∞) < maximalHilbertTransform g x)
    (hM : maximalFunction volume g x ≤ ((8 * (A + 1))⁻¹ : ℝ≥0) * s) :
    4⁻¹ < maximalFunction volume ({y | (s : ℝ≥0∞) < ‖rieszTransform F (1 : ℝ) (hg.toLp g) y‖ₑ
      }.indicator fun _ ↦ (1 : ℝ)) x := by
  have hs : s ≠ 0 := by
    rintro rfl
    have hgm := hg.aestronglyMeasurable.eNorm
    have h0 : ∫⁻ y, ‖g y‖ₑ = 0 := (lintegral_eq_zero_iff' hgm).2
      (ae_enorm_eq_zero_of_maximalFunction_eq_zero hgm (by simpa using hM))
    refine hx.not_ge (maximalHilbertTransform_le_iff.2 fun r hr ↦ ?_)
    exact (enorm_hilbertTruncated_le hr g x).trans (by simp [h0])
  set η : ℝ≥0 := (8 * (A + 1))⁻¹
  obtain ⟨hη, hAη⟩ : η ≤ 1 ∧ A * (8 * η) ≤ 1 := inv_le_one_and_mul_mul_inv_le_one A
  obtain ⟨r, hr, hx⟩ := by
    simpa only [maximalHilbertTransform_def, lt_iSup_iff, exists_prop] using hx
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 4 * ρ := ⟨r / 4, by ring⟩
  have hρ : 0 < ρ := by linarith
  set b : ℝ≥0∞ := ENNReal.ofReal ρ
  have hnear : MemLp ((closedBall x (4 * ρ)).indicator g) 2 :=
    hg.indicator measurableSet_closedBall.nullMeasurableSet
  set E := {y | (s : ℝ≥0∞) < ‖rieszTransform F (1 : ℝ) (hg.toLp g) y‖ₑ}
  set N := {y | (s : ℝ≥0∞) < ‖rieszTransform F (1 : ℝ) (hnear.toLp _) y‖ₑ}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Lp.stronglyMeasurable _).eNorm
  -- The near part is small in `L¹`, so its transform is large only on a small set.
  have hN : volume N ≤ b := by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hs) ENNReal.coe_ne_top).1
      ((hA _ s).trans ?_)
    rw [eLpNorm_congr_ae hnear.coeFn_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
      measurableSet_closedBall.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable.restrict]
    have h8 : volume (closedBall x (4 * ρ)) = 8 * b := by
      rw [Real.volume_closedBall, ← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
      norm_num [b]
    calc _ ≤ (A : ℝ≥0∞) * (8 * b * (η * s)) := by
          grw [setLIntegral_closedBall_le_measure_mul_maximalFunction, h8, hM]
      _ = ((A * (8 * η) : ℝ≥0) : ℝ≥0∞) * (s * b) := by push_cast; ring
      _ ≤ s * b := mul_le_of_le_one_left' (by exact_mod_cast hAη)
  have hball : volume (ball x ρ) = b + b := by
    rw [Real.volume_ball, two_mul, ENNReal.ofReal_add hρ.le hρ.le]
  have hcover : volume (ball x ρ) ≤ volume (E ∩ ball x ρ) + volume N := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [ae_enorm_hilbertTruncated_le hg hgc _ x hnear] with y hy hyx
    by_contra hcon
    have hyE : y ∉ E := fun h ↦ hcon (.inl ⟨h, hyx⟩)
    have hyN : y ∉ N := fun h ↦ hcon (.inr h)
    refine hx.not_ge ((hy (by rwa [mul_div_cancel_left₀ _ four_ne_zero])).trans ?_)
    calc _ ≤ (s + s + η * s : ℝ≥0∞) := by gcongr <;> exact not_lt.1 ‹_›
      _ ≤ s + s + 1 * s := by gcongr; exact_mod_cast hη
      _ ≤ 4 * s := by rw [show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num]; simp [add_mul]
  have hEb : b ≤ volume (E ∩ ball x ρ) := by
    rw [hball] at hcover
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hcover.trans (by gcongr))
  exact lt_maximalFunction_indicator_of_le_volume_inter_ball hE hρ hEb

variable (F) in
/-- The weak type bound for the maximal Hilbert transform of square-integrable functions of compact
support. -/
private theorem exists_mul_volume_lt_maximalHilbertTransform_le_of_hasCompactSupport :
    ∃ C : ℝ≥0, ∀ g : ℝ → F, MemLp g 2 → HasCompactSupport g → ∀ t : ℝ≥0,
      t * volume {x | (t : ℝ≥0∞) < maximalHilbertTransform g x} ≤ C * ∫⁻ x, ‖g x‖ₑ := by
  obtain ⟨A, hA⟩ :=
    (hasStandardKernel_rieszTransform (F := F) (1 : ℝ)).exists_mul_volume_lt_enorm_le
  set η : ℝ≥0 := (8 * (A + 1))⁻¹
  have hη0 : η ≠ 0 := by positivity
  refine ⟨4 * (η⁻¹ * 4 + 16 * A), fun g hg hgc t ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s := ⟨t / 4, (mul_div_cancel₀ t four_ne_zero).symm⟩
  set I := ∫⁻ x, ‖g x‖ₑ
  set E := {y | (s : ℝ≥0∞) < ‖rieszTransform F (1 : ℝ) (hg.toLp g) y‖ₑ}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Lp.stronglyMeasurable _).eNorm
  have hsub : {x | ((4 * s : ℝ≥0) : ℝ≥0∞) < maximalHilbertTransform g x} ⊆
      {x | (η * s : ℝ≥0∞) < maximalFunction volume g x} ∪
        {x | 4⁻¹ < maximalFunction volume (E.indicator fun _ ↦ (1 : ℝ)) x} := fun x hx ↦
    (lt_or_ge (η * s : ℝ≥0∞) (maximalFunction volume g x)).imp_right fun hM ↦
      lt_maximalFunction_indicator_of_lt_maximalHilbertTransform hA hg hgc
        (by simpa using hx) hM
  have h₁ : s * volume {x | (η * s : ℝ≥0∞) < maximalFunction volume g x} ≤ η⁻¹ * 4 * I := by
    have h := mul_measure_lt_maximalFunction_le volume g (η * s)
    rw [Module.finrank_self, pow_one] at h
    calc _ = (η : ℝ≥0∞)⁻¹ * (η * s * volume {x | (η * s : ℝ≥0∞) < maximalFunction volume g x}) := by
          rw [mul_assoc, ← mul_assoc _ (η : ℝ≥0∞), ENNReal.inv_mul_cancel (by simpa) (by simp),
            one_mul]
      _ ≤ _ := by rw [mul_assoc _ 4, ENNReal.coe_inv hη0]; gcongr
  have h₂ : s * volume {x | 4⁻¹ < maximalFunction volume (E.indicator fun _ ↦ (1 : ℝ)) x} ≤
      16 * A * I := by
    have h := mul_measure_lt_maximalFunction_le volume (E.indicator fun _ ↦ (1 : ℝ)) 4⁻¹
    simp only [eNorm_indicator_eq_indicator_eNorm, eNorm_one] at h
    rw [Module.finrank_self, pow_one, lintegral_indicator_const hE, one_mul, ENNReal.inv_mul_le_iff
      (by norm_num) (by norm_num)] at h
    have hI : eLpNorm (hg.toLp g) 1 volume = I := by
      rw [eLpNorm_congr_ae hg.coeFn_toLp, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    calc _ ≤ s * (4 * (4 * volume E)) := by gcongr
      _ = 16 * (s * volume E) := by ring
      _ ≤ 16 * (A * I) := by grw [hA (hg.toLp g) s, hI]
      _ = _ := by ring
  calc _ ≤ ((4 * s : ℝ≥0) : ℝ≥0∞) * (_ + _) := by grw [hsub, measure_union_le]
    _ = 4 * (s * _ + s * _) := by push_cast; ring
    _ ≤ 4 * (η⁻¹ * 4 * I + 16 * A * I) := mul_le_mul_right (add_le_add h₁ h₂) 4
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hη0]
                push_cast; ring

end Complete

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {f : ℝ → F}

/-- Without completeness the integrals defining the truncations are `0`. -/
private theorem hilbertTruncated_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (f : ℝ → F)
    (r x : ℝ) : hilbertTruncated f r x = 0 := by
  rw [hilbertTruncated_def, integral_of_not_completeSpace hF, smul_zero]

/-- The passage from compactly supported to integrable functions, for truncations bounded away
from `0`. -/
private theorem mul_volume_exists_lt_enorm_hilbertTruncated_le {C : ℝ≥0}
    (hC : ∀ g : ℝ → F, MemLp g 2 → HasCompactSupport g → ∀ t : ℝ≥0,
      t * volume {x | (t : ℝ≥0∞) < maximalHilbertTransform g x} ≤ C * ∫⁻ x, ‖g x‖ₑ)
    (hf : Integrable f) (t : ℝ≥0) (n : ℕ) :
    t * volume {x | ∃ r : ℝ, ((n : ℝ) + 1)⁻¹ < r ∧ 2 * (t : ℝ≥0∞) < ‖hilbertTruncated f r x‖ₑ} ≤
      C * (2 * ∫⁻ x, ‖f x‖ₑ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hf1 : MemLp f 1 := memLp_one_iff_integrable.2 hf
  -- A continuous approximation of compact support in `L¹`, with at most twice the norm of `f`.
  obtain ⟨g, hgc, hg, hfg, hgI⟩ : ∃ g : ℝ → F, HasCompactSupport g ∧ Continuous g ∧
      ∫⁻ x, ‖(f - g) x‖ₑ ≤ t / (n + 1) ∧ ∫⁻ x, ‖g x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
    rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ) 0 with h0 | h0
    · exact ⟨0, HasCompactSupport.zero, continuous_zero, by simp [h0], by simp⟩
    obtain ⟨g, hgc, hfg, hg, hg1⟩ := hf1.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.one_ne_top (ε := min (∫⁻ x, ‖f x‖ₑ) (t / (n + 1)))
      (by simp [h0, ht, ENNReal.div_eq_zero_iff])
    rw [eLpNorm_one_eq_lintegral_eNorm (hf1.sub hg1).aestronglyMeasurable] at hfg
    refine ⟨g, hgc, hg, hfg.trans (min_le_right _ _), ?_⟩
    calc ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, (‖f x‖ₑ + ‖(f - g) x‖ₑ) := lintegral_mono fun x ↦ by
          simpa using eNorm_sub_le (a := f x) (b := (f - g) x)
      _ = _ := lintegral_add_left' hf1.aestronglyMeasurable.eNorm _
      _ ≤ _ := by rw [two_mul]; exact add_le_add_right (hfg.trans (min_le_left _ _)) _
  refine le_trans (mul_le_mul_right (measure_mono ?_) _)
    ((hC g (hg.memLp_of_hasCompactSupport hgc) hgc t).trans (mul_le_mul_right hgI _))
  rintro x ⟨r, hr, hx⟩
  have hr0 : 0 < r := (by positivity : (0 : ℝ) < _).trans hr
  refine lt_maximalHilbertTransform_of_lt_enorm_hilbertTruncated hf1
    (hg.memLp_of_hasCompactSupport hgc) hr0 ?_ hx
  have hrn : ENNReal.ofReal r⁻¹ ≤ n + 1 := by
    rw [← Nat.cast_add_one, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact (inv_lt_of_inv_lt₀ (by positivity) hr).le)
  grw [hfg, hrn, ENNReal.mul_div_le]

/-- The weak type bound for integrable functions, from that for functions of compact support. -/
private theorem mul_volume_lt_maximalHilbertTransform_le {C : ℝ≥0}
    (hC : ∀ g : ℝ → F, MemLp g 2 → HasCompactSupport g → ∀ t : ℝ≥0,
      t * volume {x | (t : ℝ≥0∞) < maximalHilbertTransform g x} ≤ C * ∫⁻ x, ‖g x‖ₑ)
    (hf : Integrable f) (t : ℝ≥0∞) :
    t * volume {x | t < maximalHilbertTransform f x} ≤ (4 * C : ℝ≥0) * ∫⁻ x, ‖f x‖ₑ := by
  induction t with
  | top => simp
  | coe t =>
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, (mul_div_cancel₀ t two_ne_zero).symm⟩
  have hmono : Monotone fun m : ℕ ↦ {x | ∃ r : ℝ, ((m : ℝ) + 1)⁻¹ < r ∧
      2 * (u : ℝ≥0∞) < ‖hilbertTruncated f r x‖ₑ} := fun _ _ hmn _ ⟨r, hr, hx⟩ ↦
    ⟨r, (inv_anti₀ (by positivity) (by gcongr)).trans_lt hr, hx⟩
  have hunion : {x | ((2 * u : ℝ≥0) : ℝ≥0∞) < maximalHilbertTransform f x} =
      ⋃ n : ℕ, {x | ∃ r : ℝ, ((n : ℝ) + 1)⁻¹ < r ∧
        2 * (u : ℝ≥0∞) < ‖hilbertTruncated f r x‖ₑ} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, ENNReal.coe_mul, ENNReal.coe_ofNat]
    refine ⟨fun hx ↦ ?_, fun ⟨_, r, _, hx⟩ ↦
      hx.trans_le (enorm_hilbertTruncated_le_maximalHilbertTransform f r x)⟩
    rw [maximalHilbertTransform_def] at hx
    simp only [lt_iSup_iff, exists_prop] at hx
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨n, r, by rwa [← one_div], hx⟩
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  calc _ = 2 * (u * volume _) := by push_cast; ring
    _ ≤ 2 * (C * (2 * ∫⁻ x, ‖f x‖ₑ)) := mul_le_mul_right
        (mul_volume_exists_lt_enorm_hilbertTruncated_le hC hf u n) 2
    _ = _ := by push_cast; ring

variable (F) in
/-- **The maximal Hilbert transform is of weak type `(1, 1)`**: there is a constant `C` with
`t · |{x | H^* f (x) > t}| ≤ C ‖f‖₁` for every `f` with values in the complex inner product space
`F` and every `t`.

No integrability hypothesis is needed: the bound is vacuous when `∫⁻ x, ‖f x‖ₑ = ∞`, and truncations
whose integrand is not almost everywhere strongly measurable are `0`. -/
theorem exists_mul_volume_lt_maximalHilbertTransform_le :
    ∃ C : ℝ≥0, ∀ (f : ℝ → F) (t : ℝ≥0∞),
      t * volume {x | t < maximalHilbertTransform f x} ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  by_cases hF : CompleteSpace F
  swap
  · refine ⟨0, fun f t ↦ ?_⟩
    simp [maximalHilbertTransform_def, hilbertTruncated_eq_zero_of_not_completeSpace hF]
  obtain ⟨C, hC⟩ := exists_mul_volume_lt_maximalHilbertTransform_le_of_hasCompactSupport F
  -- The constant is nonzero, so the bound holds when the right-hand side has an infinite integral.
  refine ⟨4 * C + 1, fun f t ↦ ?_⟩
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ) ∞ with hI | hI
  · simp [hI, ENNReal.mul_top]
  obtain ⟨g, hg, hgf, hfg⟩ := exists_integrable_maximalHilbertTransform_le hI
  calc _ ≤ t * volume {x | t < maximalHilbertTransform g x} :=
        mul_le_mul_right (measure_mono fun x hx ↦ lt_of_lt_of_le hx (hfg x)) _
    _ ≤ (4 * C : ℝ≥0) * ∫⁻ x, ‖g x‖ₑ := mul_volume_lt_maximalHilbertTransform_le hC hg t
    _ ≤ _ := mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) hgf

variable (F) in
/-- **Kolmogorov's theorem**: the principal value of the Hilbert transform is of weak type `(1, 1)`,
`t · |{x | ‖H f (x)‖ > t}| ≤ C ‖f‖₁` for every `f` with values in the complex inner product space
`F` and every `t`. -/
theorem exists_mul_volume_lt_enorm_hilbertTransform_le :
    ∃ C : ℝ≥0, ∀ (f : ℝ → F) (t : ℝ≥0∞),
      t * volume {x | t < ‖hilbertTransform f x‖ₑ} ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨C, hC⟩ := exists_mul_volume_lt_maximalHilbertTransform_le F
  refine ⟨C, fun f t ↦ le_trans ?_ (hC f t)⟩
  gcongr with x
  exact enorm_hilbertTransform_le_maximalHilbertTransform f x

/-- For integrable `f`, the oscillation of the truncations as the cutoff tends to `0` is less than
`3 δ` almost everywhere. -/
private theorem ae_eventually_dist_hilbertTruncated_lt (hf : Integrable f) {δ : ℝ≥0}
    (hδ : δ ≠ 0) : ∀ᵐ x, ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      dist (hilbertTruncated f p.1 x) (hilbertTruncated f p.2 x) < 3 * δ := by
  obtain ⟨C, hC⟩ := exists_mul_volume_lt_maximalHilbertTransform_le F
  have hf1 : MemLp f 1 := memLp_one_iff_integrable.2 hf
  have hle (ε : ℝ) (hε : 0 < ε) : δ * volume {x | ¬∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      dist (hilbertTruncated f p.1 x) (hilbertTruncated f p.2 x) < 3 * δ} ≤
        C * ENNReal.ofReal ε := by
    obtain ⟨g, hgc, hg, hfg⟩ := hf1.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hε
    have hg1 : MemLp g 1 := hg.continuous.memLp_of_hasCompactSupport hgc
    rw [eLpNorm_one_eq_lintegral_eNorm (hf1.sub hg1).aestronglyMeasurable] at hfg
    obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
    refine le_trans (mul_le_mul_right (measure_mono fun x hx ↦ ?_) _)
      ((hC (f - g) δ).trans (mul_le_mul_right hfg _))
    by_contra hM
    exact hx (eventually_dist_hilbertTruncated_lt hf1 hg1 (hasHilbertTransformAt_of_holderOnWith
      le_rfl ENNReal.one_ne_top hg1 one_pos one_pos (hK.holderWith.holderOnWith _))
      (pos_iff_ne_zero.2 hδ) (not_lt.1 hM))
  have hlim : Tendsto (fun ε ↦ (C : ℝ≥0∞) * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε ↦ (C : ℝ≥0∞) * ENNReal.ofReal ε) (𝓝 0) (𝓝 (C * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (.inr ENNReal.coe_ne_top)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 := nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle))
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hδ)

/-- **Almost everywhere existence of the principal value.** For integrable `f` with values in a
complex inner product space, the truncations `H^{(ε)} f (x)` converge to `H f (x)` as `ε → 0⁺` for
almost every `x`. -/
theorem ae_hasHilbertTransformAt_of_integrable (hf : Integrable f) :
    ∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x := by
  by_cases hF : CompleteSpace F
  swap
  · refine .of_forall fun x ↦ hasHilbertTransformAt_hilbertTransform_iff.2 ⟨0, ?_⟩
    simp [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_eq_zero_of_not_completeSpace hF]
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_eventually_dist_hilbertTruncated_lt hf
    (δ := (n + 1 : ℝ≥0)⁻¹) (by positivity)] with x hx
  refine hasHilbertTransformAt_hilbertTransform_iff.2 ?_
  simp only [hasHilbertTransformAt_iff_tendsto]
  refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨inferInstance,
    Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε ↦ ?_⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
  filter_upwards [hx n] with p hp
  refine hp.trans ?_
  push_cast
  rw [one_div] at hn
  linarith

end TauCeti
