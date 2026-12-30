/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Data.ENNReal.Holder

/-!
# Pointwise bounds for the Cauchy transform of supercritical data

For compactly supported `Lᵖ` data with `p > 2`, the Cauchy integrand is integrable at every pole
by `HasCompactSupport.integrable_sub_inv_smul_of_memLp`. On an output disc its norm is bounded
by the input `Lᵖ` norm times the `L^q` norm of the reciprocal kernel truncated at the sum of
the input and output radii, where `q` is conjugate to `p`. This norm is finite because `q < 2`.
These bounds are useful for Cauchy integral equations with rough zeroth-order coefficients.
The exponent hypotheses are expressed by a Hölder conjugate pair, allowing `p = ∞`, `q = 1`.
For bounded data the transform is moreover continuous on the whole plane
(`TauCeti.continuous_cauchyTransform_of_norm_le`), since moving the pole moves the reciprocal
kernel continuously in `L¹` on the support disc. On supercritical data supported in discs the
transform is subtractive (`TauCeti.cauchyTransform_sub_of_memLp`), commutes with continuous
complex-linear maps between complete coefficient spaces
(`ContinuousLinearMap.cauchyTransform_comp_comm_of_memLp`), and is continuous
(`TauCeti.continuous_cauchyTransform_of_memLp`): cutting off the large values of the data leaves
bounded data, and changes the transform uniformly on each disc by at most the pointwise bound
applied to the `Lᵖ` norm of the removed part. The transform also depends continuously on such data:
if data supported in one disc converge in `Lᵖ`, then their transforms converge at every point
(`TauCeti.tendsto_cauchyTransform_of_tendsto_eLpNorm_sub`). Each of these four results has a form
taking the exponent condition as `2 < p` instead of a Hölder conjugate pair, with the suffix
`_of_two_lt`.

The normalization is `T f = π⁻¹ ∫ (w - z)⁻¹ • f z`, inverting
`bar∂ = (∂ₛ + i ∂ₜ)/2`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 2.3.5 (the Cauchy integral equation in the similarity principle).
-/

public noncomputable section

open MeasureTheory Metric Set Function Filter Topology
open scoped ENNReal Convolution

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F} {c w : ℂ} {r R : ℝ} {p q : ENNReal}

/-- Supercritical compactly supported data have an absolutely convergent Cauchy integral at
every point. The conjugate exponent condition includes the bounded-data endpoint. -/
theorem integrable_sub_inv_smul_of_memLp [p.HolderConjugate q] (hq : q < 2)
    (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (w : ℂ) :
    Integrable (fun z ↦ (w - z)⁻¹ • f z) volume := by
  have hw : w ∈ closedBall c (dist w c) := mem_closedBall.mpr le_rfl
  have hk := memLp_truncatedCauchyKernel hq (r + dist w c)
  have hi : Integrable (fun z ↦ truncatedCauchyKernel (r + dist w c) z • f (w - z)) := by
    simpa only [ContinuousLinearMap.lsmul_apply] using
      (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℂ) hk hf w).integrable
  have hi' := hi.congr (ae_of_all _ (truncatedCauchyKernel_smul_eq hs hw))
  simpa only [sub_sub_cancel] using hi'.comp_sub_left w

/-- The planar Cauchy integrand of compactly supported `Lᵖ` data is integrable at each pole
for every `p > 2`, including `p = ∞`. -/
theorem _root_.HasCompactSupport.integrable_sub_inv_smul_of_memLp
    (hc : HasCompactSupport f) {p : ℝ≥0∞} (hp : 2 < p)
    (hf : MemLp f p volume) (z : ℂ) :
    Integrable (fun x ↦ (z - x)⁻¹ • f x) volume := by
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  exact TauCeti.integrable_sub_inv_smul_of_memLp
    (ENNReal.HolderConjugate.lt_two (q := ENNReal.conjExponent p) hp)
    hf ((subset_tsupport f).trans hR) z

/-- The pointwise Cauchy-transform bound on a fixed output disc. Its explicit kernel factor
is finite for `q < 2`; the constant is independent of the data and of the pole in that disc. -/
theorem enorm_cauchyTransform_le [p.HolderConjugate q] (hf : AEStronglyMeasurable f volume)
    (hs : support f ⊆ closedBall c r) (hw : w ∈ closedBall c R) :
    ‖cauchyTransform f w‖ₑ ≤ ENNReal.ofReal Real.pi⁻¹ *
      eLpNorm (truncatedCauchyKernel (r + R)) q volume * eLpNorm f p volume := by
  rw [cauchyTransform_eq_truncatedCauchyKernel_convolution hs hw, eNorm_smul]
  have hπ : ‖(Real.pi : ℂ)⁻¹‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hπ]
  calc
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
        (‖(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (truncatedCauchyKernel (r + R)) q volume * eLpNorm f p volume) := by
      gcongr
      exact eNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℂ)
        (measurable_truncatedCauchyKernel _).aestronglyMeasurable hf w
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
        (1 * eLpNorm (truncatedCauchyKernel (r + R)) q volume * eLpNorm f p volume) := by
      gcongr
      exact ContinuousLinearMap.opENorm_lsmul_le
    _ = _ := by rw [one_mul, mul_assoc]

/-- A finite real bound for the Cauchy transform on a fixed output disc, uniform in the pole
and in the data. The constant depends only on the two radii and the conjugate exponent. -/
theorem norm_cauchyTransform_le [p.HolderConjugate q] (hq : q < 2)
    (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (hw : w ∈ closedBall c R) :
    ‖cauchyTransform f w‖ ≤ Real.pi⁻¹ *
      (eLpNorm (truncatedCauchyKernel (r + R)) q volume).toReal *
        (eLpNorm f p volume).toReal := by
  have hk := memLp_truncatedCauchyKernel hq (r + R)
  have hb := enorm_cauchyTransform_le (p := p) (q := q) hf.aestronglyMeasurable hs hw
  have hfin : ENNReal.ofReal Real.pi⁻¹ *
      eLpNorm (truncatedCauchyKernel (r + R)) q volume * eLpNorm f p volume ≠ ⊤ := by
    finiteness
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    toReal_eNorm] using ENNReal.toReal_mono hfin hb

/-- The Cauchy transform is subtractive on supercritical data supported in closed discs. -/
theorem cauchyTransform_sub_of_memLp [p.HolderConjugate q] (hq : q < 2) {g : ℂ → F} {c' : ℂ}
    {r' : ℝ} (hf : MemLp f p volume) (hfs : support f ⊆ closedBall c r) (hg : MemLp g p volume)
    (hgs : support g ⊆ closedBall c' r') :
    cauchyTransform (f - g) = cauchyTransform f - cauchyTransform g := by
  funext w
  simp only [cauchyTransform_apply, Pi.sub_apply, smul_sub]
  rw [integral_sub (integrable_sub_inv_smul_of_memLp hq hf hfs w)
    (integrable_sub_inv_smul_of_memLp hq hg hgs w), smul_sub]

/-- The Cauchy transform of supercritical data supported in a closed disc commutes with continuous
complex-linear maps between complete coefficient spaces, at every point. -/
theorem _root_.ContinuousLinearMap.cauchyTransform_comp_comm_of_memLp [p.HolderConjugate q]
    (hq : q < 2) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace F]
    [CompleteSpace G] (L : F →L[ℂ] G) (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r)
    (w : ℂ) : cauchyTransform (fun z ↦ L (f z)) w = L (cauchyTransform f w) :=
  L.cauchyTransform_comp_comm (integrable_sub_inv_smul_of_memLp hq hf hs w)

/-- If supercritical data supported in one closed disc converge in `Lᵖ`, then their Cauchy
transforms converge at every point. -/
theorem tendsto_cauchyTransform_of_tendsto_eLpNorm_sub [p.HolderConjugate q] (hq : q < 2)
    {ι : Type*} {l : Filter ι} {g : ι → ℂ → F} (hg : ∀ i, MemLp (g i) p volume)
    (hf : MemLp f p volume) (hgs : ∀ i, support (g i) ⊆ closedBall c r)
    (hfs : support f ⊆ closedBall c r)
    (hlim : Tendsto (fun i ↦ eLpNorm (g i - f) p volume) l (𝓝 0)) (w : ℂ) :
    Tendsto (fun i ↦ cauchyTransform (g i) w) l (𝓝 (cauchyTransform f w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul
    (Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (r + dist w c)) q volume).toReal)
  rw [ENNReal.toReal_zero, mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  rw [← Pi.sub_apply, ← cauchyTransform_sub_of_memLp hq (hg i) (hgs i) hf hfs]
  exact norm_cauchyTransform_le hq ((hg i).sub hf)
    ((support_sub _ _).trans (union_subset (hgs i) hfs)) (mem_closedBall.2 le_rfl)

/-- The difference of two values of the Cauchy transform of data supported in a closed disc is
the integral over the disc of the difference of the two reciprocal kernels against the data. -/
theorem cauchyTransform_sub_cauchyTransform_eq_setIntegral [p.HolderConjugate q] (hq : q < 2)
    (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (w w' : ℂ) :
    cauchyTransform f w' - cauchyTransform f w =
      (Real.pi : ℂ)⁻¹ • ∫ z in closedBall c r, ((w' - z)⁻¹ - (w - z)⁻¹) • f z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [notMem_support.1 fun h ↦ hz (hs h)],
    cauchyTransform_apply, cauchyTransform_apply, ← smul_sub]
  simp only [sub_smul]
  rw [integral_sub (integrable_sub_inv_smul_of_memLp hq hf hs w')
    (integrable_sub_inv_smul_of_memLp hq hf hs w)]

/-- **Continuity of the Cauchy transform of bounded data.** The Cauchy transform of an essentially
bounded measurable map supported in a closed disc is continuous on the whole plane: moving the
pole moves the reciprocal kernel continuously in `L¹` on the disc. -/
theorem continuous_cauchyTransform_of_norm_le (hf : AEStronglyMeasurable f volume)
    (hs : support f ⊆ closedBall c r) {M : ℝ} (hM : ∀ᵐ z, ‖f z‖ ≤ M) :
    Continuous (cauchyTransform f) := by
  have hfM : MemLp f ∞ volume := memLp_top_of_bound hf M hM
  -- the difference of two values is controlled by the `L¹` distance of the moved kernels
  have hbound (w w' : ℂ) : ‖cauchyTransform f w' - cauchyTransform f w‖ ≤
      Real.pi⁻¹ * (M * ∫ z in closedBall c r, ‖(z - w')⁻¹ - (z - w)⁻¹‖) := by
    have hk : IntegrableOn (fun z ↦ (w' - z)⁻¹ - (w - z)⁻¹) (closedBall c r) :=
      ((Complex.locallyIntegrable_sub_inv w').integrableOn_isCompact
        (isCompact_closedBall c r)).sub
        ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall c r))
    have hnorm (z : ℂ) : ‖(z - w')⁻¹ - (z - w)⁻¹‖ = ‖(w' - z)⁻¹ - (w - z)⁻¹‖ := by
      rw [← neg_sub w' z, ← neg_sub w z, inv_neg, inv_neg, neg_sub_neg, norm_sub_rev]
    calc ‖cauchyTransform f w' - cauchyTransform f w‖
        = Real.pi⁻¹ * ‖∫ z in closedBall c r, ((w' - z)⁻¹ - (w - z)⁻¹) • f z‖ := by
          rw [cauchyTransform_sub_cauchyTransform_eq_setIntegral (p := ∞) (q := 1) (by norm_num)
            hfM hs, norm_smul]
          simp
      _ ≤ Real.pi⁻¹ * ∫ z in closedBall c r, M * ‖(w' - z)⁻¹ - (w - z)⁻¹‖ := by
          gcongr
          refine norm_integral_le_of_norm_le (hk.norm.const_mul M)
            ((ae_restrict_of_ae hM).mono fun z hz ↦ ?_)
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = Real.pi⁻¹ * (M * ∫ z in closedBall c r, ‖(z - w')⁻¹ - (z - w)⁻¹‖) := by
          simp only [hnorm, integral_const_mul]
  refine continuous_iff_continuousAt.2 fun w ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim := (tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
    (tendsto_id (x := 𝓝 w)) c r).const_mul M |>.const_mul Real.pi⁻¹
  simp only [mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun w' ↦ hbound w w') hlim

/-- **Continuity of the Cauchy transform of supercritical data.** The Cauchy transform of `Lᵖ`
data supported in a closed disc, with `p` conjugate to some `q < 2`, so `p > 2`, is continuous on
the whole plane. The data are bounded data plus a part of small `Lᵖ` norm, whose transform is
uniformly small on every disc by `TauCeti.norm_cauchyTransform_le`. -/
theorem continuous_cauchyTransform_of_memLp [p.HolderConjugate q] (hq : q < 2)
    (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) :
    Continuous (cauchyTransform f) := by
  refine continuous_iff_continuousAt.2 fun w ↦
    continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set R := dist w c + 1
  set K := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (r + R)) q volume).toReal
  have hK : 0 ≤ K := by positivity
  -- the large values of `f` have small `Lᵖ` norm
  obtain ⟨M, hM⟩ := hf.eLpNorm_indicator_norm_ge_le
    (ENNReal.ofReal_pos.2 (show 0 < ε / 2 / (K + 1) by positivity))
  set fb := {x | M ≤ ‖f x‖₊}.indicator f
  have hfbm : AEStronglyMeasurable fb volume := hf.aestronglyMeasurable.indicator₀
    (nullMeasurableSet_le aemeasurable_const
      (measurable_coe_nnreal_real.comp_aemeasurable hf.aestronglyMeasurable.nnNorm.aemeasurable))
  have hfb : MemLp fb p volume :=
    hf.of_le hfbm (ae_of_all _ fun x ↦ norm_indicator_le_norm_self f x)
  have hfbs : support fb ⊆ closedBall c r := by
    rw [support_indicator]
    exact inter_subset_right.trans hs
  -- the rest is bounded, so its transform is continuous
  have hfg : MemLp (f - fb) p volume := hf.sub hfb
  have hfgs : support (f - fb) ⊆ closedBall c r :=
    (support_sub _ _).trans (union_subset hs hfbs)
  have hbd (x : ℂ) : ‖(f - fb) x‖ ≤ max M 0 := by
    simp only [fb, Pi.sub_apply]
    by_cases hx : M ≤ ‖f x‖₊
    · rw [indicator_of_mem (show x ∈ {x | M ≤ ‖f x‖₊} from hx), sub_self, norm_zero]
      exact le_max_right _ _
    · rw [indicator_of_notMem (show x ∉ {x | M ≤ ‖f x‖₊} from hx), sub_zero]
      exact (le_of_lt (not_le.1 hx)).trans (le_max_left _ _)
  refine ⟨closedBall w 1, closedBall_mem_nhds w one_pos, cauchyTransform (f - fb),
    (continuous_cauchyTransform_of_norm_le hfg.aestronglyMeasurable hfgs
      (ae_of_all _ hbd)).continuousAt, fun y hy ↦ hεu ?_⟩
  -- on the disc about `w`, the two transforms differ by the transform of the large values
  have hyR : y ∈ closedBall c R := by
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y w c]
  have hdiff : cauchyTransform f y - cauchyTransform (f - fb) y = cauchyTransform fb y := by
    rw [cauchyTransform_sub_of_memLp hq hf hs hfb hfbs, Pi.sub_apply, sub_sub_cancel]
  have hfbε : (eLpNorm fb p volume).toReal ≤ ε / 2 / (K + 1) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hM
  rw [dist_eq_norm, hdiff]
  calc ‖cauchyTransform fb y‖ ≤ K * (eLpNorm fb p volume).toReal :=
        norm_cauchyTransform_le hq hfb hfbs hyR
    _ ≤ K * (ε / 2 / (K + 1)) := by gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-! ### Exponents above two

The forms below take the exponent condition as `2 < p`, with the conjugate exponent
`ENNReal.conjExponent p`. -/

section TwoLt

/-- The Cauchy transform is subtractive on `Lᵖ` data supported in closed discs, for `p > 2`. -/
theorem cauchyTransform_sub_of_memLp_of_two_lt (hp : 2 < p) {g : ℂ → F} {c' : ℂ} {r' : ℝ}
    (hf : MemLp f p volume) (hfs : support f ⊆ closedBall c r) (hg : MemLp g p volume)
    (hgs : support g ⊆ closedBall c' r') :
    cauchyTransform (f - g) = cauchyTransform f - cauchyTransform g :=
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  cauchyTransform_sub_of_memLp (q := ENNReal.conjExponent p) (ENNReal.HolderConjugate.lt_two hp)
    hf hfs hg hgs

/-- The Cauchy transform of `Lᵖ` data supported in a closed disc, for `p > 2`, commutes with
continuous complex-linear maps between complete coefficient spaces, at every point. -/
theorem _root_.ContinuousLinearMap.cauchyTransform_comp_comm_of_memLp_of_two_lt (hp : 2 < p)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℂ] G) (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (w : ℂ) :
    cauchyTransform (fun z ↦ L (f z)) w = L (cauchyTransform f w) :=
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  L.cauchyTransform_comp_comm_of_memLp (q := ENNReal.conjExponent p)
    (ENNReal.HolderConjugate.lt_two hp) hf hs w

/-- If `Lᵖ` data supported in one closed disc, for `p > 2`, converge in `Lᵖ`, then their Cauchy
transforms converge at every point. -/
theorem tendsto_cauchyTransform_of_tendsto_eLpNorm_sub_of_two_lt (hp : 2 < p) {ι : Type*}
    {l : Filter ι} {g : ι → ℂ → F} (hg : ∀ i, MemLp (g i) p volume) (hf : MemLp f p volume)
    (hgs : ∀ i, support (g i) ⊆ closedBall c r) (hfs : support f ⊆ closedBall c r)
    (hlim : Tendsto (fun i ↦ eLpNorm (g i - f) p volume) l (𝓝 0)) (w : ℂ) :
    Tendsto (fun i ↦ cauchyTransform (g i) w) l (𝓝 (cauchyTransform f w)) :=
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  tendsto_cauchyTransform_of_tendsto_eLpNorm_sub (q := ENNReal.conjExponent p)
    (ENNReal.HolderConjugate.lt_two hp) hg hf hgs hfs hlim w

/-- The Cauchy transform of `Lᵖ` data supported in a closed disc, for `p > 2`, is continuous on
the whole plane. -/
theorem continuous_cauchyTransform_of_memLp_of_two_lt (hp : 2 < p) (hf : MemLp f p volume)
    (hs : support f ⊆ closedBall c r) : Continuous (cauchyTransform f) :=
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  continuous_cauchyTransform_of_memLp (q := ENNReal.conjExponent p)
    (ENNReal.HolderConjugate.lt_two hp) hf hs

end TwoLt

end TauCeti
