/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.ConjugateExponent
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv

/-!
# Pointwise bounds for the Cauchy transform of supercritical data

For compactly supported `Lᵖ` data with `p > 2`, the Cauchy integrand is integrable at every pole
by `HasCompactSupport.integrable_sub_inv_smul_of_memLp`. On an output disc its norm is bounded
by the input `Lᵖ` norm times the `L^q` norm of the reciprocal kernel truncated at the sum of
the input and output radii, where `q` is conjugate to `p`. This norm is finite because `q < 2`.
These bounds are useful for Cauchy integral equations with rough zeroth-order coefficients.
The bounds whose constant involves the kernel norm take a Hölder conjugate pair with `q < 2`,
allowing `p = ∞`, `q = 1`; the results which do not mention `q` assume `2 < p`.
On supercritical data supported in discs the transform is subtractive
(`TauCeti.cauchyTransform_sub_of_memLp`), commutes with continuous complex-linear maps between
complete coefficient spaces (`ContinuousLinearMap.cauchyTransform_comp_comm_of_memLp`), and is
continuous (`TauCeti.continuous_cauchyTransform_of_memLp`), as the convolution of compactly
supported `Lᵖ` data with the reciprocal kernel, which is locally `L^q`. The transform also depends
continuously on such data: if data supported in one disc converge in `Lᵖ`, then their transforms
converge at every point (`TauCeti.tendsto_cauchyTransform_of_tendsto_eLpNorm_sub`).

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

/-- The planar Cauchy integrand of compactly supported `Lᵖ` data is integrable at each pole
for every `p > 2`, including `p = ∞`. -/
theorem _root_.HasCompactSupport.integrable_sub_inv_smul_of_memLp
    (hc : HasCompactSupport f) {p : ℝ≥0∞} (hp : 2 < p)
    (hf : MemLp f p volume) (z : ℂ) :
    Integrable (fun x ↦ (z - x)⁻¹ • f x) volume := by
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hz : z ∈ closedBall 0 (dist z 0) := mem_closedBall.mpr le_rfl
  have hk := memLp_truncatedCauchyKernel
    (ENNReal.HolderConjugate.lt_two (q := ENNReal.conjExponent p) hp) (R + dist z 0)
  have hi : Integrable (fun x ↦ truncatedCauchyKernel (R + dist z 0) x • f (z - x)) := by
    simpa only [ContinuousLinearMap.lsmul_apply] using
      (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℂ) hk hf z).integrable
  have hi' := hi.congr
    (ae_of_all _ (truncatedCauchyKernel_smul_eq ((subset_tsupport f).trans hR) hz))
  simpa only [sub_sub_cancel] using hi'.comp_sub_left z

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

/-- The Cauchy transform is subtractive on `Lᵖ` data supported in closed discs, for `p > 2`. -/
theorem cauchyTransform_sub_of_memLp (hp : 2 < p) {g : ℂ → F} {c' : ℂ} {r' : ℝ}
    (hf : MemLp f p volume) (hfs : support f ⊆ closedBall c r) (hg : MemLp g p volume)
    (hgs : support g ⊆ closedBall c' r') :
    cauchyTransform (f - g) = cauchyTransform f - cauchyTransform g := by
  funext w
  simp only [cauchyTransform_apply, Pi.sub_apply, smul_sub]
  rw [integral_sub ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
      hfs).integrable_sub_inv_smul_of_memLp hp hf w)
    ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c' r')
      hgs).integrable_sub_inv_smul_of_memLp hp hg w), smul_sub]

/-- The Cauchy transform of `Lᵖ` data supported in a closed disc, for `p > 2`, commutes with
continuous complex-linear maps between complete coefficient spaces, at every point. -/
theorem _root_.ContinuousLinearMap.cauchyTransform_comp_comm_of_memLp (hp : 2 < p)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℂ] G) (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (w : ℂ) :
    cauchyTransform (fun z ↦ L (f z)) w = L (cauchyTransform f w) :=
  L.cauchyTransform_comp_comm ((HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall c r) hs).integrable_sub_inv_smul_of_memLp hp hf w)

/-- If `Lᵖ` data supported in one closed disc, for `p > 2`, converge in `Lᵖ`, then their Cauchy
transforms converge at every point. -/
theorem tendsto_cauchyTransform_of_tendsto_eLpNorm_sub (hp : 2 < p) {ι : Type*}
    {l : Filter ι} {g : ι → ℂ → F} (hg : ∀ i, MemLp (g i) p volume) (hf : MemLp f p volume)
    (hgs : ∀ i, support (g i) ⊆ closedBall c r) (hfs : support f ⊆ closedBall c r)
    (hlim : Tendsto (fun i ↦ eLpNorm (g i - f) p volume) l (𝓝 0)) (w : ℂ) :
    Tendsto (fun i ↦ cauchyTransform (g i) w) l (𝓝 (cauchyTransform f w)) := by
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul
    (Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (r + dist w c))
      (ENNReal.conjExponent p) volume).toReal)
  rw [ENNReal.toReal_zero, mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  rw [← Pi.sub_apply, ← cauchyTransform_sub_of_memLp hp (hg i) (hgs i) hf hfs]
  exact norm_cauchyTransform_le (ENNReal.HolderConjugate.lt_two hp) ((hg i).sub hf)
    ((support_sub _ _).trans (union_subset (hgs i) hfs)) (mem_closedBall.2 le_rfl)

/-- The difference of two values of the Cauchy transform of `Lᵖ` data supported in a closed disc,
for `p > 2`, is the integral over the disc of the difference of the two reciprocal kernels against
the data. -/
theorem cauchyTransform_sub_cauchyTransform_eq_setIntegral (hp : 2 < p)
    (hf : MemLp f p volume) (hs : support f ⊆ closedBall c r) (w w' : ℂ) :
    cauchyTransform f w' - cauchyTransform f w =
      (Real.pi : ℂ)⁻¹ • ∫ z in closedBall c r, ((w' - z)⁻¹ - (w - z)⁻¹) • f z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [notMem_support.1 fun h ↦ hz (hs h)],
    cauchyTransform_apply, cauchyTransform_apply, ← smul_sub]
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) hs
  simp only [sub_smul]
  rw [integral_sub (hc.integrable_sub_inv_smul_of_memLp hp hf w')
    (hc.integrable_sub_inv_smul_of_memLp hp hf w)]

/-- **Continuity of the Cauchy transform of supercritical data.** The Cauchy transform of `Lᵖ`
data supported in a closed disc, for `p > 2`, is continuous on the whole plane. It is the
convolution of the data with the reciprocal kernel, which is locally in the conjugate space `L^q`
because `q < 2`. -/
theorem continuous_cauchyTransform_of_memLp (hp : 2 < p) (hf : MemLp f p volume)
    (hs : support f ⊆ closedBall c r) : Continuous (cauchyTransform f) := by
  let : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  have hk : MemLpLoc (ENNReal.conjExponent p) univ (fun z : ℂ ↦ z⁻¹) volume :=
    ((memLpLoc_norm_inv_iff_lt_finrank univ_mem).2 (by
      simpa [Complex.finrank_real_complex] using
        ENNReal.HolderConjugate.lt_two (q := ENNReal.conjExponent p) hp)).of_le
      measurable_inv.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
  rw [cauchyTransform_eq_convolution, ← convolution_flip]
  exact ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
    hs).continuous_convolution_of_memLpLoc (ContinuousLinearMap.lsmul ℝ ℂ).flip hf hk).const_smul _

end TauCeti
