/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sampling and reconstruction of band-limited signals

A signal in `TauCeti.IsBandLimited B` is a pointwise inverse Fourier transform. Its spectrum
is square-integrable and vanishes outside `[-B, B]`. For `B > 0`, the critical grid consists
of the points `n / (2 * B)`. The cardinal sine is normalized as `Real.sinc (π * x)`.

## Main results

* `TauCeti.IsBandLimited.memLp_and_hasSum_norm_sq`: the sample energy is the sampling
  rate times the signal energy. The sample-to-coefficient identity holds for any frequency interval.
* `TauCeti.IsBandLimited.sampling_error_energy` and
  `TauCeti.IsBandLimited.norm_sub_samplingSum_sq_le`: the energy in the omitted samples
  gives the exact squared error in `L²` after scaling, and bounds the squared error
  pointwise. Apply the energy identity to the residual and to its translates.
* `TauCeti.IsBandLimited.tendstoUniformly_samplingSum` and
  `TauCeti.IsBandLimited.tendsto_eLpNorm_samplingSum`: convergence of the cardinal sine
  series over arbitrary finite sets of indices follows from these two estimates.
* `TauCeti.existsUnique_isBandLimited`: every square-summable sequence is the sequence
  of critical samples of a unique signal for each prescribed `B > 0`.
* `TauCeti.IsBandLimited.hasSum_oversampling`: faster sampling allows a Schwartz kernel.
  Poisson summation gives a reconstruction formula for each frequency separately;
  `TauCeti.hasSum_fourierInv_of_no_alias` integrates it against an integrable spectrum.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing* (2014),
  Theorems 5.11, 5.14 and 5.15.
* M. Unser, *Sampling—50 years after Shannon*, Proceedings of the IEEE 88 (2000), Theorem 1.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real SchwartzMap RealInnerProductSpace

namespace TauCeti

/-- Sampling an inverse Fourier transform on the reciprocal grid of a frequency interval
gives the Fourier coefficients on that interval, with reversed index. -/
theorem fourierInv_div_eq_smul_fourierCoeffOn {a b : ℝ} (hab : a < b) {G : ℝ → ℂ}
    (hs : ∀ x ∉ Icc a b, G x = 0) (n : ℤ) :
    𝓕⁻ G (n / (b - a)) = (b - a) • AddCircle.fourierCoeffOn hab G (-n) := by
  rw [Real.fourierInv_eq', AddCircle.fourierCoeffOn_eq_integral, neg_neg, one_div,
    smul_inv_smul₀ (sub_pos.mpr hab).ne', intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [AddCircle.fourier_coe_apply, Real.inner_apply]
    congr 2
    push_cast
    ring
  · intro x hx
    rw [hs x hx, smul_zero]

/-- The sample energy at the reciprocal spacing of a frequency interval equals its width
times the energy of the spectrum. -/
theorem hasSum_norm_sq_fourierInv_div {a b : ℝ} (hab : a < b) {G : ℝ → ℂ}
    (hG : MemLp G 2) (hs : ∀ x ∉ Icc a b, G x = 0) :
    HasSum (fun n : ℤ => ‖𝓕⁻ G (n / (b - a))‖ ^ 2) ((b - a) * ∫ x, ‖G x‖ ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn hab (hG.restrict (Ioc a b))
  have hz (x : ℝ) (hx : x ∉ Icc a b) : ‖G x‖ ^ 2 = 0 := by simp [hs x hx]
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz, smul_eq_mul] at h
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr h).mul_left ((b - a) ^ 2)
  have he : (b - a) ^ 2 * (b - a)⁻¹ = b - a := by
    rw [sq, mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hab).ne', mul_one]
  rw [← mul_assoc, he] at hh
  simpa only [fourierInv_div_eq_smul_fourierCoeffOn hab hs, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Function.comp_apply, Equiv.neg_apply] using hh

/-- A signal is band-limited to `[-B,B]` if it is the pointwise inverse Fourier transform
of a square-integrable spectrum vanishing outside this interval. -/
def IsBandLimited (B : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ G : ℝ → ℂ, MemLp G 2 ∧ (∀ ξ, B < |ξ| → G ξ = 0) ∧ f = 𝓕⁻ G

namespace IsBandLimited

variable {B : ℝ} {f g : ℝ → ℂ}

private theorem integrable_spectrum {G : ℝ → ℂ} (hG : MemLp G 2)
    (hs : ∀ x, B < |x| → G x = 0) : Integrable G := by
  have h : IntegrableOn G (Icc (-B) B) := (hG.restrict _).integrable (by norm_num)
  exact h.integrable_of_forall_notMem_eq_zero fun x hx =>
    hs x (lt_of_not_ge fun he => hx (abs_le.mp he))

/-- A band-limited signal is continuous at every point, not just almost everywhere. -/
theorem continuous (hf : IsBandLimited B f) : Continuous f := by
  obtain ⟨G, hG, hs, rfl⟩ := hf
  exact (integrable_spectrum hG hs).continuous_fourierInv

/-- A band of nonpositive width carries only the zero signal. -/
theorem eq_zero_of_nonpos (hf : IsBandLimited B f) (hB : B ≤ 0) : f = 0 := by
  obtain ⟨G, _, hs, rfl⟩ := hf
  have hz : G =ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    exact hs x (hB.trans_lt (abs_pos.mpr hx))
  funext t
  rw [Real.fourierInv_congr_ae hz, Real.fourierInv_eq]
  simp

/-- **Sampling energy identity.** At sampling rate `2 B`, the sum of the squared sample
norms is `2 B` times the squared `L²` norm of the signal. -/
theorem memLp_and_hasSum_norm_sq (hf : IsBandLimited B f) :
    MemLp f 2 ∧ HasSum (fun n : ℤ => ‖f (n / (2 * B))‖ ^ 2) (2 * B * ∫ t, ‖f t‖ ^ 2) := by
  by_cases hB : B ≤ 0
  · rw [hf.eq_zero_of_nonpos hB]
    exact ⟨MemLp.zero, by simp⟩
  obtain ⟨G, hG, hs, rfl⟩ := hf
  have he := (integrable_spectrum hG hs).coeFn_fourierInv_toLp hG
  have hnorm : (∫ t, ‖𝓕⁻ G t‖ ^ 2) = ∫ t, ‖G t‖ ^ 2 := by
    rw [← Lp.norm_sq_eq_integral_of_ae_eq he, ← hG.norm_toLp_sq]
    exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map (hG.toLp G))
  refine ⟨(memLp_congr_ae he).mp (Lp.memLp _), ?_⟩
  rw [hnorm]
  have hs' (x : ℝ) (hx : x ∉ Icc (-B) B) := hs x (lt_of_not_ge fun h => hx (abs_le.mp h))
  simpa only [show B - -B = 2 * B by ring] using
    hasSum_norm_sq_fourierInv_div (by linarith : -B < B) hG hs'

/-- The zero signal has every bandwidth. -/
theorem zero (B : ℝ) : IsBandLimited B 0 := by
  exact ⟨0, MemLp.zero, fun _ _ => rfl, by funext t; simp [Real.fourierInv_eq]⟩

/-- Adding two signals does not enlarge their common band. -/
theorem add (hf : IsBandLimited B f) (hg : IsBandLimited B g) : IsBandLimited B (f + g) := by
  obtain ⟨F, hF, hFs, rfl⟩ := hf
  obtain ⟨G, hG, hGs, rfl⟩ := hg
  exact ⟨F + G, hF.add hG, fun x hx => by simp [hFs x hx, hGs x hx],
    ((integrable_spectrum hF hFs).fourierInv_add (integrable_spectrum hG hGs)).symm⟩

/-- Scaling a signal does not enlarge its band. -/
theorem smul (hf : IsBandLimited B f) (c : ℂ) : IsBandLimited B (c • f) := by
  obtain ⟨F, hF, hs, rfl⟩ := hf
  exact ⟨c • F, hF.const_smul c, fun x hx => by simp [hs x hx],
    (Real.fourierInv_const_smul c F).symm⟩

/-- Taking a difference does not enlarge the common band. -/
theorem sub (hf : IsBandLimited B f) (hg : IsBandLimited B g) : IsBandLimited B (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add (hg.smul (-1))

/-- Translation multiplies the spectrum by a phase, preserving its band. -/
theorem translate (hf : IsBandLimited B f) (a : ℝ) :
    IsBandLimited B (fun t => f (t + a)) := by
  obtain ⟨G, hG, hs, rfl⟩ := hf
  let p (x : ℝ) := Complex.exp ((↑(2 * π * (a * x)) : ℂ) * Complex.I)
  have hp : Continuous p := by unfold p; fun_prop
  refine ⟨fun x => p x * G x, hG.of_le (hp.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_,
    fun x hx => by simp [hs x hx], ?_⟩
  · exact Eventually.of_forall fun x => by
      simp only [p, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  funext t
  simp only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, ← mul_assoc, p, ← Complex.exp_add]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  push_cast
  ring

/-- The sample at zero of a translate bounds point evaluation on the whole band. -/
theorem norm_sq_le (hf : IsBandLimited B f) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ 2 * B * ∫ x, ‖f x‖ ^ 2 := by
  have h := (hf.translate t).memLp_and_hasSum_norm_sq.2
  have h0 := h.summable.le_tsum (0 : ℤ) (fun i _ => sq_nonneg _)
  rw [h.tsum_eq, integral_add_right_eq_self (fun x => ‖f x‖ ^ 2) t] at h0
  simpa using h0

/-- The cardinal sine kernel at critical spacing has spectrum constant on the band. -/
theorem sinc (hB : 0 < B) :
    IsBandLimited B (fun t => (Real.sinc (π * (2 * B * t)) : ℂ)) := by
  let c : ℂ := (2 * (B : ℂ))⁻¹
  refine ⟨(Icc (-B) B).indicator (fun _ => c),
    memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet c
      (.inr measure_Icc_lt_top.ne), fun x hx => indicator_of_notMem
      (fun hm => hx.not_ge (abs_le.mpr hm)) _, ?_⟩
  funext t
  rw [Real.fourierInv_eq']
  have he (x : ℝ) : Complex.exp (↑(2 * π * inner ℝ x t) * Complex.I) •
      (Icc (-B) B).indicator (fun _ => c) x =
      (Icc (-B) B).indicator
        (fun x => Complex.exp (↑((2 * π * t) * x) * Complex.I) * c) x := by
    rw [Real.inner_apply, mul_comm x t, ← mul_assoc]
    by_cases hx : x ∈ Icc (-B) B <;> simp [hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -B ≤ B), intervalIntegral.integral_mul_const]
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  rcases eq_or_ne t 0 with rfl | ht
  · simp [intervalIntegral.integral_const, Complex.real_smul, c]
    field_simp
    ring
  have h : 2 * π * t ≠ 0 := mul_ne_zero (by positivity) ht
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (x * Complex.I)) h,
    mul_neg, integral_exp_mul_I_eq_sinc, Complex.real_smul, show π * (2 * B * t) =
      2 * π * t * B by ring]
  have hc : ((2 * π * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  unfold c
  rw [Complex.ofReal_inv, Complex.ofReal_mul (2 * π * t)]
  field_simp

end IsBandLimited

/-- Finite cardinal sine reconstruction from the samples indexed by `S`, at rate `2 B`. -/
def samplingSum (B : ℝ) (f : ℝ → ℂ) (S : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, f (n / (2 * B)) * (Real.sinc (π * (2 * B * t - n)) : ℂ)

variable {B : ℝ} {f : ℝ → ℂ}

/-- A partial reconstruction reproduces exactly the retained samples and is zero at the
other grid points, even when the input is not band-limited. -/
theorem samplingSum_div (hB : B ≠ 0) (f : ℝ → ℂ) (S : Finset ℤ) (m : ℤ) :
    samplingSum B f S (m / (2 * B)) = if m ∈ S then f (m / (2 * B)) else 0 := by
  have hs (n : ℤ) : Real.sinc (π * (m - (n : ℝ))) = if m = n then 1 else 0 := by
    split_ifs with he
    · simp [he]
    rw [mul_comm, ← Int.cast_sub, Real.sinc_of_ne_zero, Real.sin_int_mul_pi, zero_div]
    exact mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr he) Real.pi_ne_zero
  simp [samplingSum, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB), hs,
    apply_ite Complex.ofReal, mul_ite]

/-- Finite reconstructions at positive rate are band-limited for arbitrary data. -/
theorem isBandLimited_samplingSum (hB : 0 < B) (f : ℝ → ℂ) (S : Finset ℤ) :
    IsBandLimited B (samplingSum B f S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show samplingSum B f ∅ = 0 by funext _; simp [samplingSum]]
    exact IsBandLimited.zero B
  | @insert n S hn ih =>
    have h := ((IsBandLimited.sinc hB).translate (-(n / (2 * B)))).smul (f (n / (2 * B)))
    have he (t : ℝ) : 2 * B * (t + -(n / (2 * B))) = 2 * B * t - n := by
      rw [mul_add, mul_neg, mul_div_cancel₀ _ (by positivity), sub_eq_add_neg]
    convert h.add ih using 1
    funext t
    simp only [samplingSum, Finset.sum_insert hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]

namespace IsBandLimited

/-- The sampling rate times the squared error in `L²` equals the energy in the omitted
samples. This holds for every finite set of indices, not just intervals. -/
theorem sampling_error_energy (hf : IsBandLimited B f) (S : Finset ℤ) :
    2 * B * (∫ t, ‖(f - samplingSum B f S) t‖ ^ 2) =
      2 * B * (∫ t, ‖f t‖ ^ 2) - ∑ n ∈ S, ‖f (n / (2 * B))‖ ^ 2 := by
  rcases le_or_gt B 0 with hB | hB
  · rw [hf.eq_zero_of_nonpos hB]
    simp [samplingSum]
  let E (n : ℤ) := ‖f (n / (2 * B))‖ ^ 2
  have hS : HasSum (fun n => if n ∈ S then E n else 0) (∑ n ∈ S, E n) := by
    have he : (∑ n ∈ S, E n) = ∑ n ∈ S, if n ∈ S then E n else 0 :=
      Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
  apply (hf.sub (isBandLimited_samplingSum hB f S)).memLp_and_hasSum_norm_sq.2.unique
  convert hf.memLp_and_hasSum_norm_sq.2.sub hS using 1
  funext n
  by_cases hn : n ∈ S <;> simp [samplingSum_div hB.ne', hn, E]

/-- The energy in the omitted samples also bounds the squared error at every point. -/
theorem norm_sub_samplingSum_sq_le (hf : IsBandLimited B f) (S : Finset ℤ) (t : ℝ) :
    ‖f t - samplingSum B f S t‖ ^ 2 ≤
      2 * B * (∫ x, ‖f x‖ ^ 2) - ∑ n ∈ S, ‖f (n / (2 * B))‖ ^ 2 := by
  rcases le_or_gt B 0 with hB | hB
  · rw [hf.eq_zero_of_nonpos hB]
    simp [samplingSum]
  rw [← hf.sampling_error_energy]
  exact (hf.sub (isBandLimited_samplingSum hB f S)).norm_sq_le t

private theorem tendsto_sampling_error_energy (hf : IsBandLimited B f) :
    Tendsto (fun S => 2 * B * ∫ t, ‖(f - samplingSum B f S) t‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [hf.sampling_error_energy]
  have h := hf.memLp_and_hasSum_norm_sq.2
  rw [← sub_self (2 * B * ∫ t, ‖f t‖ ^ 2)]
  exact tendsto_const_nhds.sub h

/-- **Whittaker–Shannon sampling theorem**, unconditional uniform convergence on `ℝ`. -/
theorem tendstoUniformly_samplingSum (hf : IsBandLimited B f) :
    TendstoUniformly (samplingSum B f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hf.tendsto_sampling_error_energy.eventually (gt_mem_nhds
    (show 0 < ε ^ 2 by positivity))] with S hS t
  rw [dist_eq_norm]
  change 2 * B * (∫ x, ‖(f - samplingSum B f S) x‖ ^ 2) < ε ^ 2 at hS
  rw [hf.sampling_error_energy] at hS
  have h := (hf.norm_sub_samplingSum_sq_le S t).trans_lt hS
  nlinarith

/-- **Whittaker–Shannon sampling theorem**, unconditional convergence in `L²(ℝ)`. -/
theorem tendsto_eLpNorm_samplingSum (hf : IsBandLimited B f) :
    Tendsto (fun S => eLpNorm (f - samplingSum B f S) 2) atTop (𝓝 0) := by
  rcases le_or_gt B 0 with hB | hB
  · rw [hf.eq_zero_of_nonpos hB]
    simp [show ∀ S, samplingSum B 0 S = 0 by intro S; funext t; simp [samplingSum]]
  have h := hf.tendsto_sampling_error_energy.div_const (2 * B)
  simp only [mul_div_cancel_left₀ _ (show 2 * B ≠ 0 by positivity), zero_div] at h
  have he (S : Finset ℤ) : eLpNorm (f - samplingSum B f S) 2 =
      ENNReal.ofReal (Real.sqrt (∫ t, ‖(f - samplingSum B f S) t‖ ^ 2)) := by
    have hS := (hf.sub (isBandLimited_samplingSum hB f S)).memLp_and_hasSum_norm_sq.1
    rw [← hS.norm_toLp_sq, Real.sqrt_sq (norm_nonneg _), ofReal_norm,
      Lp.eNorm_def, eLpNorm_congr_ae hS.coeFn_toLp]
  simp_rw [he]
  simpa using ENNReal.tendsto_ofReal h.sqrt

end IsBandLimited

/-- Riesz–Fischer on a bounded interval, with a representative defined by zero off the
interval. The requested sequence uses the `fourierCoeffOn` normalization. -/
theorem exists_memLp_fourierCoeffOn {a b : ℝ} (hab : a < b) {d : ℤ → ℂ} (hd : Memℓp d 2) :
    ∃ G : ℝ → ℂ, MemLp G 2 ∧ (∀ x ∉ Icc a b, G x = 0) ∧
      AddCircle.fourierCoeffOn hab G = d := by
  let : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := b - a)) :=
    AddCircle.fourierBasis.repr.symm ⟨d, hd⟩
  have hF (n : ℤ) : AddCircle.fourierCoeff F n = d n := by
    dsimp only [F]
    rw [← AddCircle.fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  let g : ℝ → ℂ := fun x => F (x : AddCircle (b - a))
  have hg : MemLp g 2 (volume.restrict (Ioc a b)) := by
    have h := (Lp.memLp F).of_haarAddCircle.comp_measurePreserving
      (AddCircle.measurePreserving_mk (b - a) a)
    rw [add_sub_cancel] at h
    exact h
  refine ⟨(Ioc a b).indicator g,
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 hg,
    fun x hx => indicator_of_notMem (fun h => hx (Ioc_subset_Icc_self h)) _, ?_⟩
  have hae : (Ioc a b).indicator g =ᵐ[volume.restrict (Ioc a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact indicator_of_mem hx _
  rw [AddCircle.fourierCoeffOn_congr_ae hab hae]
  funext n
  rw [← hF n, AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ a, add_sub_cancel]

/-- The critical samples determine the entire signal. -/
theorem IsBandLimited.eq_of_samples {g : ℝ → ℂ} (hf : IsBandLimited B f)
    (hg : IsBandLimited B g) (h : ∀ n : ℤ, f (n / (2 * B)) = g (n / (2 * B))) :
    f = g := by
  have he : samplingSum B f = samplingSum B g := by
    funext S t
    simp only [samplingSum, h]
  have ht := hf.tendstoUniformly_samplingSum
  rw [he] at ht
  funext t
  exact tendsto_nhds_unique (ht.tendsto_at t) (hg.tendstoUniformly_samplingSum.tendsto_at t)

/-- Every square-summable sequence occurs exactly once as the critical samples of a
band-limited signal of prescribed positive bandwidth. -/
theorem existsUnique_isBandLimited (hB : 0 < B) (c : ℤ → ℂ)
    (hc : Summable fun n => ‖c n‖ ^ 2) :
    ∃! f : ℝ → ℂ, IsBandLimited B f ∧ ∀ n : ℤ, f (n / (2 * B)) = c n := by
  have hneg : Memℓp (fun n : ℤ => c (-n)) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def,
      Equiv.neg_apply] using (Equiv.neg ℤ).summable_iff.mpr hc
  have h : -B < B := by linarith
  obtain ⟨G, hG, hs, hcoeff⟩ :=
    exists_memLp_fourierCoeffOn h (hneg.const_smul ((2 * B)⁻¹ : ℝ))
  have hf : IsBandLimited B (𝓕⁻ G) :=
    ⟨G, hG, fun x hx => hs x fun hm => hx.not_ge (abs_le.mpr hm), rfl⟩
  have he (n : ℤ) : 𝓕⁻ G (n / (2 * B)) = c n := by
    have hn := fourierInv_div_eq_smul_fourierCoeffOn h hs n
    rwa [hcoeff, Pi.smul_apply, neg_neg, show B - -B = 2 * B by ring,
      smul_inv_smul₀ (by positivity : 2 * B ≠ 0)] at hn
  exact ⟨_, ⟨hf, he⟩, fun g hg => hg.1.eq_of_samples hf fun n => (hg.2 n).trans (he n).symm⟩

/-! ### Oversampling with a Schwartz kernel -/

variable {T : ℝ}

private theorem schwartz_affine (hT : 0 < T) (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, ψ x = φ (t - x * T) := by
  let a : ℝˣ := Units.mk0 (-T) (neg_ne_zero.mpr hT.ne')
  refine ⟨SchwartzMap.compSMulCLM ℂ a (SchwartzMap.compSubConstCLM ℂ (-t) φ), fun x => ?_⟩
  rw [SchwartzMap.compSMulCLM_apply, SchwartzMap.compSubConstCLM_apply]
  change φ (-T * x - -t) = _
  congr 1
  ring

private theorem fourier_modulated_kernel (hT : 0 < T) (φ : 𝓢(ℝ, ℂ)) (t ξ y : ℝ) :
    𝓕 (fun x : ℝ => 𝐞 ⟪x, T * ξ⟫ • φ (t - x * T)) y =
      T⁻¹ • 𝐞 ⟪t, ξ - y / T⟫ • 𝓕 (φ : ℝ → ℂ) (ξ - y / T) := by
  have he (x : ℝ) : t - x * T = (-T) • x - -t := by rw [smul_eq_mul]; ring
  simp_rw [he]
  rw [fourier_fourierChar_smul (fun x : ℝ => φ ((-T) • x - -t)),
    fourier_comp_smul (fun x : ℝ => φ (x - -t)),
    fourier_comp_sub_const (φ : ℝ → ℂ)]
  rw [Module.finrank_self, pow_one, abs_neg, abs_of_pos hT, smul_eq_mul (-T)⁻¹,
    show (-T)⁻¹ * (y - T * ξ) = ξ - y / T by field_simp; ring, inner_neg_left, neg_neg]

/-- Poisson summation for a single frequency: if the kernel passes `ξ` and rejects its
nonzero aliases, its weighted translates reproduce the character of frequency `ξ`. -/
theorem tsum_fourierChar_smul_of_no_alias (hT : 0 < T) (φ : 𝓢(ℝ, ℂ)) (t ξ : ℝ)
    (h1 : 𝓕 (φ : ℝ → ℂ) ξ = 1)
    (h0 : ∀ n : ℤ, n ≠ 0 → 𝓕 (φ : ℝ → ℂ) (ξ - n / T) = 0) :
    ∑' n : ℤ, 𝐞 ⟪ξ, (n : ℝ) * T⟫ • φ (t - n * T) = T⁻¹ • (𝐞 ⟪ξ, t⟫ : ℂ) := by
  let g (x : ℝ) := 𝐞 ⟪x, T * ξ⟫ • φ (t - x * T)
  have hg : Continuous g := by
    unfold g
    exact (Real.continuous_fourierChar.comp (by fun_prop :
      Continuous fun x : ℝ => ⟪x, T * ξ⟫)).smul (φ.continuous.comp (by fun_prop))
  obtain ⟨ψ, hψ⟩ := schwartz_affine hT φ t
  have hdec : Asymptotics.IsBigO (cocompact ℝ) g ψ :=
    Asymptotics.isBigO_of_le _ fun x => by simp only [g, hψ, Circle.norm_smul, le_refl]
  have hz (n : ℤ) (hn : n ≠ 0) : 𝓕 g n = 0 := by
    unfold g
    rw [fourier_modulated_kernel hT, h0 n hn, smul_zero, smul_zero]
  have hsum : Summable fun n : ℤ => 𝓕 g n :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => hz n (by simpa using hn)
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg one_lt_two
    (hdec.trans (ψ.isBigO_cocompact_rpow (-2))) hsum 0
  conv_rhs at h => rw [tsum_eq_single (0 : ℤ) (fun n hn => by rw [hz n hn, zero_mul])]
  unfold g at h
  rw [fourier_modulated_kernel hT] at h
  have hh (n : ℤ) : ⟪ξ, (n : ℝ) * T⟫ = ⟪(n : ℝ), T * ξ⟫ := by
    rw [Real.inner_apply, Real.inner_apply]
    ring
  simp_rw [hh]
  simpa only [zero_add, Int.cast_zero, zero_div,
    sub_zero, h1, Circle.smul_def, smul_eq_mul, mul_one, AddCircle.fourier_zero,
    one_apply, real_inner_comm t ξ] using h

/-- A Schwartz kernel reconstructs any inverse transform of an integrable spectrum if
it passes every active frequency and rejects all its nonzero aliases. The support need
not be an interval. -/
theorem hasSum_fourierInv_of_no_alias (hT : 0 < T) (φ : 𝓢(ℝ, ℂ)) {G : ℝ → ℂ}
    (hG : Integrable G) (h1 : ∀ ξ, G ξ ≠ 0 → 𝓕 (φ : ℝ → ℂ) ξ = 1)
    (h0 : ∀ ξ, G ξ ≠ 0 → ∀ n : ℤ, n ≠ 0 → 𝓕 (φ : ℝ → ℂ) (ξ - n / T) = 0) (t : ℝ) :
    HasSum (fun n : ℤ => (T : ℂ) * 𝓕⁻ G (n * T) * φ (t - n * T)) (𝓕⁻ G t) := by
  let F (n : ℤ) (ξ : ℝ) := (T : ℂ) * (𝐞 ⟪ξ, (n : ℝ) * T⟫ • G ξ) * φ (t - n * T)
  have hi (n : ℤ) : Integrable (F n) := by
    have h := (Real.fourierIntegral_convergent_iff (-(n * T))).mpr hG
    simp only [inner_neg_right, neg_neg] at h
    exact (h.const_mul _).mul_const _
  obtain ⟨ψ, hψ⟩ := schwartz_affine hT φ t
  have hs : Summable fun n => ∫ ξ, ‖F n ξ‖ := by
    simp only [F, norm_mul, Circle.norm_smul, integral_mul_const, integral_const_mul]
    simpa only [hψ] using ψ.summable_norm_apply_intCast.mul_left
      (‖(T : ℂ)‖ * ∫ ξ, ‖G ξ‖)
  have he (ξ : ℝ) : ∑' n : ℤ, F n ξ = 𝐞 ⟪ξ, t⟫ • G ξ := by
    by_cases hx : G ξ = 0
    · simp [F, hx]
    have hF (n : ℤ) : F n ξ =
        (T : ℂ) * G ξ * (𝐞 ⟪ξ, (n : ℝ) * T⟫ • φ (t - n * T)) := by
      simp only [F, Circle.smul_def, smul_eq_mul]
      ring
    simp_rw [hF]
    rw [tsum_mul_left, tsum_fourierChar_smul_of_no_alias hT φ t ξ (h1 ξ hx) (h0 ξ hx),
      Complex.real_smul, Complex.ofReal_inv, Circle.smul_def, smul_eq_mul]
    have hne : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [he] at h
  simpa only [F, integral_mul_const, integral_const_mul, Real.fourierInv_eq] using h

/-- **Oversampling.** A kernel with a flat pass band and a stop band starting at
`1 / T - B` reconstructs the signal unconditionally from its samples at spacing `T`. -/
theorem IsBandLimited.hasSum_oversampling (hf : IsBandLimited B f) (hT : 0 < T)
    (φ : 𝓢(ℝ, ℂ)) (h1 : ∀ ξ, |ξ| ≤ B → 𝓕 (φ : ℝ → ℂ) ξ = 1)
    (h0 : ∀ ξ, 1 / T - B ≤ |ξ| → 𝓕 (φ : ℝ → ℂ) ξ = 0) (t : ℝ) :
    HasSum (fun n : ℤ => (T : ℂ) * f (n * T) * φ (t - n * T)) (f t) := by
  obtain ⟨G, hG, hs, rfl⟩ := hf
  have hB (ξ : ℝ) (hξ : G ξ ≠ 0) : |ξ| ≤ B := le_of_not_gt fun h => hξ (hs ξ h)
  refine hasSum_fourierInv_of_no_alias hT φ (IsBandLimited.integrable_spectrum hG hs)
    (fun ξ hξ => h1 ξ (hB ξ hξ)) (fun ξ hξ n hn => h0 _ ?_) t
  rw [abs_sub_comm]
  apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
  rw [abs_div, abs_of_pos hT]
  exact sub_le_sub (div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn) hT.le)
    (hB ξ hξ)

end TauCeti
