/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.VonMisesFisher.MaximumLikelihood
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.Distributions.VonMisesFisher.MeanResultantLength
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Tilted

/-!
# Existence and uniqueness of the von Mises–Fisher maximum likelihood estimate

For a finite sample `x : ι → sphere (0 : E) 1` on the unit sphere of a finite-dimensional real
inner product space `E`, `TauCeti.Probability.vmfLogLikelihood` is maximized over unit directions
`m` and concentrations `κ ≥ 0`. Writing `S = ∑ i, (x i : E)` for the resultant and
`n = Fintype.card ι` for the sample size, the triangle inequality gives `0 ≤ ‖S‖ ≤ n`.

This file completes the maximum-likelihood theory in every dimension (including dimension one,
where the mean resultant length is `Real.tanh`, and dimension zero, where the sphere is empty):

* `TauCeti.Probability.vmfMeanResultantLength_one`: in dimension one, `A_1(κ) = Real.tanh κ` for
  `κ ≥ 0`.
* `TauCeti.Probability.bijOn_vmfMeanResultantLength_Ici` and
  `TauCeti.Probability.existsUnique_vmfMeanResultantLength_eq_iff`: for every `d > 0`, `A_d` maps
  `[0, ∞)` bijectively onto `[0, 1)`.
* `TauCeti.Probability.vmfMeanResultantLengthInv`: the inverse `A_d⁻¹ : [0, 1) → [0, ∞)` (totalized
  to `0` outside the range), proved strictly increasing, continuous on `[0, 1)`, diverging to `+∞`
  as `r → 1⁻`, and equal to `log ((1 + r) / (1 - r)) / 2` in dimension one.
* `TauCeti.Probability.integral_coe_vonMisesFisherMeasure_of_nonneg`: the mean formula
  `∫ x, (x : E) ∂vonMisesFisherMeasure m κ = A_d(κ) • m` holds for `κ ≥ 0` in every positive
  dimension, extending `integral_coe_vonMisesFisherMeasure` to dimension one.
* `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_snd_eq_zero`,
  `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_of_pos_norm`, and
  `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv`: complete
  characterizations of maximizers in the balanced (`S = 0`), nonzero-resultant (`0 < ‖S‖`), and
  interior (`0 < ‖S‖ < n`) regimes.
* `TauCeti.Probability.exists_isMaxOn_vmfLogLikelihood_iff`: for a nonempty sample, a maximizer
  exists if and only if `‖S‖ < n`.
* `TauCeti.Probability.existsUnique_isMaxOn_vmfLogLikelihood_iff` and
  `TauCeti.Probability.existsUnique_isMax_vmfLogLikelihood_iff`: a unique maximizer over `κ ≥ 0`
  exists if and only if `0 < ‖S‖ < n`.

## References

* A. Banerjee, I. S. Dhillon, J. Ghosh and S. Sra, *Clustering on the unit hypersphere
  using von Mises–Fisher distributions*, J. Mach. Learn. Res. 6 (2005), 1345–1382,
  Section 2.2 and Appendix A.1.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley (2000), Section 10.3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.Probability

section MeanResultantLengthInversion

/-- In dimension one, the normalized Bessel function of order `-1/2` reproduces `cosh` on
`(0, ∞)`. -/
private theorem gamma_half_mul_rpow_mul_besselI_neg_half {t : ℝ} (ht : 0 < t) :
    Gamma (1 / 2) * ((t / 2) ^ (1 / 2 : ℝ) * besselI (-(1 / 2)) t) = cosh t := by
  have h1 := integral_exp_inner_uniformSphereMeasure_eq_regularizedHGFun (E := ℝ) t
  have h2 := integral_exp_inner_uniformSphereMeasure_eq_cosh_norm (E := ℝ)
    (Module.finrank_self ℝ) t
  rw [h2, Module.finrank_self, Nat.cast_one, Real.norm_of_nonneg ht.le,
    regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI _ ht] at h1
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hneg : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  rw [hsub, hneg] at h1
  exact h1.symm

/-- In dimension one, the mean resultant length at nonnegative concentration is the hyperbolic
tangent. -/
theorem vmfMeanResultantLength_one {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLength 1 κ = tanh κ := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp
  have hderiv1 : HasDerivAt
      (fun t : ℝ ↦ Gamma (1 / 2) * ((t / 2) ^ (-(-(1 / 2 : ℝ))) * besselI (-(1 / 2)) t))
      (Gamma (1 / 2) * ((κ / 2) ^ (-(-(1 / 2 : ℝ))) * besselI (-(1 / 2) + 1) κ)) κ :=
    (hasDerivAt_rpow_neg_mul_besselI (-(1 / 2)) hκ.ne').const_mul _
  have hderiv2 : HasDerivAt
      (fun t : ℝ ↦ Gamma (1 / 2) * ((t / 2) ^ (-(-(1 / 2 : ℝ))) * besselI (-(1 / 2)) t))
      (sinh κ) κ :=
    (hasDerivAt_cosh κ).congr_of_eventuallyEq <|
      (eventually_gt_nhds hκ).mono fun t ht ↦ by
        simpa only [neg_neg] using gamma_half_mul_rpow_mul_besselI_neg_half ht
  have hsinh := hderiv1.unique hderiv2
  have hcosh := gamma_half_mul_rpow_mul_besselI_neg_half hκ
  have hadd : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  have hsub : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  rw [neg_neg, hadd] at hsinh
  have hG : Gamma (1 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hp : (κ / 2) ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  rw [vmfMeanResultantLength_def, Nat.cast_one, hsub, tanh_eq_sinh_div_cosh, ← hsinh, ← hcosh]
  field_simp [hG, hp]

/-- In dimension zero, for positive concentration `κ`, the formal ratio `A_0(κ)` is the
reciprocal of `A_2(κ)`. -/
private theorem vmfMeanResultantLength_zero_dim_eq_inv_two {κ : ℝ} (hκ : 0 < κ) :
    vmfMeanResultantLength 0 κ = (vmfMeanResultantLength 2 κ)⁻¹ := by
  have hrec := besselI_sub_besselI 0 hκ.ne'
  have hneg : besselI (-1) κ = besselI 1 κ := by
    simp only [zero_sub, zero_add, mul_zero, zero_div, zero_mul, sub_eq_zero] at hrec
    exact hrec
  rw [vmfMeanResultantLength_def, vmfMeanResultantLength_def]
  norm_num [hneg, inv_div]

/-- At nonnegative concentration, the mean resultant length vanishes if and only if the
concentration is zero, in every dimension. -/
theorem vmfMeanResultantLength_eq_zero_iff (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLength d κ = 0 ↔ κ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases hκ.eq_or_lt with rfl | hpos
  · rfl
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [vmfMeanResultantLength_zero_dim_eq_inv_two hpos] at h
    exact absurd h (inv_pos.mpr (vmfMeanResultantLength_pos two_pos hpos)).ne'
  · exact absurd h (vmfMeanResultantLength_pos hd hpos).ne'

/-- In a one-dimensional space, the cumulant generating function of `⟪m, ·⟫` under the uniform
sphere law is `t ↦ log (cosh t)`. -/
private theorem cgf_inner_uniformSphereMeasure_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : Module.finrank ℝ E = 1) (m : sphere (0 : E) 1) :
    cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E) =
      fun t ↦ log (cosh t) := by
  funext t
  rw [cgf, mgf]
  have hfun : (fun x : sphere (0 : E) 1 ↦ exp (t * ⟪(m : E), (x : E)⟫)) =
      fun x : sphere (0 : E) 1 ↦ exp ⟪t • (m : E), (x : E)⟫ := by
    funext x
    rw [real_inner_smul_left]
  rw [hfun, integral_exp_inner_uniformSphereMeasure_eq_cosh_norm h1, norm_smul,
    norm_eq_of_mem_sphere m, mul_one, Real.norm_eq_abs, cosh_abs]

/-- In a one-dimensional space, the derivative of the cumulant generating function of `⟪m, ·⟫`
under the uniform sphere law is `Real.tanh`. -/
private theorem deriv_cgf_inner_uniformSphereMeasure_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : Module.finrank ℝ E = 1) (m : sphere (0 : E) 1) :
    deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E)) =
      tanh := by
  rw [cgf_inner_uniformSphereMeasure_of_finrank_eq_one h1 m]
  funext t
  rw [((hasDerivAt_cosh t).log (cosh_pos t).ne').deriv, tanh_eq_sinh_div_cosh]

/-- `Real.tanh` is strictly increasing on `ℝ`. -/
private theorem strictMono_tanh : StrictMono tanh := by
  let m : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  rw [← deriv_cgf_inner_uniformSphereMeasure_of_finrank_eq_one (Module.finrank_self ℝ) m]
  exact strictMono_deriv_cgf_inner_uniformSphereMeasure m

/-- `Real.tanh` tends to `1` at infinity. -/
private theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  let m : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  rw [← deriv_cgf_inner_uniformSphereMeasure_of_finrank_eq_one (Module.finrank_self ℝ) m]
  exact tendsto_deriv_cgf_inner_uniformSphereMeasure_atTop m

/-- In every positive dimension `d > 0`, the mean resultant length is strictly increasing on
`[0, ∞)`. -/
private theorem strictMonoOn_vmfMeanResultantLength_of_pos {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (vmfMeanResultantLength d) (Ici 0) := by
  rcases lt_or_ge d 2 with hd2 | hd2
  · have h1 : d = 1 := by omega
    subst h1
    exact (strictMono_tanh.strictMonoOn (Ici 0)).congr fun _ hκ ↦
      (vmfMeanResultantLength_one hκ).symm
  · exact strictMonoOn_vmfMeanResultantLength hd2

/-- In every positive dimension `d > 0`, the mean resultant length is strictly less than `1` at
every nonnegative concentration. -/
private theorem vmfMeanResultantLength_lt_one_of_pos {d : ℕ} (hd : 0 < d) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLength d κ < 1 := by
  rcases lt_or_ge d 2 with hd2 | hd2
  · have h1 : d = 1 := by omega
    subst h1
    rw [vmfMeanResultantLength_one hκ]
    exact (strictMono_tanh (lt_add_one κ)).trans_le
      (strictMono_tanh.monotone.ge_of_tendsto tendsto_tanh_atTop _)
  · exact vmfMeanResultantLength_lt_one hd2 hκ

/-- In dimension one, `Real.tanh (log ((1 + r) / (1 - r)) / 2) = r` for `0 ≤ r < 1`. -/
private theorem tanh_half_log_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    tanh (log ((1 + r) / (1 - r)) / 2) = r := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < 1 + r := by linarith
  have hpos : 0 < (1 + r) / (1 - r) := div_pos h2 h1
  set t := log ((1 + r) / (1 - r)) / 2
  have hexp : exp t * exp t = (1 + r) / (1 - r) := by
    rw [← exp_add, show t + t = log ((1 + r) / (1 - r)) by dsimp [t]; ring, exp_log hpos]
  have hneg : exp (-t) = (exp t)⁻¹ := exp_neg t
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, hneg]
  have het : exp t ≠ 0 := (exp_pos t).ne'
  have hden : exp t * exp t + 1 ≠ 0 := by positivity
  calc (exp t - (exp t)⁻¹) / 2 / ((exp t + (exp t)⁻¹) / 2)
      = (exp t * exp t - 1) / (exp t * exp t + 1) := by field_simp [het, hden]
    _ = ((1 + r) / (1 - r) - 1) / ((1 + r) / (1 - r) + 1) := by rw [hexp]
    _ = r := by field_simp [h1.ne']; ring

/-- In every positive dimension `d > 0`, the mean resultant length maps `[0, ∞)` bijectively onto
`[0, 1)`. -/
theorem bijOn_vmfMeanResultantLength_Ici {d : ℕ} (hd : 0 < d) :
    BijOn (vmfMeanResultantLength d) (Ici 0) (Ico 0 1) := by
  refine ⟨fun κ hκ ↦ ⟨vmfMeanResultantLength_nonneg hd hκ,
      vmfMeanResultantLength_lt_one_of_pos hd hκ⟩,
    (strictMonoOn_vmfMeanResultantLength_of_pos hd).injOn, ?_⟩
  rcases lt_or_ge d 2 with hd2 | hd2
  · have h1 : d = 1 := by omega
    subst h1
    intro r ⟨hr0, hr1⟩
    have hlog : 0 ≤ log ((1 + r) / (1 - r)) / 2 :=
      div_nonneg (log_nonneg ((one_le_div (sub_pos.mpr hr1)).mpr (by linarith))) zero_le_two
    exact ⟨log ((1 + r) / (1 - r)) / 2, hlog,
      (vmfMeanResultantLength_one hlog).trans (tanh_half_log_div hr0 hr1)⟩
  · exact (image_vmfMeanResultantLength_Ici hd2).symm.subset

/-- In every positive dimension `d > 0`, the equation `A_d(κ) = r` has a unique nonnegative
solution `κ` if and only if `0 ≤ r < 1`. -/
theorem existsUnique_vmfMeanResultantLength_eq_iff {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (∃! κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength d κ = r) ↔ 0 ≤ r ∧ r < 1 := by
  have hbij := bijOn_vmfMeanResultantLength_Ici hd
  constructor
  · rintro ⟨κ, ⟨hκ, rfl⟩, -⟩
    exact hbij.mapsTo hκ
  · intro hr
    obtain ⟨κ, hκ, hκr⟩ := hbij.surjOn hr
    exact ⟨κ, ⟨hκ, hκr⟩, fun κ' ⟨hκ', hκ'r⟩ ↦ hbij.injOn hκ' hκ (hκ'r.trans hκr.symm)⟩

/-- In every positive dimension `d > 0`, the equation `A_d(κ) = r` has a unique positive solution
`κ` if and only if `0 < r < 1`. -/
theorem existsUnique_pos_vmfMeanResultantLength_eq_iff {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (∃! κ : ℝ, 0 < κ ∧ vmfMeanResultantLength d κ = r) ↔ 0 < r ∧ r < 1 := by
  constructor
  · rintro ⟨κ, ⟨hκ, rfl⟩, -⟩
    exact ⟨vmfMeanResultantLength_pos hd hκ, vmfMeanResultantLength_lt_one_of_pos hd hκ.le⟩
  · rintro ⟨hr0, hr1⟩
    obtain ⟨κ, ⟨hκ, hκr⟩, huniq⟩ :=
      (existsUnique_vmfMeanResultantLength_eq_iff hd r).mpr ⟨hr0.le, hr1⟩
    have hκpos : 0 < κ := hκ.lt_of_ne' fun h0 ↦ by
      rw [h0, vmfMeanResultantLength_zero] at hκr
      exact hr0.ne hκr
    exact ⟨κ, ⟨hκpos, hκr⟩, fun κ' ⟨hκ', hκ'r⟩ ↦ huniq κ' ⟨hκ'.le, hκ'r⟩⟩

open Classical in
/-- The inverse of the mean resultant length `A_d` on `[0, 1)`: returns the unique nonnegative
concentration `κ` with `vmfMeanResultantLength d κ = r` whenever a nonnegative preimage exists,
and `0` otherwise. -/
def vmfMeanResultantLengthInv (d : ℕ) (r : ℝ) : ℝ :=
  if h : ∃ κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength d κ = r then h.choose else 0

/-- The inverse mean resultant length is always nonnegative. -/
theorem vmfMeanResultantLengthInv_nonneg (d : ℕ) (r : ℝ) :
    0 ≤ vmfMeanResultantLengthInv d r := by
  unfold vmfMeanResultantLengthInv
  split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

/-- At `r = 0`, the inverse mean resultant length is `0` in every dimension. -/
@[simp]
theorem vmfMeanResultantLengthInv_zero (d : ℕ) : vmfMeanResultantLengthInv d 0 = 0 := by
  unfold vmfMeanResultantLengthInv
  have h : ∃ κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength d κ = 0 := ⟨0, le_rfl, by simp⟩
  rw [dite_eq_left h]
  exact (vmfMeanResultantLength_eq_zero_iff d h.choose_spec.1).mp h.choose_spec.2

/-- In positive dimension, `A_d (A_d⁻¹ r) = r` for `0 ≤ r < 1`. -/
theorem vmfMeanResultantLength_vmfMeanResultantLengthInv {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    vmfMeanResultantLength d (vmfMeanResultantLengthInv d r) = r := by
  have h : ∃ κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength d κ = r :=
    ((existsUnique_vmfMeanResultantLength_eq_iff hd r).mpr ⟨hr0, hr1⟩).exists
  unfold vmfMeanResultantLengthInv
  rw [dite_eq_left h]
  exact h.choose_spec.2

/-- In every dimension, `A_d⁻¹ (A_d κ) = κ` for `κ ≥ 0`. -/
theorem vmfMeanResultantLengthInv_vmfMeanResultantLength (d : ℕ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    vmfMeanResultantLengthInv d (vmfMeanResultantLength d κ) = κ := by
  have h : ∃ κ' : ℝ, 0 ≤ κ' ∧ vmfMeanResultantLength d κ' = vmfMeanResultantLength d κ :=
    ⟨κ, hκ, rfl⟩
  unfold vmfMeanResultantLengthInv
  rw [dite_eq_left h]
  rcases d.eq_zero_or_pos with rfl | hd
  · rcases hκ.eq_or_lt with rfl | hpos
    · exact (vmfMeanResultantLength_eq_zero_iff 0 h.choose_spec.1).mp
        (h.choose_spec.2.trans (vmfMeanResultantLength_zero 0))
    · have hpos' : 0 < h.choose := h.choose_spec.1.lt_of_ne' fun h0 ↦ by
        have hz := h.choose_spec.2
        rw [h0, vmfMeanResultantLength_zero] at hz
        exact hpos.ne' ((vmfMeanResultantLength_eq_zero_iff 0 hκ).mp hz.symm)
      have h2 : (vmfMeanResultantLength 2 h.choose)⁻¹ = (vmfMeanResultantLength 2 κ)⁻¹ := by
        rw [← vmfMeanResultantLength_zero_dim_eq_inv_two hpos',
          ← vmfMeanResultantLength_zero_dim_eq_inv_two hpos]
        exact h.choose_spec.2
      exact (strictMonoOn_vmfMeanResultantLength le_rfl).injOn h.choose_spec.1 hκ (inv_inj.mp h2)
  · exact (bijOn_vmfMeanResultantLength_Ici hd).injOn h.choose_spec.1 hκ h.choose_spec.2

/-- In positive dimension, for `0 ≤ r < 1` and `κ ≥ 0`, `A_d⁻¹ r = κ` if and only if
`A_d κ = r`. -/
theorem vmfMeanResultantLengthInv_eq_iff {d : ℕ} (hd : 0 < d) {r κ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hκ : 0 ≤ κ) :
    vmfMeanResultantLengthInv d r = κ ↔ vmfMeanResultantLength d κ = r := by
  constructor
  · rintro rfl
    exact vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr0 hr1
  · rintro rfl
    exact vmfMeanResultantLengthInv_vmfMeanResultantLength d hκ

/-- In positive dimension, `A_d⁻¹ r > 0` for `0 < r < 1`. -/
theorem vmfMeanResultantLengthInv_pos {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 < vmfMeanResultantLengthInv d r := by
  refine (vmfMeanResultantLengthInv_nonneg d r).lt_of_ne' fun h0 ↦ ?_
  have h := vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr0.le hr1
  rw [h0, vmfMeanResultantLength_zero] at h
  exact hr0.ne h

/-- In positive dimension, the inverse mean resultant length is strictly increasing on
`[0, 1)`. -/
theorem strictMonoOn_vmfMeanResultantLengthInv {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (vmfMeanResultantLengthInv d) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hle
  have hmono := (strictMonoOn_vmfMeanResultantLength_of_pos hd).monotoneOn
    (vmfMeanResultantLengthInv_nonneg d r₂) (vmfMeanResultantLengthInv_nonneg d r₁) (not_lt.mp hle)
  rw [vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr₂.1 hr₂.2,
    vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr₁.1 hr₁.2] at hmono
  exact hlt.not_ge hmono

/-- In every dimension, the inverse mean resultant length is continuous on `[0, 1)` (at `d = 0`
it is identically zero on `[0, 1)`). -/
theorem continuousOn_vmfMeanResultantLengthInv (d : ℕ) :
    ContinuousOn (vmfMeanResultantLengthInv d) (Ico 0 1) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with rfl | hrpos
    · exact vmfMeanResultantLengthInv_zero 0
    · unfold vmfMeanResultantLengthInv
      refine dite_eq_right fun ⟨κ, hκ, hκr⟩ ↦ ?_
      rcases hκ.eq_or_lt with rfl | hκpos
      · rw [vmfMeanResultantLength_zero] at hκr
        exact hrpos.ne hκr
      · rw [vmfMeanResultantLength_zero_dim_eq_inv_two hκpos] at hκr
        have hgt : 1 < (vmfMeanResultantLength 2 κ)⁻¹ :=
          (one_lt_inv₀ (vmfMeanResultantLength_pos two_pos hκpos)).mpr
            (vmfMeanResultantLength_lt_one le_rfl hκpos.le)
        linarith [hr.2]
  · let e : Ici (0 : ℝ) ≃o Ico (0 : ℝ) 1 :=
      { toFun := fun κ ↦ ⟨vmfMeanResultantLength d κ.val,
          (bijOn_vmfMeanResultantLength_Ici hd).mapsTo κ.property⟩
        invFun := fun r ↦ ⟨vmfMeanResultantLengthInv d r.val,
          vmfMeanResultantLengthInv_nonneg d r.val⟩
        left_inv := fun κ ↦ Subtype.ext <|
          vmfMeanResultantLengthInv_vmfMeanResultantLength d κ.property
        right_inv := fun r ↦ Subtype.ext <|
          vmfMeanResultantLength_vmfMeanResultantLengthInv hd r.property.1 r.property.2
        map_rel_iff' := fun {a b} ↦
          (strictMonoOn_vmfMeanResultantLength_of_pos hd).le_iff_le a.property b.property }
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtypeVal.comp e.symm.toHomeomorph.continuous)

/-- In positive dimension, the inverse mean resultant length diverges to `+∞` as `r → 1⁻`. -/
theorem tendsto_vmfMeanResultantLengthInv_nhdsLT_one {d : ℕ} (hd : 0 < d) :
    Tendsto (vmfMeanResultantLengthInv d) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  set K := max M 0
  have hK0 : 0 ≤ K := le_max_right M 0
  filter_upwards [Ioo_mem_nhdsLT (vmfMeanResultantLength_lt_one_of_pos hd hK0)] with r hr
  have hr0 : 0 ≤ r := (vmfMeanResultantLength_nonneg hd hK0).trans hr.1.le
  have hlt := strictMonoOn_vmfMeanResultantLengthInv hd
    ⟨vmfMeanResultantLength_nonneg hd hK0, vmfMeanResultantLength_lt_one_of_pos hd hK0⟩
    ⟨hr0, hr.2⟩ hr.1
  rw [vmfMeanResultantLengthInv_vmfMeanResultantLength d hK0] at hlt
  exact (le_max_left M 0).trans hlt.le

/-- In dimension one, the inverse mean resultant length on `[0, 1)` is
`r ↦ log ((1 + r) / (1 - r)) / 2`. -/
theorem vmfMeanResultantLengthInv_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    vmfMeanResultantLengthInv 1 r = log ((1 + r) / (1 - r)) / 2 := by
  have hlog : 0 ≤ log ((1 + r) / (1 - r)) / 2 :=
    div_nonneg (log_nonneg ((one_le_div (sub_pos.mpr hr1)).mpr (by linarith))) zero_le_two
  exact (vmfMeanResultantLengthInv_eq_iff one_pos hr0 hr1 hlog).mpr
    ((vmfMeanResultantLength_one hlog).trans (tanh_half_log_div hr0 hr1))

end MeanResultantLengthInversion

section MaximumLikelihoodExistence

/-- The norm of the resultant of a finite sample of unit vectors is at most the sample size. -/
theorem norm_sum_coe_sphere_le_card {E : Type*} [SeminormedAddCommGroup E]
    {ι : Type*} [Fintype ι] (x : ι → sphere (0 : E) 1) :
    ‖∑ i, (x i : E)‖ ≤ Fintype.card ι :=
  (norm_sum_le Finset.univ fun i ↦ (x i : E)).trans (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- For `κ ≥ 0`, the embedded mean of the von Mises–Fisher law of direction `m` and concentration
`κ` is `A_d(κ) • m` in every positive dimension, including dimension one. -/
theorem integral_coe_vonMisesFisherMeasure_of_nonneg (m : sphere (0 : E) 1)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x : sphere (0 : E) 1, (x : E) ∂vonMisesFisherMeasure m κ =
      vmfMeanResultantLength (Module.finrank ℝ E) κ • (m : E) := by
  have : Nontrivial E := nontrivial_of_ne (m : E) 0 (ne_zero_of_mem_sphere one_ne_zero m)
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rcases lt_or_ge (Module.finrank ℝ E) 2 with hd | hd
  · have h1 : Module.finrank ℝ E = 1 := by omega
    have hcoord : ∀ x : sphere (0 : E) 1, (x : E) = ⟪(m : E), (x : E)⟫ • (m : E) := fun x ↦ by
      have hm : ⟪(m : E), (m : E)⟫ = 1 :=
        inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere m)
      rcases eq_or_eq_neg_of_norm_eq_of_finrank_eq_one h1
        ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere m).symm) with h | h
      · rw [h, hm, one_smul]
      · rw [h, inner_neg_right, hm, neg_smul, one_smul]
    have hfun : (fun x : sphere (0 : E) 1 ↦ (x : E)) =
        fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫ • (m : E) :=
      funext hcoord
    rw [hfun, integral_smul_const, vonMisesFisherMeasure_of_nonneg m hκ,
      ← uniformSphereMeasure_tilted_mul_inner,
      integral_tilted_mul_self (by simp [integrableExpSet_inner_uniformSphereMeasure]),
      deriv_cgf_inner_uniformSphereMeasure_of_finrank_eq_one h1 m, h1,
      vmfMeanResultantLength_one hκ]
  · exact integral_coe_vonMisesFisherMeasure hd m hκ

/-- Simultaneously negating the direction and concentration leaves `vmfLogLikelihood` unchanged,
as both determine the same natural parameter `κ • m`. -/
@[simp]
theorem vmfLogLikelihood_neg_neg (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) (κ : ℝ) :
    vmfLogLikelihood x (-m) (-κ) = vmfLogLikelihood x m κ := by
  have h : (-κ) • ((-m : sphere (0 : E) 1) : E) = κ • (m : E) := by
    rw [coe_neg_sphere, smul_neg, neg_smul, neg_neg]
  rw [vmfLogLikelihood_def, vmfLogLikelihood_def, h]

/-- For a nonempty sample with zero resultant, a pair `(m, κ)` maximizes the log-likelihood over
nonnegative concentrations if and only if `κ = 0`. -/
theorem isMaxOn_vmfLogLikelihood_iff_snd_eq_zero [Nonempty ι]
    (x : ι → sphere (0 : E) 1) (hS : ∑ i, (x i : E) = 0) (p : sphere (0 : E) 1 × ℝ) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      p.2 = 0 := by
  rcases le_or_gt 0 p.2 with hp | hp
  · rw [isMaxOn_vmfLogLikelihood_iff_integral_eq x p hp, hS, smul_zero,
      integral_coe_vonMisesFisherMeasure_of_nonneg p.1 hp, smul_eq_zero,
      or_iff_left (ne_zero_of_mem_sphere one_ne_zero p.1),
      vmfMeanResultantLength_eq_zero_iff _ hp]
  · have hneg : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
        {q | 0 ≤ q.2} p ↔
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
          {q | 0 ≤ q.2} (-p.1, -p.2) := by
      simp only [isMaxOn_iff, vmfLogLikelihood_neg_neg]
    rw [hneg, isMaxOn_vmfLogLikelihood_iff_integral_eq x (-p.1, -p.2) (neg_nonneg.mpr hp.le),
      hS, smul_zero, integral_coe_vonMisesFisherMeasure_of_nonneg (-p.1) (neg_nonneg.mpr hp.le),
      smul_eq_zero, or_iff_left (ne_zero_of_mem_sphere one_ne_zero (-p.1)),
      vmfMeanResultantLength_eq_zero_iff _ (neg_nonneg.mpr hp.le), neg_eq_zero]

/-- For a sample with nonzero resultant, a feasible pair maximizes the log-likelihood if and only
if its direction is `S / ‖S‖` and its mean resultant length is `‖S‖ / n`, in every positive
dimension (including dimension one). -/
theorem isMaxOn_vmfLogLikelihood_iff_of_pos_norm (x : ι → sphere (0 : E) 1)
    (hS : 0 < ‖∑ i, (x i : E)‖) (p : sphere (0 : E) 1 × ℝ) (hp : 0 ≤ p.2) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      ((p.1 : E) = ‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E) ∧
        vmfMeanResultantLength (Module.finrank ℝ E) p.2 =
          ‖∑ i, (x i : E)‖ / Fintype.card ι) := by
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA := vmfMeanResultantLength_nonneg (Module.finrank_pos (R := ℝ) (M := E)) hp
  rw [isMaxOn_vmfLogLikelihood_iff_integral_eq x p hp,
    integral_coe_vonMisesFisherMeasure_of_nonneg p.1 hp,
    eq_inv_smul_iff₀ hn.ne', smul_smul, smul_coe_sphere_eq_iff (mul_nonneg hn.le hA) _ hS,
    eq_div_iff hn.ne', mul_comm _ (Fintype.card ι : ℝ)]

/-- When `0 < ‖S‖ < n`, a feasible pair maximizes the log-likelihood if and only if its direction
is `S / ‖S‖` and its concentration is `A_d⁻¹(‖S‖ / n)`. -/
theorem isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv (x : ι → sphere (0 : E) 1)
    (hS : 0 < ‖∑ i, (x i : E)‖) (hSn : ‖∑ i, (x i : E)‖ < Fintype.card ι)
    (p : sphere (0 : E) 1 × ℝ) (hp : 0 ≤ p.2) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      ((p.1 : E) = ‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E) ∧
        p.2 = vmfMeanResultantLengthInv (Module.finrank ℝ E)
          (‖∑ i, (x i : E)‖ / Fintype.card ι)) := by
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isMaxOn_vmfLogLikelihood_iff_of_pos_norm x hS p hp, eq_comm (a := p.2),
    vmfMeanResultantLengthInv_eq_iff (Module.finrank_pos (R := ℝ) (M := E))
      (div_nonneg hS.le hn.le) ((div_lt_one hn).mpr hSn) hp]

/-- For a nonempty sample whose resultant has norm equal to the sample size, no pair maximizes the
log-likelihood over nonnegative concentrations. -/
theorem not_isMaxOn_vmfLogLikelihood_of_norm_sum_eq_card [Nonempty ι]
    (x : ι → sphere (0 : E) 1) (hS : ‖∑ i, (x i : E)‖ = Fintype.card ι)
    (p : sphere (0 : E) 1 × ℝ) :
    ¬ IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p := by
  intro hmax
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : 0 < ‖∑ i, (x i : E)‖ := hS.symm ▸ hn
  rcases le_or_gt 0 p.2 with hp | hp
  · have hA := ((isMaxOn_vmfLogLikelihood_iff_of_pos_norm x hSpos p hp).mp hmax).2
    rw [hS, div_self hn.ne'] at hA
    exact (vmfMeanResultantLength_lt_one_of_pos (Module.finrank_pos (R := ℝ) (M := E)) hp).ne hA
  · have hmax' : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
        {q | 0 ≤ q.2} (-p.1, -p.2) :=
      isMaxOn_iff.mpr fun q hq ↦ by
        simpa only [vmfLogLikelihood_neg_neg] using isMaxOn_iff.mp hmax q hq
    have hA := ((isMaxOn_vmfLogLikelihood_iff_of_pos_norm x hSpos (-p.1, -p.2)
      (neg_nonneg.mpr hp.le)).mp hmax').2
    rw [hS, div_self hn.ne'] at hA
    exact (vmfMeanResultantLength_lt_one_of_pos (Module.finrank_pos (R := ℝ) (M := E))
      (neg_nonneg.mpr hp.le)).ne hA

/-- For a sample with nonzero resultant, the log-likelihood at any maximizer over nonnegative
concentrations is strictly positive. -/
theorem vmfLogLikelihood_pos_of_isMaxOn (x : ι → sphere (0 : E) 1)
    (hS : 0 < ‖∑ i, (x i : E)‖) {p : sphere (0 : E) 1 × ℝ}
    (hmax : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} p) :
    0 < vmfLogLikelihood x p.1 p.2 := by
  have h0 : 0 ≤ vmfLogLikelihood x p.1 p.2 := by
    simpa only [vmfLogLikelihood_zero] using
      isMaxOn_iff.mp hmax (p.1, 0) (Set.mem_ofPred_eq.mpr le_rfl)
  refine h0.lt_of_ne' fun heq ↦ ?_
  have hmax0 : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} (p.1, 0) :=
    isMaxOn_iff.mpr fun q hq ↦ by
      rw [vmfLogLikelihood_zero, ← heq]
      exact hmax hq
  have hA := ((isMaxOn_vmfLogLikelihood_iff_of_pos_norm x hS (p.1, 0) le_rfl).mp hmax0).2
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have hdiv : 0 < ‖∑ i, (x i : E)‖ / Fintype.card ι :=
    div_pos hS (Nat.cast_pos.mpr Fintype.card_pos)
  rw [vmfMeanResultantLength_zero] at hA
  exact hdiv.ne hA

/-- For a nonempty sample on the unit sphere, the von Mises–Fisher log-likelihood attains its
maximum over nonnegative concentrations if and only if `‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem exists_isMaxOn_vmfLogLikelihood_iff [Nonempty ι] (x : ι → sphere (0 : E) 1) :
    (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p) ↔
      ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  constructor
  · rintro ⟨p, -, hmax⟩
    exact (norm_sum_coe_sphere_le_card x).lt_of_ne fun heq ↦
      not_isMaxOn_vmfLogLikelihood_of_norm_sum_eq_card x heq p hmax
  · intro hSn
    rcases (norm_nonneg (∑ i, (x i : E))).eq_or_lt with hS0 | hSpos
    · let e : sphere (0 : E) 1 := x (Classical.arbitrary ι)
      exact ⟨(e, 0), le_rfl,
        (isMaxOn_vmfLogLikelihood_iff_snd_eq_zero x (norm_eq_zero.mp hS0.symm) (e, 0)).mpr rfl⟩
    · let m₀ : sphere (0 : E) 1 :=
        ⟨‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le),
            inv_mul_cancel₀ hSpos.ne']⟩
      let κ₀ := vmfMeanResultantLengthInv (Module.finrank ℝ E)
        (‖∑ i, (x i : E)‖ / Fintype.card ι)
      have hκ₀ : 0 ≤ κ₀ := vmfMeanResultantLengthInv_nonneg _ _
      exact ⟨(m₀, κ₀), hκ₀,
        (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn (m₀, κ₀) hκ₀).mpr
          ⟨rfl, rfl⟩⟩

/-- **Existence and uniqueness of the von Mises–Fisher MLE.** For any finite sample on the unit
sphere of a finite-dimensional real inner product space, the log-likelihood has a unique maximizer
over nonnegative concentrations if and only if `0 < ‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem existsUnique_isMaxOn_vmfLogLikelihood_iff (x : ι → sphere (0 : E) 1) :
    (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p) ↔
      0 < ‖∑ i, (x i : E)‖ ∧ ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  constructor
  · rintro ⟨p, ⟨hp, hmax⟩, huniq⟩
    have hSpos : 0 < ‖∑ i, (x i : E)‖ := by
      refine (norm_nonneg _).lt_of_ne' fun hS0 ↦ ?_
      have hneg : (-p.1, (0 : ℝ)) ≠ (p.1, 0) := fun h ↦
        (ne_neg_of_mem_unit_sphere ℝ p.1) (congrArg Prod.fst h).symm
      rcases isEmpty_or_nonempty ι with _ | _
      · have h1 : (p.1, (0 : ℝ)) = p := huniq (p.1, 0) ⟨le_rfl, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
        have h2 : (-p.1, (0 : ℝ)) = p :=
          huniq (-p.1, 0) ⟨le_rfl, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
        exact hneg (h2.trans h1.symm)
      · have h1 : (p.1, (0 : ℝ)) = p := huniq (p.1, 0) ⟨le_rfl,
          (isMaxOn_vmfLogLikelihood_iff_snd_eq_zero x (norm_eq_zero.mp hS0) _).mpr rfl⟩
        have h2 : (-p.1, (0 : ℝ)) = p := huniq (-p.1, 0) ⟨le_rfl,
          (isMaxOn_vmfLogLikelihood_iff_snd_eq_zero x (norm_eq_zero.mp hS0) _).mpr rfl⟩
        exact hneg (h2.trans h1.symm)
    have : Nonempty ι := Finset.univ_nonempty_iff.mp
      (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hSpos))
    exact ⟨hSpos, (exists_isMaxOn_vmfLogLikelihood_iff x).mp ⟨p, hp, hmax⟩⟩
  · rintro ⟨hSpos, hSn⟩
    let m₀ : sphere (0 : E) 1 :=
      ⟨‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le),
          inv_mul_cancel₀ hSpos.ne']⟩
    let κ₀ := vmfMeanResultantLengthInv (Module.finrank ℝ E)
      (‖∑ i, (x i : E)‖ / Fintype.card ι)
    have hκ₀ : 0 ≤ κ₀ := vmfMeanResultantLengthInv_nonneg _ _
    refine ⟨(m₀, κ₀), ⟨hκ₀,
      (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn (m₀, κ₀) hκ₀).mpr
        ⟨rfl, rfl⟩⟩, fun p ⟨hp, hmax⟩ ↦ ?_⟩
    obtain ⟨hm, hκ⟩ :=
      (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn p hp).mp hmax
    exact Prod.ext (Subtype.ext hm) hκ

/-- **Existence and uniqueness of the von Mises–Fisher MLE (inequality form).** Over `κ ≥ 0`,
a unique maximizer of `vmfLogLikelihood x` exists if and only if `0 < ‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem existsUnique_isMax_vmfLogLikelihood_iff (x : ι → sphere (0 : E) 1) :
    (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        ∀ q : sphere (0 : E) 1 × ℝ, 0 ≤ q.2 →
          vmfLogLikelihood x q.1 q.2 ≤ vmfLogLikelihood x p.1 p.2) ↔
      0 < ‖∑ i, (x i : E)‖ ∧ ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  simpa only [isMaxOn_iff, Set.mem_ofPred_eq] using existsUnique_isMaxOn_vmfLogLikelihood_iff x

end MaximumLikelihoodExistence

section Examples

/-- Sharpness of `0 < d` in `bijOn_vmfMeanResultantLength_Ici` and
`existsUnique_vmfMeanResultantLength_eq_iff`: at `d = 0`, `A_0(κ) > 1` for every `κ > 0`, so
`1 / 2` has no nonnegative preimage. -/
example : ¬ (∃ κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength 0 κ = 1 / 2) := by
  rintro ⟨κ, hκ, h⟩
  rcases hκ.eq_or_lt with rfl | hpos
  · norm_num at h
  · rw [vmfMeanResultantLength_zero_dim_eq_inv_two hpos] at h
    have hlt : vmfMeanResultantLength 2 κ < 1 := vmfMeanResultantLength_lt_one le_rfl hpos.le
    have hpos2 : 0 < vmfMeanResultantLength 2 κ := vmfMeanResultantLength_pos two_pos hpos
    have hgt : 1 < (vmfMeanResultantLength 2 κ)⁻¹ := (one_lt_inv₀ hpos2).mpr hlt
    linarith

/-- Sharpness of `0 < d` for monotonicity: `A_0` is strictly decreasing on `(0, ∞)`. -/
example : vmfMeanResultantLength 0 2 < vmfMeanResultantLength 0 1 := by
  rw [vmfMeanResultantLength_zero_dim_eq_inv_two two_pos,
    vmfMeanResultantLength_zero_dim_eq_inv_two one_pos]
  exact inv_strictAnti₀ (vmfMeanResultantLength_pos two_pos one_pos)
    (strictMonoOn_vmfMeanResultantLength le_rfl zero_le_one zero_le_two one_lt_two)

/-- Sharpness of `0 ≤ κ` in `vmfMeanResultantLength_one` and
`vmfMeanResultantLength_eq_zero_iff`: at `d = 1` and `κ = -1`, `A_1(-1) = 0 ≠ tanh (-1)`. -/
example : vmfMeanResultantLength 1 (-1) = 0 ∧ vmfMeanResultantLength 1 (-1) ≠ tanh (-1) := by
  have hrpow : ((-1 : ℝ) / 2) ^ (1 / 2 : ℝ) = 0 := by
    rw [rpow_def_of_neg (by norm_num)]
    have hcos : cos ((1 / 2 : ℝ) * π) = 0 := by rw [mul_comm, mul_one_div]; exact cos_pi_div_two
    rw [hcos, mul_zero]
  have h0 : vmfMeanResultantLength 1 (-1) = 0 := by
    rw [vmfMeanResultantLength_def, Nat.cast_one, besselI_eq_rpow_mul, hrpow, zero_mul, zero_div]
  refine ⟨h0, ?_⟩
  rw [h0]
  simpa only [tanh_zero] using (strictMono_tanh (by norm_num : (-1 : ℝ) < 0)).ne'

/-- Sharpness of `[Nonempty ι]` in `exists_isMaxOn_vmfLogLikelihood_iff` and
`isMaxOn_vmfLogLikelihood_iff_snd_eq_zero`: on an empty sample in `ℝ`, `(1, 1)` maximizes the
log-likelihood even though `1 ≠ 0` and `¬ (‖∑ i, x i‖ < 0)`. -/
example (x : Fin 0 → sphere (0 : ℝ) 1) :
    IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
      (⟨1, by simp⟩, 1) ∧ ¬ (‖∑ i, (x i : ℝ)‖ < Fintype.card (Fin 0)) :=
  ⟨isMaxOn_iff.mpr fun _ _ ↦ by simp, by simp⟩

/-- A single observation has `‖S‖ = 1 = n`, so no von Mises–Fisher MLE exists. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : sphere (0 : E) 1) :
    ¬ (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood (fun _ : Fin 1 ↦ u) q.1 q.2)
          {q | 0 ≤ q.2} p) := by
  rw [exists_isMaxOn_vmfLogLikelihood_iff]
  simp [norm_eq_of_mem_sphere u]

/-- Two antipodal observations have resultant `0`: every `(m, 0)` is a maximizer, so a maximizer
exists (`‖S‖ = 0 < 2`) but is not unique. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : sphere (0 : E) 1) :
    (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, -u] q.1 q.2)
          {q | 0 ≤ q.2} p) ∧
      ¬ (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, -u] q.1 q.2)
          {q | 0 ≤ q.2} p) := by
  rw [exists_isMaxOn_vmfLogLikelihood_iff, existsUnique_isMaxOn_vmfLogLikelihood_iff]
  have hS : (∑ i : Fin 2, (![u, -u] i : E)) = 0 := by simp [Fin.sum_univ_two]
  simp [hS]

/-- Two orthogonal unit vectors have resultant norm `√2 ∈ (0, 2)`, so a unique von Mises–Fisher
MLE exists. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u v : sphere (0 : E) 1} (huv : ⟪(u : E), (v : E)⟫ = 0) :
    ∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
      IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, v] q.1 q.2)
        {q | 0 ≤ q.2} p := by
  rw [existsUnique_isMaxOn_vmfLogLikelihood_iff]
  have hsum : ∑ i : Fin 2, (![u, v] i : E) = (u : E) + (v : E) := by simp [Fin.sum_univ_two]
  have hsq : ‖(u : E) + (v : E)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, huv]
    norm_num
  rw [hsum, Fintype.card_fin]
  norm_num only
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h0 : ‖(u : E) + (v : E)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq
    norm_num at hsq
  · nlinarith [norm_nonneg ((u : E) + (v : E))]

/-- In dimension one (`E = ℝ`), the sample `![1, 1, -1]` has resultant `1` (`0 < 1 < 3`), and its
unique feasible MLE is `(1, log 2 / 2)`; moreover `(-1, -(log 2 / 2))` also attains the same
maximum over `{q | 0 ≤ q.2}`, showing sharpness of `0 ≤ p.2` in
`isMaxOn_vmfLogLikelihood_iff_of_pos_norm` and
`isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let x : Fin 3 → sphere (0 : ℝ) 1 := ![e, e, -e]
    IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
        (e, log 2 / 2) ∧
      IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
        (-e, -(log 2 / 2)) := by
  intro e x
  have hS : ∑ i : Fin 3, (x i : ℝ) = 1 := by simp [x, e, Fin.sum_univ_three]
  have hSpos : 0 < ‖∑ i : Fin 3, (x i : ℝ)‖ := by rw [hS]; norm_num
  have hSn : ‖∑ i : Fin 3, (x i : ℝ)‖ < Fintype.card (Fin 3) := by rw [hS]; norm_num
  have hκ : 0 ≤ log 2 / 2 := div_nonneg (log_nonneg one_le_two) zero_le_two
  have hmax : IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} (e, log 2 / 2) := by
    refine (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn
      (e, log 2 / 2) hκ).mpr ⟨by simp [hS, e], ?_⟩
    rw [Module.finrank_self, hS, norm_one, Fintype.card_fin, Nat.cast_ofNat,
      vmfMeanResultantLengthInv_one (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hmax, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
  simpa only [vmfLogLikelihood_neg_neg] using isMaxOn_iff.mp hmax q hq

end Examples

end TauCeti.Probability
