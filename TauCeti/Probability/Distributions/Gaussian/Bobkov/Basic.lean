/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Bobkov.Cube
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Bobkov's functional isoperimetric inequality

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space `E` and
`I` the Gaussian isoperimetric profile. Bobkov's inequality states that every locally Lipschitz
`f : E → ℝ` with values in `[0, 1]` satisfies

`I(∫ f dγ) ≤ ∫ √(I(f)² + ‖Df‖²) dγ`.

It is a functional form of the Gaussian isoperimetric inequality: since `I(0) = I(1) = 0`, applying
it to Lipschitz approximations of the indicator of a closed set bounds the profile at the measure of
the set by the Gaussian Minkowski content of the set.

The proof is Bobkov's. The inequality on the discrete cube, applied to `f` along the normalized
block sums `∑ εᵢₗ bᵢ / √n` of an orthonormal basis `b`, passes to the limit `n → ∞` by the central
limit theorem when `f` is `C¹` with compact support. Smooth approximation gives Lipschitz functions
with compact support, and cutoffs give locally Lipschitz functions.

## Main results

* `LocallyLipschitz.ofReal_gaussianIsoperimetricProfile_integral_le_lintegral`: Bobkov's inequality
  for locally Lipschitz functions, with the right side in `[0, ∞]`.
* `LipschitzWith.gaussianIsoperimetricProfile_integral_le_integral`: Bobkov's inequality for
  Lipschitz functions, with real integrals.

## References

* Sergey G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of
  the isoperimetric inequality in Gauss space*, Annals of Probability 25 (1997), 206–214.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace TauCeti.Probability

local notation "I" => gaussianIsoperimetricProfile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-! ### Smooth functions with compact support -/

/-- Increasing `a'` by `r` and `b'` by `s` increases `√(a' ^ 2 + b' ^ 2)` by at most `r + s`. -/
private theorem sqrt_sq_add_sq_le_add {a a' b b' r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h₁ : a ≤ a' + r) (h₂ : b ≤ b' + s) :
    √(a ^ 2 + b ^ 2) ≤ √(a' ^ 2 + b' ^ 2) + (r + s) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hsq := Real.sq_sqrt (show 0 ≤ a' ^ 2 + b' ^ 2 by positivity)
  have h₃ : a' ≤ √(a' ^ 2 + b' ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h₄ : b' ≤ √(a' ^ 2 + b' ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  nlinarith [pow_le_pow_left₀ ha h₁ 2, pow_le_pow_left₀ hb h₂ 2, mul_le_mul_of_nonneg_left h₃ hr,
    mul_le_mul_of_nonneg_left h₄ hs, mul_nonneg hr hs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A `C¹` function with compact support is differentiable uniformly in the base point. -/
private theorem exists_forall_abs_sub_le_of_hasCompactSupport (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ y w : E, ‖w‖ < r → |f y - f (y + w)| ≤ |fderiv ℝ f y w| + δ * ‖w‖ := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1
    ((hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)) δ hδ
  refine ⟨r, hr, fun y w hw ↦ ?_⟩
  have hmv := (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le' (f := f) (𝕜 := ℝ)
    (φ := fderiv ℝ f y) (C := δ) (fun z _ ↦ (hf.differentiable one_ne_zero) z)
    (fun z hz ↦ (dist_eq_norm _ _).symm.trans_le (h hz).le) (mem_ball_self hr)
    (y := y + w) (by simpa using hw)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmv
  rw [abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (f (y + w) - f y) (fderiv ℝ f y w)]

section BlockSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {ι : Type*}
  [Fintype ι]

/-- The block sum `∑ εᵢₗ bᵢ / √n` of an orthonormal basis `b`, as a function on the cube: the signs
`εᵢₗ` are the characters `walsh {(i, l)}`. -/
private def blockSum (b : OrthonormalBasis ι ℝ E) (n : ℕ) (x : ι × Fin n → ZMod 2) : E :=
  ∑ j, walsh {j} x • ((√(n : ℝ))⁻¹ • b j.1)

variable [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) {K δ r : ℝ} {n : ℕ}

/-- Flipping the coordinate `(i, l)` moves the block sum by `± 2 bᵢ / √n`, so `f` changes by at most
`2 (|∂ᵢ f| + δ) / √n`. -/
private theorem sq_half_sub_blockSum_flip_le
    (hdiff : ∀ y w : E, ‖w‖ < r → |f y - f (y + w)| ≤ |fderiv ℝ f y w| + δ * ‖w‖)
    (hn : 2 * (√(n : ℝ))⁻¹ < r) (x : ι × Fin n → ZMod 2) (j : ι × Fin n) :
    ((f (blockSum b n x) - f (blockSum b n (x + Pi.single j 1))) / 2) ^ 2 ≤
      (|fderiv ℝ f (blockSum b n x) (b j.1)| + δ) ^ 2 / n := by
  have hflip : blockSum b n (x + Pi.single j 1) =
      blockSum b n x + (-2 * walsh {j} x) • ((√(n : ℝ))⁻¹ • b j.1) := by
    rw [blockSum, blockSum, sum_walsh_singleton_add_single_smul]
    module
  have hw : ‖(-2 * walsh {j} x) • ((√(n : ℝ))⁻¹ • b j.1)‖ = 2 * (√(n : ℝ))⁻¹ := by
    rw [norm_smul, norm_smul, b.norm_eq_one, Real.norm_eq_abs, abs_mul, abs_walsh]
    simp
  have h := hdiff (blockSum b n x) _ (hw.trans_lt hn)
  have hd : |fderiv ℝ f (blockSum b n x) ((-2 * walsh {j} x) • ((√(n : ℝ))⁻¹ • b j.1))| =
      2 * (√(n : ℝ))⁻¹ * |fderiv ℝ f (blockSum b n x) (b j.1)| := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_walsh]
    simp [mul_assoc]
  rw [← hflip, hw, hd] at h
  have h' : |(f (blockSum b n x) - f (blockSum b n (x + Pi.single j 1))) / 2| ≤
      (|fderiv ℝ f (blockSum b n x) (b j.1)| + δ) / √n := by
    rw [abs_div, abs_two, div_eq_mul_inv _ (√(n : ℝ))]
    linarith
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans_eq ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The discrete gradient of `f` along the block sums is at most the norm of the derivative, up to
an error that vanishes with `δ`. -/
private theorem sum_sq_half_sub_blockSum_flip_le (hδ : 0 ≤ δ) (hK : ∀ y, ‖fderiv ℝ f y‖ ≤ K)
    (hdiff : ∀ y w : E, ‖w‖ < r → |f y - f (y + w)| ≤ |fderiv ℝ f y w| + δ * ‖w‖)
    (hn0 : n ≠ 0) (hn : 2 * (√(n : ℝ))⁻¹ < r) (x : ι × Fin n → ZMod 2) :
    ∑ j, ((f (blockSum b n x) - f (blockSum b n (x + Pi.single j 1))) / 2) ^ 2 ≤
      ‖fderiv ℝ f (blockSum b n x)‖ ^ 2 + Fintype.card ι * (2 * K * δ + δ ^ 2) := by
  refine (sum_le_sum fun j _ ↦ sq_half_sub_blockSum_flip_le b hdiff hn x j).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0 : (n : ℝ) ≠ 0)]
  have hcoord (i : ι) : |fderiv ℝ f (blockSum b n x) (b i)| ≤ K := by
    have := (fderiv ℝ f (blockSum b n x)).le_opNorm (b i)
    rw [b.norm_eq_one, mul_one] at this
    exact this.trans (hK _)
  calc ∑ i, (|fderiv ℝ f (blockSum b n x) (b i)| + δ) ^ 2
      ≤ ∑ i, (‖fderiv ℝ f (blockSum b n x) (b i)‖ ^ 2 + (2 * K * δ + δ ^ 2)) :=
        sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          nlinarith [mul_le_mul_of_nonneg_right (hcoord i) hδ]
    _ = _ := by
        rw [sum_add_distrib, b.sum_sq_norm_apply_eq_norm_sq, sum_const, card_univ, nsmul_eq_mul]

/-- The cube inequality for `f` along the block sums, with an error `η` under the root. -/
private theorem eventually_profile_expect_le (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      I (𝔼 ε : ι × Fin n → ℤˣ, f (∑ j, ε j • ((√(n : ℝ))⁻¹ • b j.1))) ≤
        𝔼 ε : ι × Fin n → ℤˣ, (fun x ↦ √(I (f x) ^ 2 + (‖fderiv ℝ f x‖ ^ 2 + η)))
          (∑ j, ε j • ((√(n : ℝ))⁻¹ • b j.1)) := by
  obtain ⟨K, hK⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, Fintype.card ι * (2 * K * δ + δ ^ 2) ≤ η := by
    have hlim : Tendsto (fun δ : ℝ ↦ Fintype.card ι * (2 * K * δ + δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ ↦ Fintype.card ι * (2 * K * δ + δ ^ 2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (hlim.eventually (ge_mem_nhds hη))).exists
  obtain ⟨r, hr, hdiff⟩ := exists_forall_abs_sub_le_of_hasCompactSupport hf hc hδ
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * (√(n : ℝ))⁻¹ < r := by
    have : Tendsto (fun n : ℕ ↦ 2 * (√(n : ℝ))⁻¹) atTop (𝓝 (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [hsmall, eventually_ne_atTop 0] with n hn hn0
  have hY (ε : ι × Fin n → ℤˣ) :
      ∑ j, ε j • ((√(n : ℝ))⁻¹ • b j.1) = blockSum b n (signCubeEquiv _ ε) :=
    (sum_walsh_singleton_signCubeEquiv_smul ε _).symm
  simp only [hY]
  rw [Fintype.expect_equiv (signCubeEquiv (ι × Fin n)) _ (fun x ↦ f (blockSum b n x)) fun _ ↦ rfl,
    Fintype.expect_equiv (signCubeEquiv (ι × Fin n)) _ (fun x ↦ √(I (f (blockSum b n x)) ^ 2 +
      (‖fderiv ℝ f (blockSum b n x)‖ ^ 2 + η))) fun _ ↦ rfl]
  refine (gaussianIsoperimetricProfile_expect_le (fun x ↦ f (blockSum b n x)) fun x ↦ h01 _).trans
    (expect_le_expect fun x _ ↦ Real.sqrt_le_sqrt (add_le_add_right ?_ _))
  exact (sum_sq_half_sub_blockSum_flip_le b hδ.le hK hdiff hn0 hn x).trans (by gcongr)

end BlockSum

/-- Bobkov's inequality for `C¹` functions with compact support. -/
private theorem profile_integral_le_of_contDiff (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    I (∫ x, f x ∂stdGaussian E) ≤ ∫ x, √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  have hdf := hf.continuous_fderiv one_ne_zero
  have hI := continuous_gaussianIsoperimetricProfile
  obtain ⟨K, hK⟩ := hdf.bounded_above_of_compact_support (hc.fderiv ℝ)
  let b := stdOrthonormalBasis ℝ E
  -- The central limit theorem for the block sums of the basis `b`.
  have hclt (F : BoundedContinuousFunction E ℝ) := tendsto_expect_sum_units_inv_sqrt_smul b F
  have hlaw (F : BoundedContinuousFunction E ℝ) :
      ∫ y, F (gaussianSumCLM b y) ∂stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
        ∫ x, F x ∂stdGaussian E := by
    rw [← stdGaussian_map b.repr.symm, integral_map (by fun_prop) (by fun_prop)]
    simp only [gaussianSumCLM_apply, b.sum_repr_symm]
  let G (η : ℝ) : BoundedContinuousFunction E ℝ := .ofNormedAddCommGroup
    (fun x ↦ √(I (f x) ^ 2 + (‖fderiv ℝ f x‖ ^ 2 + η))) (by fun_prop)
    (√(gaussianPDFReal 0 1 0 ^ 2 + (K ^ 2 + η))) fun x ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exacts [gaussianIsoperimetricProfile_nonneg _, gaussianIsoperimetricProfile_le _, hK x]
  have hint (η : ℝ) : Integrable (fun x ↦ √(I (f x) ^ 2 + (‖fderiv ℝ f x‖ ^ 2 + η)))
      (stdGaussian E) := (G η).integrable _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let F : BoundedContinuousFunction E ℝ := .ofNormedAddCommGroup f hf.continuous 1 fun x ↦ by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have h := le_of_tendsto_of_tendsto ((hI.tendsto _).comp (hclt F)) (hclt (G (ε ^ 2)))
    (eventually_profile_expect_le b hf hc h01 (sq_pos_of_pos hε))
  rw [hlaw, hlaw] at h
  refine h.trans ?_
  calc ∫ x, G (ε ^ 2) x ∂stdGaussian E
      ≤ ∫ x, (√(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) + ε) ∂stdGaussian E := by
        refine integral_mono (hint _) (by simpa using (hint 0).add (integrable_const ε)) fun x ↦ ?_
        have := Real.sqrt_add_le_add_sqrt (I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) (ε ^ 2)
        rwa [Real.sqrt_sq hε.le, add_assoc] at this
    _ = _ := by
        rw [integral_add (by simpa using hint 0) (integrable_const ε)]
        simp

/-! ### Lipschitz and locally Lipschitz functions -/

/-- The Gaussian isoperimetric profile is at most `1`. -/
private theorem gaussianIsoperimetricProfile_le_one (u : ℝ) : I u ≤ 1 := by
  refine (gaussianIsoperimetricProfile_le u).trans ?_
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  simpa using inv_le_one_of_one_le₀ this

/-- Bobkov's inequality for Lipschitz functions with compact support. -/
private theorem profile_integral_le_of_hasCompactSupport {K : ℝ≥0} (hf : LipschitzWith K f)
    (hc : HasCompactSupport f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    I (∫ x, f x ∂stdGaussian E) ≤ ∫ x, √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  have hI := continuous_gaussianIsoperimetricProfile
  obtain ⟨g, s, hs, -, -, hg, hunif, hae⟩ :=
    hf.exists_seq_contDiff_hasCompactSupport_tendstoUniformly_ae_fderiv hc isOpen_univ
      (Set.subset_univ _) (convex_Icc (0 : ℝ) 1) isClosed_Icc h01 (μ := volume)
  have hdg (n : ℕ) := (hg n).1.continuous_fderiv (by simp)
  have hlim₁ : Tendsto (fun n ↦ ∫ x, g n x ∂stdGaussian E) atTop
      (𝓝 (∫ x, f x ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hg n).1.continuous.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg ((hg n).2.2.2 x).1]
        exact ((hg n).2.2.2 x).2)
      (ae_of_all _ fun x ↦ hunif.tendsto_at x)
  have hlim₂ : Tendsto (fun n ↦ ∫ x, √(I (g n x) ^ 2 + ‖fderiv ℝ (g n) x‖ ^ 2) ∂stdGaussian E)
      atTop (𝓝 (∫ x, √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ √(gaussianPDFReal 0 1 0 ^ 2 + (K : ℝ) ^ 2)) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · have := (hg n).1.continuous
      have := hdg n
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exacts [gaussianIsoperimetricProfile_nonneg _, gaussianIsoperimetricProfile_le _,
        norm_fderiv_le_of_lipschitz ℝ (hg n).2.1]
    · filter_upwards [stdGaussian_absolutelyContinuous_volume.ae_le hae] with x hx
      exact ((((hI.tendsto _).comp (hunif.tendsto_at x)).pow 2).add (hx.norm.pow 2)).sqrt
  exact le_of_tendsto_of_tendsto' ((hI.tendsto _).comp hlim₁) hlim₂ fun n ↦
    profile_integral_le_of_contDiff ((hg n).1.of_le (by simp))
      (hs.of_isClosed_subset (isClosed_tsupport _) (hg n).2.2.1) (hg n).2.2.2

omit [FiniteDimensional ℝ E] in
/-- The integrand in Bobkov's inequality is measurable. -/
private theorem measurable_sqrt_profile_sq_add_sq (hf : Continuous f) :
    Measurable fun x ↦ √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) := by
  have := continuous_gaussianIsoperimetricProfile.measurable
  have := hf.measurable
  have := measurable_fderiv ℝ f
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise cost of a cutoff: replacing `f` by `ψ f`, where `ψ` is `1` on `s` and
`L`-Lipschitz, increases the integrand by at most `L`, plus `1` outside `s`. -/
private theorem sqrt_profile_cutoff_mul_le {x : E} (hf : DifferentiableAt ℝ f x)
    (h01 : f x ∈ Icc (0 : ℝ) 1) {ψ : E → ℝ} (hψ : DifferentiableAt ℝ ψ x)
    (hψ01 : ψ x ∈ Icc (0 : ℝ) 1) {s : Set E} (hψ1 : x ∈ s → ψ x = 1) {L : ℝ≥0}
    (hψL : LipschitzWith L ψ) :
    √(I (ψ x * f x) ^ 2 + ‖fderiv ℝ (fun x ↦ ψ x * f x) x‖ ^ 2) ≤
      √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) + (sᶜ.indicator 1 x + L) := by
  refine sqrt_sq_add_sq_le_add (gaussianIsoperimetricProfile_nonneg _) (norm_nonneg _)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) L.coe_nonneg ?_ ?_
  · by_cases hx : x ∈ s
    · simp [hψ1 hx, hx]
    · rw [Set.indicator_of_mem hx]
      exact (gaussianIsoperimetricProfile_le_one _).trans
        (le_add_of_nonneg_left (gaussianIsoperimetricProfile_nonneg _))
  · rw [fderiv_fun_mul hψ hf]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · rw [Real.norm_of_nonneg hψ01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hψ01.2
    · rw [Real.norm_of_nonneg h01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h01.2).trans
        (norm_fderiv_le_of_lipschitz ℝ hψL)

/-- One cutoff step: replacing `f` by `ψ f`, where the cutoff `ψ` is `1` on `closedBall 0 R` and
`L`-Lipschitz, costs at most `L` plus the Gaussian measure of the complement of the ball. -/
private theorem ofReal_profile_integral_cutoff_mul_le (hf : LocallyLipschitz f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {R : ℝ} (hψ1 : ∀ x ∈ closedBall (0 : E) R, ψ x = 1)
    {L : ℝ≥0} (hψL : LipschitzWith L ψ) :
    ENNReal.ofReal (I (∫ x, ψ x * f x ∂stdGaussian E)) ≤
      ∫⁻ x, ENNReal.ofReal √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E +
        (stdGaussian E (closedBall (0 : E) R)ᶜ + L) := by
  have hu01 (x : E) : ψ x * f x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hψ01 x).1 (h01 x).1, (mul_le_of_le_one_left (h01 x).1 (hψ01 x).2).trans (h01 x).2⟩
  have huc : HasCompactSupport fun x ↦ ψ x * f x := hψc.mul_right
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K fun x ↦ ψ x * f x :=
    LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ) (n := 1)).locallyLipschitz.comp
        (hψ.locallyLipschitz.prodMk hf)) huc
  have hdiff : ∀ᵐ x ∂stdGaussian E, DifferentiableAt ℝ f x := by
    have := (hf.locallyLipschitzOn (s := Set.univ)).ae_differentiableAt_of_mem (μ := volume)
      isOpen_univ
    filter_upwards [stdGaussian_absolutelyContinuous_volume.ae_le this] with x hx
    exact hx (Set.mem_univ x)
  calc ENNReal.ofReal (I (∫ x, ψ x * f x ∂stdGaussian E))
      ≤ ENNReal.ofReal (∫ x, √(I (ψ x * f x) ^ 2 + ‖fderiv ℝ (fun x ↦ ψ x * f x) x‖ ^ 2)
          ∂stdGaussian E) :=
        ENNReal.ofReal_le_ofReal (profile_integral_le_of_hasCompactSupport hK huc hu01)
    _ ≤ ∫⁻ x, ENNReal.ofReal √(I (ψ x * f x) ^ 2 + ‖fderiv ℝ (fun x ↦ ψ x * f x) x‖ ^ 2)
          ∂stdGaussian E := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Real.sqrt_nonneg _)
          (measurable_sqrt_profile_sq_add_sq hK.continuous).aestronglyMeasurable]
        exact ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ x, (ENNReal.ofReal √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) +
          ((closedBall (0 : E) R)ᶜ.indicator 1 x + (L : ℝ≥0∞))) ∂stdGaussian E := by
        refine lintegral_mono_ae ?_
        filter_upwards [hdiff] with x hx
        have h := sqrt_profile_cutoff_mul_le hx (h01 x) (hψ.differentiable one_ne_zero x) (hψ01 x)
          (hψ1 x) hψL
        have h0 : 0 ≤ (closedBall (0 : E) R)ᶜ.indicator (1 : E → ℝ) x :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (add_nonneg h0 L.coe_nonneg),
          ENNReal.ofReal_add h0 L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        congr 2
        by_cases hxR : x ∈ closedBall (0 : E) R <;> simp [hxR]
    _ = _ := by
        rw [lintegral_add_right _ (by measurability), lintegral_add_right _ measurable_const,
          lintegral_indicator_one isClosed_closedBall.measurableSet.compl]
        simp

/-- **Bobkov's inequality.** For a locally Lipschitz function `f` with values in `[0, 1]` on a
finite-dimensional inner product space with its standard Gaussian measure `γ`, the Gaussian
isoperimetric profile `I` satisfies `I(∫ f dγ) ≤ ∫ √(I(f)² + ‖Df‖²) dγ`. The right side is a lower
Lebesgue integral, which may be infinite; `Df` exists almost everywhere by Rademacher's theorem. -/
theorem _root_.LocallyLipschitz.ofReal_gaussianIsoperimetricProfile_integral_le_lintegral
    (hf : LocallyLipschitz f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E)) ≤
      ∫⁻ x, ENNReal.ofReal √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
        ∂stdGaussian E := by
  choose ψ hψ hψ01 hψ1 hψs hψL using fun n : ℕ ↦
    exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv (0 : E) (r := (n + 1 : ℝ))
      (h := (n + 1 : ℝ)) (by positivity) (t := 2) one_lt_two
  have hmem (n : ℕ) (x : E) : ψ n x ∈ Icc (0 : ℝ) 1 := hψ01 n (Set.mem_range_self x)
  have hstep (n : ℕ) := ofReal_profile_integral_cutoff_mul_le hf h01 ((hψ n).of_le (by simp))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (n + 1 + (n + 1)))
      ((hψs n).trans ball_subset_closedBall)) (hmem n) (hψ1 n) (hψL n)
  have hlim₁ : Tendsto (fun n ↦ ∫ x, ψ n x * f x ∂stdGaussian E) atTop
      (𝓝 (∫ x, f x ∂stdGaussian E)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hψ n).continuous.mul hf.continuous).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hmem n x).1 (h01 x).1)]
      exact (mul_le_of_le_one_left (h01 x).1 (hmem n x).2).trans (h01 x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      have : ‖x‖ ≤ n + 1 := (Nat.ceil_le.1 hn).trans (by linarith)
      simp [hψ1 n (mem_closedBall_zero_iff.2 this)]
  have hlim₂ : Tendsto (fun n : ℕ ↦ stdGaussian E (closedBall (0 : E) (n + 1))ᶜ +
      ((2 * (n + 1 : ℝ).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h₁ : Tendsto (fun n : ℕ ↦ stdGaussian E (closedBall (0 : E) (n + 1))ᶜ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_measure_compl_closedBall_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := stdGaussian E)) 0).comp hn
    have h₂ : Tendsto (fun n : ℕ ↦ 2 * (n + 1 : ℝ).toNNReal⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).comp
        (tendsto_real_toNNReal_atTop.comp hn)).const_mul 2
    simpa using h₁.add (ENNReal.tendsto_coe.2 h₂)
  refine le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal
    ((continuous_gaussianIsoperimetricProfile.tendsto _).comp hlim₁))
    (by simpa using hlim₂.const_add _) hstep

/-- **Bobkov's inequality for Lipschitz functions.** For a Lipschitz function with values in
`[0, 1]` the right side of Bobkov's inequality is finite, and the inequality holds for the Bochner
integral. -/
theorem _root_.LipschitzWith.gaussianIsoperimetricProfile_integral_le_integral {K : ℝ≥0}
    (hf : LipschitzWith K f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  have hint : Integrable (fun x ↦ √(I (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)) (stdGaussian E) := by
    refine Integrable.of_bound
      (measurable_sqrt_profile_sq_add_sq hf.continuous).aestronglyMeasurable
      √(gaussianPDFReal 0 1 0 ^ 2 + (K : ℝ) ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exacts [gaussianIsoperimetricProfile_nonneg _, gaussianIsoperimetricProfile_le _,
      norm_fderiv_le_of_lipschitz ℝ hf]
  have h := hf.locallyLipschitz.ofReal_gaussianIsoperimetricProfile_integral_le_lintegral h01
  rwa [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ Real.sqrt_nonneg _)] at h

end TauCeti.Probability
