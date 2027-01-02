/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Sum
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Sum
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local square functions of tempered distributions

Let `u` be a tempered distribution on a real inner product space `E` of finite dimension `n`, and
let `ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)` for a Schwartz function `ψ` of integral zero supported in
the closed unit ball. If `‖u g‖ ≤ A r ^ (n / 2) ‖g‖₂` for all Schwartz functions `g` of integral
zero with topological support in `ball x₀ (3 r)`, then the functions `x ↦ u (ψ_j (· - x))` satisfy

`∑ j, ∫_{ball x₀ r} ‖u (ψ_j (· - x))‖ ^ 2 dx ≤ C A ^ 2 r ^ n`,

where `j` runs over any finite set of integers with `2 ^ (-j) ≤ r`, and `C` depends only on `ψ`.

* `TemperedDistribution.sum_setIntegral_norm_apply_compSubConstCLM_sq_le`: the local square
  function bound for a finite family of such kernels.
* `exists_sum_setIntegral_norm_apply_compSubConstCLM_abs_pow_finrank_smul_dilate_two_zpow_sq_le`
  in the namespace `SchwartzMap`: the bound for the `ψ_j`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. IV, §4.3 and Ch. VII, §3.
-/

public section

open ContinuousLinearMap Function MeasureTheory Metric Module
open scoped ComplexConjugate ContDiff FourierTransform NNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- For a bump function `b` centred at `x₀` and `v x = u (k (· - x))`, the Schwartz function
`h = b * conj v` is supported in `closedBall x₀ b.rOut`, `u (k ⋆ h) = ∫ b * ‖v‖ ^ 2`, and this
integral bounds `∫ ‖h‖ ^ 2` and the integral of `‖v‖ ^ 2` over `ball x₀ b.rIn`. -/
private theorem exists_apply_convolution_eq_ofReal (u : 𝓢'(E, ℂ)) (k : 𝓢(E, ℂ)) {x₀ : E}
    (b : ContDiffBump x₀) :
    ∃ (h : 𝓢(E, ℂ)) (S : ℝ), support h ⊆ closedBall x₀ b.rOut ∧
      u (SchwartzMap.convolution (lsmul ℂ ℂ) k h) = S ∧ ∫ x, ‖h x‖ ^ 2 ≤ S ∧
      ∫ x in ball x₀ b.rIn, ‖u (k.compSubConstCLM ℂ x)‖ ^ 2 ≤ S := by
  obtain ⟨v, hv⟩ : ∃ v : E → ℂ, ∀ x, u (k.compSubConstCLM ℂ x) = v x := ⟨_, fun _ ↦ rfl⟩
  have hvc : ContDiff ℝ ∞ v := by
    have hvk : v = schwartzConvolution u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv k) := by
      ext x
      rw [schwartzConvolution_apply, ← hv]
      exact congrArg u (by ext z; simp)
    rw [hvk]
    exact contDiff_schwartzConvolution _ _
  obtain ⟨h, hh⟩ : ∃ h : 𝓢(E, ℂ), ∀ x, h x = b x * conj (v x) :=
    ⟨SchwartzMap.conjCLM (HasCompactSupport.toSchwartzMap (f := fun x ↦ b x • v x)
      b.hasCompactSupport.smul_right (b.contDiff.smul hvc)), fun x ↦ by simp⟩
  have hD : Integrable fun x ↦ b x * ‖v x‖ ^ 2 :=
    (b.continuous.mul (hvc.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right
  simp only [hv]
  refine ⟨h, ∫ x, b x * ‖v x‖ ^ 2, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · refine ball_subset_closedBall ?_
    rw [← b.support_eq]
    exact fun h₀ ↦ hx (by rw [hh, h₀, Complex.ofReal_zero, zero_mul])
  · rw [apply_convolution_eq_integral_smul, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hv, hh, smul_eq_mul, mul_assoc, Complex.conj_mul', Complex.ofReal_mul,
      Complex.ofReal_pow]
  · refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hD (.of_forall fun x ↦ ?_)
    simp only [hh, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one b.nonneg b.le_one two_ne_zero) (sq_nonneg _)
  · refine (setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_).trans_le
      (setIntegral_le_integral hD (.of_forall fun x ↦ mul_nonneg b.nonneg (sq_nonneg _)))
    simp only [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

/-- **The local square function bound.** Let `k i`, `i ∈ s`, be Schwartz functions of integral zero,
supported in `closedBall 0 ρ`, with `∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C` for every `ξ`, and let
`r + ρ < R`. If the tempered distribution `u` satisfies `‖u g‖ ≤ M ‖g‖₂` for all Schwartz functions
`g` of integral zero with topological support in `ball x₀ R`, then
`∑ i ∈ s, ∫_{ball x₀ r} ‖u (k i (· - x))‖ ^ 2 dx ≤ C M ^ 2`. -/
theorem sum_setIntegral_norm_apply_compSubConstCLM_sq_le (u : 𝓢'(E, ℂ)) {ι : Type*} {s : Finset ι}
    {k : ι → 𝓢(E, ℂ)} {C M : ℝ} {x₀ : E} {r ρ R : ℝ}
    (hk : ∀ ξ, ∑ i ∈ s, ‖𝓕 (k i) ξ‖ ^ 2 ≤ C) (hk₀ : ∀ i ∈ s, ∫ x, k i x = 0)
    (hks : ∀ i ∈ s, support (k i) ⊆ closedBall 0 ρ) (hR : r + ρ < R)
    (hu : ∀ g : 𝓢(E, ℂ), tsupport g ⊆ ball x₀ R → ∫ x, g x = 0 →
      ‖u g‖ ≤ M * (eLpNorm g 2).toReal) :
    ∑ i ∈ s, ∫ x in ball x₀ r, ‖u ((k i).compSubConstCLM ℂ x)‖ ^ 2 ≤ C * M ^ 2 := by
  have hC : 0 ≤ C := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hk 0)
  obtain hr | hr := le_or_gt r 0
  · simp only [ball_eq_empty.2 hr, setIntegral_empty, Finset.sum_const_zero]
    positivity
  obtain ⟨b, rfl, hb⟩ : ∃ b : ContDiffBump x₀, b.rIn = r ∧ ρ + b.rOut < R :=
    ⟨⟨r, (r + (R - ρ)) / 2, hr, by linarith⟩, rfl, by dsimp only; linarith⟩
  choose h S hhs huS hhS hSk using fun i ↦ exists_apply_convolution_eq_ofReal u (k i) b
  -- Test `u` on `g = ∑ i ∈ s, k i ⋆ h i`.
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ i ∈ s, SchwartzMap.convolution (lsmul ℂ ℂ) (k i) (h i) := ⟨_, rfl⟩
  have hgs : tsupport g ⊆ ball x₀ R := by
    rw [hg]
    exact (SchwartzMap.tsupport_sum_convolution_subset hks fun i _ ↦ hhs i).trans
      (closedBall_subset_ball hb)
  have hg₀ : ∫ x, g x = 0 := by
    simp only [hg, sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ SchwartzMap.integrable _]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [SchwartzMap.convolution_apply]
    rw [integral_convolution _ (k i).integrable (h i).integrable, hk₀ i hi]
    simp
  have hgn : (eLpNorm g 2).toReal ^ 2 ≤ C * ∑ i ∈ s, S i := by
    rw [← SchwartzMap.norm_toLp,
      Lp.norm_sq_eq_integral_of_ae_eq (g.coeFn_toLp two_ne_zero volume), hg]
    exact (SchwartzMap.integral_norm_sum_convolution_sq_le hk h).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hhS i) hC)
  have huT : u g = (∑ i ∈ s, S i : ℝ) := by
    rw [hg, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ huS i
  have hSM := hu g hgs hg₀
  rw [huT, Complex.norm_real] at hSM
  -- So the sum `T` of the `S i` satisfies `T ≤ M ‖g‖₂` and `‖g‖₂² ≤ C T`.
  refine (Finset.sum_le_sum fun i _ ↦ hSk i).trans ?_
  by_contra! hlt
  have hpos : 0 < ∑ i ∈ s, S i := (by positivity : 0 ≤ C * M ^ 2).trans_lt hlt
  rw [Real.norm_of_nonneg hpos.le] at hSM
  nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_left hgn (sq_nonneg M),
    pow_le_pow_left₀ hpos.le hSM 2]

end TemperedDistribution

namespace SchwartzMap

/-- **The local square function bound for dyadic dilates.** Let `ψ` be a Schwartz function on a
space `E` of dimension `n`, of integral zero and supported in the closed unit ball, and let
`ψ_j x = |(2 ^ j) ^ n| ψ (2 ^ j x)`. There is a constant `C`, depending only on `ψ`, such that for
every tempered distribution `u` with `‖u g‖ ≤ A √r ^ n ‖g‖₂` for all Schwartz functions `g` of
integral zero with topological support in `ball x₀ (3 r)`, `r > 0`,
`∑ j ∈ s, ∫_{ball x₀ r} ‖u (ψ_j (· - x))‖ ^ 2 dx ≤ C A ^ 2 r ^ n` for every finite set `s` of
integers `j` with `2 ^ (-j) ≤ r`. -/
theorem exists_sum_setIntegral_norm_apply_compSubConstCLM_abs_pow_finrank_smul_dilate_two_zpow_sq_le
    (ψ : 𝓢(E, ℂ)) (hψs : support ψ ⊆ closedBall 0 1) (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {u : 𝓢'(E, ℂ)} {A : ℝ} {x₀ : E} {r : ℝ}, 0 < r →
      (∀ g : 𝓢(E, ℂ), tsupport g ⊆ ball x₀ (3 * r) → ∫ x, g x = 0 →
        ‖u g‖ ≤ A * √r ^ finrank ℝ E * (eLpNorm g 2).toReal) →
      ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫ x in ball x₀ r, ‖u ((|((2 : ℝ) ^ j) ^ finrank ℝ E| •
          ψ.dilate (zpow_ne_zero j two_ne_zero)).compSubConstCLM ℂ x)‖ ^ 2 ≤
            C * A ^ 2 * r ^ finrank ℝ E := by
  obtain ⟨C, hC⟩ := (𝓕 ψ).exists_forall_sum_norm_two_zpow_smul_sq_le
    (by rw [fourier_coe, Real.fourier_apply_zero, hψ])
  refine ⟨C.toNNReal, fun {u A x₀ r} hr hu s hs ↦ ?_⟩
  refine (TemperedDistribution.sum_setIntegral_norm_apply_compSubConstCLM_sq_le u (C := C) (ρ := r)
    (fun ξ ↦ ?_) (fun j _ ↦ ?_) (fun j hj x hx ↦ ?_) (by linarith) hu).trans ?_
  · simp only [fourier_abs_pow_finrank_smul_dilate_apply]
    simpa using hC ξ (s.map (Equiv.neg ℤ).toEmbedding)
  · rw [integral_abs_pow_finrank_smul_dilate, hψ]
  · have h₁ : (2 : ℝ) ^ j • x ∈ closedBall (0 : E) 1 := hψs fun h₀ ↦ hx (by simp [h₀])
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at h₁
    refine mem_closedBall_zero_iff.2 (le_trans ?_ (hs j hj))
    rwa [zpow_neg, ← one_div, le_div_iff₀' (by positivity)]
  · rw [mul_pow, ← pow_mul, mul_comm (finrank ℝ E), pow_mul, Real.sq_sqrt hr.le, ← mul_assoc]
    gcongr
    exact Real.le_coe_toNNReal C

end SchwartzMap
