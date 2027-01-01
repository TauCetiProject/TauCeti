/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.StrongLaw

/-!
# Convergence in probability on finite product spaces

For independent observations with a common law, sample means of an integrable Banach-valued
statistic converge in probability to its Bochner integral. For centered square-integrable
Hilbert-valued observations, the sums divided by the square root of the sample size are bounded
in probability. We also obtain limits for sums and sums of squares when `√n W n → g` in `L²(P)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- **The weak law of large numbers for samples of size `n`.** If the Banach-valued statistic
`s` is integrable for the probability measure `P`, then the sample means `n⁻¹ ∑ᵢ s(xᵢ)` over `n`
independent observations from `P` converge in probability to `∫ s dP`. -/
theorem _root_.MeasureTheory.Integrable.tendstoInProbability_inv_smul_sum_pi
    {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {s : X → G} (hs : Integrable s P) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  borelize G
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    Probability.tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ ↦ P) (ι := fun n ↦ Fin n) (f := fun _ ↦ Fin.val)
      (F := fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) (fun _ ↦ Fin.val_injective)
      (fun _ ↦ HasLaw.id) (fun n ↦ ?_) ?_ hε
  · simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
      ((memLp_one_iff_integrable.2 hs).finiteMean_pi (ι := Fin n)).aestronglyMeasurable.aemeasurable
  · filter_upwards [Probability.strong_law_ae_infinitePi P hs] with ω hω
    simpa only [Fin.sum_univ_eq_sum_range fun i ↦ s (ω i)] using hω

/-- **Normalized sums are bounded in probability.** If the statistic `s` is square integrable for
the probability measure `P`, with values in a Hilbert space and `∫ s dP = 0`, then the sums
`n^{-1/2} ∑ᵢ s(xᵢ)` over `n` independent observations from `P` are bounded in probability. -/
theorem _root_.MeasureTheory.MemLp.isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi
    {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {s : X → F} (hs : MemLp s 2 P)
    (hs0 : ∫ x, s x ∂P = 0) :
    IsBoundedInProbabilityAlong (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, s (x i)) atTop := by
  borelize F
  refine isBoundedInProbabilityAlong_of_eLpNorm_le (p := 1)
    (C := ENNReal.ofReal √(∫ x, ‖s x‖ ^ 2 ∂P)) one_ne_zero ENNReal.one_ne_top
    ENNReal.ofReal_ne_top ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hmem (i : Fin n) : MemLp (fun x : Fin n → X ↦ s (x i)) 2 (Measure.pi fun _ ↦ P) :=
    hs.comp_measurePreserving (hmp i)
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → X) ↦ s (x i)) (Measure.pi fun _ ↦ P) :=
    iIndepFun_pi (X := fun _ ↦ s) fun _ ↦ hs.aestronglyMeasurable.aemeasurable
  have hsum := integral_norm_sum_le_of_pairwise_indepFun (s := Finset.univ)
    (v := ∫ x, ‖s x‖ ^ 2 ∂P) (fun i _ ↦ hmem i)
    (fun i _ ↦ by rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) hs.aestronglyMeasurable, hs0])
    (fun i _ j _ hij ↦ hind.indepFun hij)
    (fun i _ ↦ (integral_comp_eval (μ := fun _ : Fin n ↦ P) (f := fun y ↦ ‖s y‖ ^ 2)
      (hs.aestronglyMeasurable.norm.pow 2)).le)
  have hint : Integrable (fun x : Fin n → X ↦ (√n)⁻¹ • ∑ i, s (x i)) (Measure.pi fun _ ↦ P) :=
    (integrable_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two).smul _
  rw [hint.eLpNorm_one_eq_ofReal_integral_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg hn'.le]
  rw [integral_const_mul, inv_mul_le_iff₀ hn', ← Real.sqrt_mul (Nat.cast_nonneg n)]
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

end TauCeti

open TauCeti

namespace MeasureTheory.MemLp

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {W : ℕ → X → ℝ} {g : X → ℝ}

omit [IsProbabilityMeasure P] in
/-- Eventually `√n W n - g`, hence `W n`, is square integrable. -/
theorem eventually_memLp_of_tendsto_eLpNorm_sqrt_mul (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (W n) 2 P := by
  filter_upwards [hlim.eventually_lt_const ENNReal.zero_lt_top, eventually_gt_atTop 0] with n hn h0
  have hn' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 h0)).ne'
  have h := (((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn).add hg).const_mul (√(n : ℝ))⁻¹
  refine h.ae_eq (.of_forall fun x ↦ ?_)
  simp [inv_mul_cancel_left₀ hn']

/-- The function `g` has mean zero: `∫ g` is the limit of `√n ∫ W n = n^{-1/2} (n ∫ W n)`. -/
private theorem integral_eq_zero_of_tendsto {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) : ∫ x, g x ∂P = 0 := by
  have hW : ∀ᶠ n : ℕ in atTop, Integrable (fun x ↦ √n * W n x) P :=
    (hg.eventually_memLp_of_tendsto_eLpNorm_sqrt_mul hlim).mono fun n hn ↦
      (hn.integrable one_le_two).const_mul _
  have hL1 : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h0 := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul hmean
  rw [zero_mul] at h0
  refine tendsto_nhds_unique (tendsto_integral_of_L1' g hW hL1)
    (h0.congr fun n ↦ ?_)
  rw [integral_const_mul, ← mul_assoc]
  simp [← div_eq_inv_mul]

/-- If `√n W n → g` in `L²(P)` and `n ∫ W n dP → c`, then
`∑ i, W n (x i) = n^{-1/2} ∑ i, g (x i) + c + o_P(1)`. -/
theorem tendstoInProbability_sum_sub {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, W n (x i) - (√n)⁻¹ * ∑ i, g (x i)) atTop c := by
  have hg0 := integral_eq_zero_of_tendsto hg hlim hmean
  refine .of_tendsto_center hmean fun ε hε ↦ ?_
  have hb : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P ^ 2 /
      ENNReal.ofReal ε ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const (ENNReal.Tendsto.pow (n := 2) hlim)
      (b := ENNReal.ofReal ε ^ 2) (.inr (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hε).ne'))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hg.eventually_memLp_of_tendsto_eLpNorm_sqrt_mul hlim,
    eventually_gt_atTop 0] with n hW h0
  have hn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 h0)
  have hint : ∫ x, (W n x - (√n)⁻¹ * g x) ∂P = ∫ x, W n x ∂P := by
    rw [integral_sub (hW.integrable one_le_two) ((hg.integrable one_le_two).const_mul _),
      integral_const_mul, hg0, mul_zero, sub_zero]
  have h := measure_pi_le_abs_sum_sub_integral_le (ι := Fin n) (ν := P)
    (fun x ↦ W n x - (√n)⁻¹ * g x) hε
  have hnorm : (n : ℝ≥0∞) * eLpNorm (fun x ↦ W n x - (√n)⁻¹ * g x) 2 P ^ 2 =
      eLpNorm ((fun x ↦ √n * W n x) - g) 2 P ^ 2 := by
    have : ((fun x ↦ √n * W n x) - g) = √(n : ℝ) • fun x ↦ W n x - (√n)⁻¹ * g x := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [this, eLpNorm_const_smul, mul_pow, Real.eNorm_of_nonneg hn.le,
      ← ENNReal.ofReal_pow hn.le, Real.sq_sqrt n.cast_nonneg, ENNReal.ofReal_natCast]
  rw [hint, Fintype.card_fin, hnorm] at h
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x ↦ ?_)) h
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The quadratic part of the expansion: `∑ i, W n (x i) ^ 2 → ∫ g ^ 2` in probability. -/
theorem tendstoInProbability_sum_sq (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, W n (x i) ^ 2) atTop (∫ x, g x ^ 2 ∂P) := by
  have hsq := tendsto_eLpNorm_norm_sq_sub hg hlim
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hdiff : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, (W n (x i) ^ 2 - (n : ℝ)⁻¹ * g (x i) ^ 2)) atTop (0 : ℝ) := by
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
    have hb := ENNReal.Tendsto.div_const hsq
      (b := ENNReal.ofReal ε) (.inr (ENNReal.ofReal_pos.2 hε).ne')
    rw [ENNReal.zero_div] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n h0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    have h := measure_pi_le_norm_sum_le_eLpNorm_one (ι := Fin n) (ν := P)
      (fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2) hε
    have hnorm : (n : ℝ≥0∞) * eLpNorm (fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2) 1 P =
        eLpNorm (fun x ↦ (√n * W n x) ^ 2 - g x ^ 2) 1 P := by
      have : (fun x ↦ (√n * W n x) ^ 2 - g x ^ 2) =
          (n : ℝ) • fun x ↦ W n x ^ 2 - (n : ℝ)⁻¹ * g x ^ 2 := by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt n.cast_nonneg]
        field_simp
      rw [this, eLpNorm_const_smul, Real.eNorm_of_nonneg n.cast_nonneg, ENNReal.ofReal_natCast]
    rw [Fintype.card_fin, hnorm] at h
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using h
  have h := hdiff.add hg.integrable_sq.tendstoInProbability_inv_smul_sum_pi
  simp only [smul_eq_mul] at h
  rw [zero_add] at h
  refine h.of_dist_le (.of_forall fun n ↦ .of_forall fun x ↦ le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, sub_add_cancel]

end MeasureTheory.MemLp
