/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.CentralLimitTheorem.McLeish
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Topology.Order.PartialSups

/-!
# The Billingsley–Ibragimov central limit theorem

Let `X 0, X 1, …` be a sequence of martingale differences for a filtration `ℱ`: each `X j` is
`ℱ (j + 1)`-measurable with `E[X j | ℱ j] = 0`. If the sequence is stationary and ergodic, in the
sense that the one-sided shift of `ℕ → ℝ` is ergodic for its path law, and `X 0` is square
integrable, then the normalized sums `n^{-1/2} (X 0 + ⋯ + X (n - 1))` converge in law to the
centred Gaussian law `N(0, E[(X 0)²])`
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_ergodic`). For `E[(X 0)²] = 0`
the limit is the Dirac mass at `0`.

No independence is assumed: the martingale difference property and ergodicity replace it, and
the theorem extends the central limit theorem for independent identically distributed centred
variables, which form a stationary ergodic martingale difference sequence for their natural
filtration.

## Implementation notes

The theorem is McLeish's central limit theorem
(`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`) applied to the
array `X j / √n`, `j < n`. Its hypotheses all follow from the behaviour of the averages
`Vₙ = n⁻¹ ∑_{j < n} (X j)²`, the Birkhoff averages of `x ↦ (x 0)²` along the shift of path space.

* By Birkhoff's pointwise ergodic theorem, `Vₙ → E[(X 0)²]` almost everywhere, hence in
  probability: these are the sums of squares of the array.
* Stationarity makes the `X j` identically distributed, so `E Vₙ = E[(X 0)²]`. The square of the
  row maximum `maxⱼ |X j| / √n` is at most `Vₙ`, which bounds the row maxima in `L²`.
* On the almost sure event where `Vₙ` converges, `(X n)² / n → 0`, the term of a Cesàro convergent
  sequence being sublinear, and then `maxⱼ (X j)² / n → 0` too. So the row maxima tend to `0`
  almost everywhere, hence in probability.

## References

* P. Billingsley, *The Lindeberg–Lévy theorem for martingales*, Proc. Amer. Math. Soc. 12
  (1961), 788–792.
* I. A. Ibragimov, *A central limit theorem for a class of dependent random variables*, Theory
  Probab. Appl. 8 (1963), 83–89.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 8.3.1, p. 402.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Row maxima of the normalized sequence -/

/-- If `(x j) ^ 2 ≤ B` for every `j < n`, the maximum of `|x j| / √n` over `j < n` is at most
`√(B / n)`. -/
private lemma sup_nnnorm_inv_sqrt_mul_le {x : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (hB : ∀ j < n, x j ^ 2 ≤ B) :
    (((range n).sup fun j ↦ ‖(√n)⁻¹ * x j‖₊ : ℝ≥0) : ℝ) ≤ √(B / n) := by
  have hsup : ((range n).sup fun j ↦ ‖(√n)⁻¹ * x j‖₊) ≤ (√(B / n)).toNNReal :=
    Finset.sup_le fun j hj ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hB j (mem_range.1 hj)) (Nat.cast_nonneg n)
  exact (NNReal.coe_le_coe.2 hsup).trans_eq (Real.coe_toNNReal _ (Real.sqrt_nonneg _))

/-- The square of the maximum of `|x j| / √n` over `j < n` is at most the average
`n⁻¹ ∑_{j < n} (x j) ^ 2`. -/
private lemma sq_sup_nnnorm_inv_sqrt_mul_le (x : ℕ → ℝ) (n : ℕ) :
    (((range n).sup fun j ↦ ‖(√n)⁻¹ * x j‖₊ : ℝ≥0) : ℝ) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ j ∈ range n, x j ^ 2 := by
  have h := sup_nnnorm_inv_sqrt_mul_le fun j (hj : j < n) ↦
    single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_range.2 hj)
  rw [← inv_mul_eq_div] at h
  exact (pow_le_pow_left₀ (NNReal.coe_nonneg _) h 2).trans_eq (Real.sq_sqrt (by positivity))

/-- If the averages `n⁻¹ ∑_{j < n} (x j) ^ 2` converge, the maximum of `|x j| / √n` over `j < n`
tends to `0`: the terms of a Cesàro convergent sequence, and hence their running maxima, are
`o(n)`. -/
private lemma tendsto_sup_nnnorm_inv_sqrt_mul {x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, x j ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((range n).sup fun j ↦ ‖(√n)⁻¹ * x j‖₊ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  have hterm : Tendsto (fun n : ℕ ↦ x n ^ 2 / n) atTop (𝓝 0) := by
    simpa only [smul_eq_mul, inv_mul_eq_div] using
      tendsto_inv_smul_of_cesaro (u := fun j ↦ x j ^ 2) (by simpa only [smul_eq_mul] using hx)
  have hbound := hterm.partialSups_div.sqrt
  rw [Real.sqrt_zero] at hbound
  exact squeeze_zero (fun n ↦ NNReal.coe_nonneg _) (fun n ↦ sup_nnnorm_inv_sqrt_mul_le
    fun j hj ↦ le_partialSups_of_le (fun j ↦ x j ^ 2) hj.le) hbound

/-! ### The averages of the squares -/

/-- The Birkhoff averages of `x ↦ (x 0) ^ 2` along the shift are the averages of the squares of
the first coordinates. -/
private lemma birkhoffAverage_shift_sq (n : ℕ) (x : ℕ → ℝ) :
    birkhoffAverage ℝ (shift ℝ) (fun y ↦ y 0 ^ 2) n x = (n : ℝ)⁻¹ * ∑ j ∈ range n, x j ^ 2 := by
  simp only [birkhoffAverage, birkhoffSum, shift_iterate_apply, zero_add, smul_eq_mul]

/-- For a stationary ergodic sequence with `X 0` square integrable, the averages
`n⁻¹ ∑_{j < n} (X j) ^ 2` converge almost everywhere to `E[(X 0) ^ 2]`, by Birkhoff's pointwise
ergodic theorem on path space. -/
private lemma ae_tendsto_inv_mul_sum_sq [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hL2 : MemLp (X 0) 2 μ)
    (herg : Ergodic (shift ℝ) (pathLaw μ X)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω ^ 2) atTop
      (𝓝 (∫ ω, X 0 ω ^ 2 ∂μ)) := by
  have hpath : Measurable fun ω j ↦ X j ω := Measurable.of_eval hmeas
  have hsq : Measurable fun x : ℕ → ℝ ↦ x 0 ^ 2 := (measurable_pi_apply 0).pow_const 2
  have hint : Integrable (fun x : ℕ → ℝ ↦ x 0 ^ 2) (pathLaw μ X) := by
    rw [pathLaw_def, integrable_map_measure hsq.aestronglyMeasurable hpath.aemeasurable]
    exact hL2.integrable_sq
  have : IsProbabilityMeasure (pathLaw μ X) := by
    rw [pathLaw_def]
    infer_instance
  have hlim : ∫ x, x 0 ^ 2 ∂(pathLaw μ X) = ∫ ω, X 0 ω ^ 2 ∂μ := by
    rw [pathLaw_def, integral_map hpath.aemeasurable hsq.aestronglyMeasurable]
  have h := ae_of_ae_map hpath.aemeasurable (herg.ae_tendsto_birkhoffAverage_integral hint)
  simpa only [birkhoffAverage_shift_sq, hlim] using h

/-- For identically distributed `X j` with `X 0` square integrable, the row maxima of the array
`X j / √n`, `j < n`, have second moments at most `E[(X 0) ^ 2]`. -/
private lemma lintegral_sq_sup_nnnorm_inv_sqrt_mul_le {X : ℕ → Ω → ℝ}
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hL2 : MemLp (X 0) 2 μ) (n : ℕ) :
    ∫⁻ ω, (((range n).sup fun j ↦ ‖(√n)⁻¹ * X j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤
      ENNReal.ofReal (∫ ω, X 0 ω ^ 2 ∂μ) := by
  have hL2' (j : ℕ) : MemLp (X j) 2 μ := (hid j).symm.memLp_snd hL2
  have hsq (j : ℕ) : ∫ ω, X j ω ^ 2 ∂μ = ∫ ω, X 0 ω ^ 2 ∂μ :=
    ((hid j).comp (measurable_id.pow_const 2)).integral_eq
  have hint : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω ^ 2) μ :=
    (integrable_finsetSum _ fun j _ ↦ (hL2' j).integrable_sq).const_mul _
  -- The mean of `n⁻¹ ∑_{j < n} (X j) ^ 2` is `E[(X 0) ^ 2]`, or `0` when `n = 0`.
  have hmean : ∫ ω, (n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω ^ 2 ∂μ ≤ ∫ ω, X 0 ω ^ 2 ∂μ := by
    simp only [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hL2' j).integrable_sq, hsq,
      sum_const, card_range, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using integral_nonneg fun ω ↦ sq_nonneg (X 0 ω)
    · rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω ^ 2) ∂μ :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sq_sup_nnnorm_inv_sqrt_mul_le (X · ω) n)
    _ = ENNReal.ofReal (∫ ω, (n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hmean

/-! ### The Billingsley–Ibragimov theorem -/

/-- A martingale difference sequence `X` divided by `√n` in row `n` is a martingale difference
array with rows of length `n`. -/
private lemma isMartingaleDiffArray_inv_sqrt_mul {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hadapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hint : ∀ j, Integrable (X j) μ)
    (hmds : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) :
    IsMartingaleDiffArray μ (fun _ ↦ ℱ) (fun n ↦ n) fun n j ω ↦ (√n)⁻¹ * X j ω where
  stronglyMeasurable n j _ := (hadapt j).const_mul _
  integrable n j _ := (hint j).const_mul _
  condExp_eq_zero n j _ := by
    have hsmul : (fun ω ↦ (√n)⁻¹ * X j ω) = (√n)⁻¹ • X j := funext fun ω ↦ (smul_eq_mul _ _).symm
    filter_upwards [condExp_smul (μ := μ) (√n)⁻¹ (X j) (ℱ j), hmds j] with ω h₁ h₂
    rw [hsmul, h₁, Pi.smul_apply, h₂, Pi.zero_apply, smul_zero]

/-- **The Billingsley–Ibragimov central limit theorem.** Let `X j` be `ℱ (j + 1)`-measurable with
`E[X j | ℱ j] = 0` for every `j`, and `X 0` square integrable. If the one-sided shift of `ℕ → ℝ`
is ergodic for the path law of `X` (so that `X` is stationary and ergodic), then
`n^{-1/2} ∑_{j < n} X j` converges in law to any random variable `Z` with law `N(0, E[(X 0)²])`.
For `E[(X 0)²] = 0` the limit law is the Dirac mass at `0`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_of_ergodic [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hadapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hL2 : MemLp (X 0) 2 μ)
    (hmds : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (herg : Ergodic (shift ℝ) (pathLaw μ X))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (∫ ω, X 0 ω ^ 2 ∂μ).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ j ∈ range n, X j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  have hmeas (j : ℕ) : Measurable (X j) := ((hadapt j).mono (ℱ.le _)).measurable
  have hid (j : ℕ) : IdentDistrib (X j) (X 0) μ μ :=
    identDistrib_of_measurePreserving_shift (fun i ↦ (hmeas i).aemeasurable)
      herg.toMeasurePreserving j
  have hY := isMartingaleDiffArray_inv_sqrt_mul hadapt
    (fun j ↦ ((hid j).symm.memLp_snd hL2).integrable one_le_two) hmds
  have hV := ae_tendsto_inv_mul_sum_sq hmeas hL2 herg
  -- The hypotheses of McLeish's theorem: the row maxima, bounded in `L²` and tending to `0`, and
  -- the sums of squares, which are the averages `n⁻¹ ∑_{j < n} (X j) ^ 2`.
  have hmax0 : TendstoInMeasure μ
      (fun n ω ↦ (((range n).sup fun j ↦ ‖(√n)⁻¹ * X j ω‖₊ : ℝ≥0) : ℝ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (measurable_coe_nnreal_real.comp
      (Finset.measurable_sup_apply _ fun j _ ↦
        ((hmeas j).const_mul _).nnNorm)).aestronglyMeasurable)
      (hV.mono fun ω hω ↦ tendsto_sup_nnnorm_inv_sqrt_mul hω)
  have hsum : TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range n, ((√n)⁻¹ * X j ω) ^ 2) atTop
      (fun _ ↦ (((∫ ω, X 0 ω ^ 2 ∂μ).toNNReal : ℝ≥0) : ℝ)) := by
    simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum,
      Real.coe_toNNReal _ (integral_nonneg fun ω ↦ sq_nonneg (X 0 ω))]
    exact tendstoInMeasure_of_tendsto_ae (fun n ↦ ((Finset.measurable_sum _ fun j _ ↦
      (hmeas j).pow_const 2).const_mul _).aestronglyMeasurable) hV
  simpa only [← mul_sum] using hY.tendstoInDistribution_sum_of_sum_sq
    ⟨_, lintegral_sq_sup_nnnorm_inv_sqrt_mul_le hid hL2⟩ hmax0 _ hsum hZ

end MeasureTheory

end TauCeti
