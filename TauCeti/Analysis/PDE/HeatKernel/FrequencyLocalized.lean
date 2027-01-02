/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.HeatKernel.TemperedDistribution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Data.Int.Interval

/-!
# The heat flow of frequency-localized functions

On a finite-dimensional real inner product space `E` of dimension `n`, the heat semigroup
`e^{tΔ}` is the Fourier multiplier with symbol `exp(-4π² t ‖ξ‖²)`. On a function whose Fourier
transform lives in the annulus `ν r ≤ ‖ξ‖ ≤ ν R`, `r > 0`, this symbol is at most
`exp(-4π² r² ν² t)`, and the heat flow decays exponentially in `ν² t` in every `Lᵖ` norm:

`‖e^{tΔ} f‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`,

for every `1 ≤ p ≤ ∞`, with `C` depending only on `r`, `R` and `E`. This is the heat estimate
for the dyadic blocks of a frequency decomposition: for `j ≥ 1` the block `Δⱼ f` has frequencies of
size `2^j`, so `‖e^{tΔ} Δⱼ f‖_p ≤ C exp(-c 4^j t) ‖Δⱼ f‖_p`. Only the support of the symbol of the
block matters, so the estimate holds for the blocks of every smooth cutoff function `χ` equal to
`1` near the origin and to `0` far away, with a constant depending on `χ` only through the two
radii, and for the high-frequency blocks of every smooth dyadic family. It is how the heat semigroup
gains regularity on Besov and Hölder–Zygmund spaces,
`‖e^{tΔ} f‖_{𝒞^{s + 2σ}} ≤ C t^{-σ} ‖f‖_{𝒞^s}` for `σ ≥ 0` and `0 < t ≤ 1`.

The proof writes `e^{tΔ} f` as the convolution of `f` with the kernel `𝓕⁻ σ`, where
`σ ξ = χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)` and `χ` is a smooth cutoff equal to `1` near the annulus
`r ≤ ‖ξ‖ ≤ R` and vanishing near the origin. The derivatives of `σ` of every order are
`O(ν^{-k} exp(-π² r² ν² t / 4))`: on the support of `χ (ν⁻¹ ·)`, each derivative of the Gaussian
costs a factor `√t (1 + √t ‖ξ‖)`, which the remaining Gaussian factor absorbs. The weighted
Plancherel bound for kernels of band-limited symbols then gives
`∫ ‖𝓕⁻ σ‖ ≤ C exp(-π² r² ν² t / 4)`, and Young's inequality finishes the estimate.

On a function whose Fourier transform lives in a ball, the heat flow instead tends to the
identity as `t → 0`, uniformly over all such functions and in every `Lᵖ` norm, `p = ∞` included:
`‖e^{tΔ} f - f‖_p ≤ c(t) ‖f‖_p` with `c(t) → 0`. There `e^{tΔ} - 1` is the multiplier by the
Schwartz symbol `χ (exp(-4π² t ‖ξ‖²) - 1)`, for a cutoff `χ` equal to `1` near the ball, and its
kernel is `e^{tΔ} κ - κ` with `κ = 𝓕⁻ χ`, which tends to `0` in `L¹` by the strong continuity of
the heat semigroup on `L¹`. This is the strong continuity of the heat semigroup on each
Littlewood–Paley block, from which it follows on the Besov spaces `B^s_{p,q}`, `q < ∞`.

## Main declarations

* `TauCeti.cutoffHeatSymbol`: the frequency-localized heat multiplier `χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)`
  as a Schwartz function.
* `TauCeti.exists_integral_norm_fourierInv_mul_exp_le`: the `L¹` norm of the kernel of the
  frequency-localized heat multiplier `χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)` is
  `O(exp(-π² r² ν² t))` when `χ` vanishes on the ball of radius `r`.
* `TauCeti.exists_heatSemigroup_eq_and_norm_le_of_isVanishingOn_fourier`: the heat flow of
  `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, with Fourier transform in the annulus `ν r ≤ ‖ξ‖ ≤ ν R` decays like
  `exp(-π² r² ν² t / 4)` in `Lᵖ`.
* `TauCeti.exists_norm_heatSemigroup_le_of_isVanishingOn_fourier`: the same for the heat semigroup
  `TauCeti.heatSemigroup` on `Lᵖ`, `p < ∞`.
* `TauCeti.exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le`: the decay of `e^{tΔ} m(D) u`
  for every symbol `m` of temperate growth supported in the annulus.
* `TauCeti.exists_heatSemigroup_fourierMultiplierCLM_comp_inv_smul_sub_comp_inv_smul_eq_and_norm_le`
  and `TauCeti.exists_heatSemigroup_fourierMultiplierCLM_telescope_succ_eq_and_norm_le`: the heat
  estimate for the homogeneous and the inhomogeneous dyadic blocks of an arbitrary smooth cutoff
  function.
* `TauCeti.IsDyadicFamily.exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le`: the heat
  estimate `‖e^{tΔ} ψⱼ(D) u‖_p ≤ C exp(-c (4^j - K) t) ‖ψⱼ(D) u‖_p` for the blocks of any smooth
  dyadic family.
* `TauCeti.exists_heatSemigroup_littlewoodPaleyBlock_succ_eq_and_norm_le`: the same estimate for
  the Littlewood–Paley blocks `Δⱼ u`, `j ≥ 1`, of a bump function.
* `TauCeti.exists_heatSemigroup_homogeneousLittlewoodPaleyBlock_eq_and_norm_le`: the same
  estimate `‖e^{tΔ} Pⱼ u‖_p ≤ C exp(-c 4^j t) ‖Pⱼ u‖_p` for its homogeneous blocks `Pⱼ`,
  `j ∈ ℤ`, with constants independent of `j`.
* `TemperedDistribution.littlewoodPaleyBlock_heatSemigroup_comm`: `Δⱼ e^{tΔ} = e^{tΔ} Δⱼ`.
* `TauCeti.exists_heatSemigroup_sub_eq_and_norm_le_of_isVanishingOn_fourier`: the heat flow of a
  function band-limited to a ball tends to the function in `Lᵖ`, `1 ≤ p ≤ ∞`, uniformly.
* `TemperedDistribution.exists_littlewoodPaleyBlock_heatSemigroup_eq_and_norm_le`: the heat
  estimate `‖Δⱼ e^{tΔ} u‖_p ≤ C exp(-c (4^j - 1) t) ‖Δⱼ u‖_p` for every block, `j = 0` included.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_heatSemigroup_comm`,
  `TemperedDistribution.rieszDerivBlock_heatSemigroup_comm`: the homogeneous blocks `Pⱼ` and their
  Riesz derivatives `|D|^s Pⱼ` commute with `e^{tΔ}`, which therefore preserves the distributions
  vanishing at low frequencies
  (`TemperedDistribution.heatSemigroup_mem_vanishingAtLowFrequencies`).
* `TemperedDistribution.exists_rieszDerivBlock_heatSemigroup_eq_and_norm_le`: the smoothing estimate
  `‖|D|^r Pⱼ e^{tΔ} f‖_p ≤ C 2^{rj} exp (-c 4^j t) ‖f‖_p` for every `j ∈ ℤ` and `1 ≤ p ≤ ∞`.
* `TauCeti.exists_four_pow_rpow_mul_exp_neg_le`: `(4^j)^σ exp (-c (4^j - 1) t)` is at most a
  constant times `max 1 (t^{-σ})`, uniformly in `j` and `t > 0`, and
  `TauCeti.exists_two_rpow_mul_exp_neg_le`, its form `2^{js'} exp (-c (4^j - 1) t) ≤
  A max 1 (t^{-σ}) 2^{js}` for `s' ≤ s + 2σ`, on the weights of Besov norms.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Module Real Set Function FourierTransform SchwartzMap ContinuousLinearMap
open scoped ContDiff SchwartzMap LineDeriv NNReal ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The kernel of the frequency-localized heat multiplier -/

section Kernel

variable {χ : E → ℝ} {r : ℝ}

/-- **Derivative bounds for the heat multiplier cut off away from the origin, at unit scale.**
If `χ` is smooth, compactly supported and vanishes on the ball of radius `r > 0`, every
derivative of `χ η exp(-4π² τ ‖η‖²)` is `O(exp(-π² r² τ))`, uniformly in `τ ≥ 0`. -/
private theorem exists_norm_iteratedFDeriv_mul_exp_le (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hr : 0 < r) (hχr : ∀ ξ, ‖ξ‖ < r → χ ξ = 0) (k : ℕ) :
    ∃ A, ∀ τ, 0 ≤ τ → ∀ η : E,
      ‖iteratedFDeriv ℝ k (fun η ↦ χ η * rexp (-(4 * π ^ 2 * τ * ‖η‖ ^ 2))) η‖ ≤
        A * rexp (-(π ^ 2 * r ^ 2 * τ)) := by
  choose M hM using fun i ↦ ((hχ.continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hχc.iteratedFDeriv i))
  choose G hG using exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le (E := E)
  -- `√τ ^ j exp(-π² r² τ)` is bounded, by `TauCeti.one_add_pow_mul_exp_neg_mul_sq_le` at `√τ`.
  set B : ℕ → ℝ := fun j ↦ j.factorial / (π ^ 2 * r ^ 2 / 2) ^ j * rexp (π ^ 2 * r ^ 2)
  have hB (j : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) : √τ ^ j * rexp (-(π ^ 2 * r ^ 2 * τ)) ≤ B j := by
    have h := one_add_pow_mul_exp_neg_mul_sq_le (by positivity : 0 < π ^ 2 * r ^ 2) j (r := √τ)
    rw [sq_sqrt hτ, neg_mul] at h
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg τ)
      (le_add_of_nonneg_left zero_le_one) j) (exp_pos _).le).trans h
  have hM0 (i : ℕ) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  have hG0 (j : ℕ) : 0 ≤ G j := by
    have h := (norm_nonneg _).trans (hG j 1 zero_le_one 0)
    simpa [(exp_pos _).ne', sqrt_one] using h
  have hB0 (j : ℕ) : 0 ≤ B j := by positivity
  set D : ℕ → ℝ := fun i ↦ k.choose i * M i * (G (k - i) * (2 * π) ^ (k - i) * B (k - i))
  have hD0 (i : ℕ) : 0 ≤ D i := mul_nonneg (mul_nonneg (by positivity) (hM0 i))
    (mul_nonneg (mul_nonneg (hG0 _) (by positivity)) (hB0 _))
  refine ⟨∑ i ∈ Finset.range (k + 1), D i, fun τ hτ η ↦ ?_⟩
  have hg : ContDiff ℝ ∞ fun η : E ↦ rexp (-(4 * π ^ 2 * τ * ‖η‖ ^ 2)) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).neg.exp
  refine (norm_iteratedFDeriv_mul_le hχ hg η (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases lt_or_ge ‖η‖ r with hη | hη
  · -- `χ` vanishes near `η`, hence so do its derivatives.
    have h0 : χ =ᶠ[𝓝 η] 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hη) hχr
    rw [(h0.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero, zero_mul]
    exact mul_nonneg (hD0 i) (exp_pos _).le
  -- On `‖η‖ ≥ r` the Gaussian factor is at most `exp(-π² r² τ)²`, and one of the two factors
  -- absorbs the power `√τ ^ (k - i)` produced by the derivatives of the Gaussian.
  have hsq : √(4 * π ^ 2 * τ) = 2 * π * √τ := by
    rw [sqrt_mul (by positivity), sqrt_mul' _ (by positivity), sqrt_sq pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have hexp : rexp (-(4 * π ^ 2 * τ * ‖η‖ ^ 2) / 2) ≤
      rexp (-(π ^ 2 * r ^ 2 * τ)) * rexp (-(π ^ 2 * r ^ 2 * τ)) := by
    rw [← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hη 2)
      (by positivity : 0 ≤ π ^ 2 * τ)
    linarith
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ η‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun η ↦ rexp (-(4 * π ^ 2 * τ * ‖η‖ ^ 2))) η‖
      ≤ k.choose i * M i * (G (k - i) * (2 * π * √τ) ^ (k - i) *
          (rexp (-(π ^ 2 * r ^ 2 * τ)) * rexp (-(π ^ 2 * r ^ 2 * τ)))) := by
        have h₂ := (hG (k - i) (4 * π ^ 2 * τ) (by positivity) η).trans
          (mul_le_mul_of_nonneg_left hexp (mul_nonneg (hG0 _) (by positivity)))
        rw [hsq] at h₂
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM i η) (by positivity)) h₂
          (norm_nonneg _) (mul_nonneg (by positivity) (hM0 i))
    _ = k.choose i * M i * (G (k - i) * (2 * π) ^ (k - i) *
          (√τ ^ (k - i) * rexp (-(π ^ 2 * r ^ 2 * τ)))) * rexp (-(π ^ 2 * r ^ 2 * τ)) := by
        ring
    _ ≤ D i * rexp (-(π ^ 2 * r ^ 2 * τ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hB _ τ hτ) (mul_nonneg (hG0 _) (by positivity))) (mul_nonneg (by positivity) (hM0 i)))
          (exp_pos _).le

/-- The frequency-localized heat multiplier `χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)` is the unit-scale one at
time `ν² t`, evaluated at `ν⁻¹ ξ`. -/
private theorem mul_exp_eq_comp_smul {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    (fun ξ : E ↦ χ (ν⁻¹ • ξ) * rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2))) =
      fun ξ ↦ (fun η ↦ χ η * rexp (-(4 * π ^ 2 * (ν ^ 2 * t) * ‖η‖ ^ 2))) (ν⁻¹ • ξ) := by
  funext ξ
  simp only [norm_smul, norm_inv, norm_of_nonneg hν.le, mul_pow, inv_pow]
  congr 3
  field_simp

/-- The frequency-localized heat multiplier `χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)`, for a smooth compactly
supported cutoff `χ`, as a Schwartz function with complex values. -/
def cutoffHeatSymbol (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {ν : ℝ}
    (hν : ν ≠ 0) (t : ℝ) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E ↦ ((χ (ν⁻¹ • ξ) * rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ))
    (((hχc.comp_smul (inv_ne_zero hν)).mul_right).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp ((hχ.comp (contDiff_const_smul _)).mul
      (contDiff_const.mul (contDiff_norm_sq ℝ)).neg.exp))

/-- The values of `cutoffHeatSymbol`. -/
@[simp]
theorem cutoffHeatSymbol_apply (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) (ξ : E) :
    cutoffHeatSymbol hχ hχc hν t ξ = ((χ (ν⁻¹ • ξ) * rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ _

/-- The derivatives of `cutoffHeatSymbol` are `ν⁻ᵏ` times those of the unit-scale symbol at time
`ν² t`, evaluated at `ν⁻¹ ξ`. -/
private theorem norm_iteratedFDeriv_cutoffHeatSymbol (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {ν : ℝ} (hν : 0 < ν) (t : ℝ) (k : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ k (cutoffHeatSymbol hχ hχc hν.ne' t : E → ℂ) ξ‖ = ν⁻¹ ^ k *
      ‖iteratedFDeriv ℝ k (fun η ↦ χ η * rexp (-(4 * π ^ 2 * (ν ^ 2 * t) * ‖η‖ ^ 2)))
        (ν⁻¹ • ξ)‖ := by
  set s₁ : E → ℝ := fun η ↦ χ η * rexp (-(4 * π ^ 2 * (ν ^ 2 * t) * ‖η‖ ^ 2))
  have hs₁ : ContDiff ℝ ∞ s₁ := hχ.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).neg.exp
  have hσ : (cutoffHeatSymbol hχ hχc hν.ne' t : E → ℂ) =
      Complex.ofRealLI ∘ fun ξ ↦ s₁ (ν⁻¹ • ξ) := by
    funext ξ
    rw [cutoffHeatSymbol_apply, comp_apply, Complex.ofRealLI_apply,
      congrFun (mul_exp_eq_comp_smul hν t) ξ]
  have hc : ContDiff ℝ ∞ fun ξ : E ↦ s₁ (ν⁻¹ • ξ) := hs₁.comp (contDiff_const_smul _)
  rw [hσ, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc.contDiffAt
    (by exact_mod_cast le_top),
    iteratedFDeriv_comp_const_smul _ (hs₁.of_le (by exact_mod_cast le_top))]
  beta_reduce
  rw [norm_smul, norm_pow, norm_inv, norm_of_nonneg hν.le]

/-- If `χ` vanishes outside `closedBall 0 R₀`, then `cutoffHeatSymbol` vanishes outside
`closedBall 0 (ν R₀)`. -/
private theorem support_cutoffHeatSymbol_subset (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {R₀ : ℝ} (hR₀ : tsupport χ ⊆ closedBall 0 R₀) {ν : ℝ}
    (hν : 0 < ν) (t : ℝ) :
    support (cutoffHeatSymbol hχ hχc hν.ne' t) ⊆ closedBall (0 : E) (ν * R₀) := by
  intro ξ hξ
  have hχξ : χ (ν⁻¹ • ξ) ≠ 0 := fun h ↦ hξ (by simp [cutoffHeatSymbol_apply, h])
  have := hR₀ (subset_tsupport _ hχξ)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_of_nonneg hν.le,
    inv_mul_le_iff₀ hν] at this
  exact mem_closedBall_zero_iff.2 this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The kernel of the frequency-localized heat multiplier.** Let `χ` be smooth and compactly
supported, vanishing on the ball of radius `r > 0`. There is a constant `C`, depending only on
`χ`, `r` and `E`, such that for every frequency scale `ν > 0` and time `t ≥ 0` the inverse
Fourier transform of the symbol `σ ξ = χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)` satisfies

`∫ ‖𝓕⁻ σ x‖ dx ≤ C exp(-π² r² ν² t)`. -/
theorem exists_integral_norm_fourierInv_mul_exp_le (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hr : 0 < r) (hχr : ∀ ξ, ‖ξ‖ < r → χ ξ = 0) :
    ∃ C, ∀ ν, 0 < ν → ∀ t, 0 ≤ t →
      ∫ x, ‖𝓕⁻ (fun ξ : E ↦ ((χ (ν⁻¹ • ξ) * rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) x‖ ≤
        C * rexp (-(π ^ 2 * r ^ 2 * (ν ^ 2 * t))) := by
  set N : ℕ := finrank ℝ E + 1
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C₁, -, hC⟩ := SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ)
    b (by omega : finrank ℝ E < 2 * N)
  obtain ⟨A₀, hA₀⟩ := exists_norm_iteratedFDeriv_mul_exp_le hχ hχc hr hχr 0
  obtain ⟨A₁, hA₁⟩ := exists_norm_iteratedFDeriv_mul_exp_le hχ hχc hr hχr N
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  set A : ℝ := max A₀ (A₁ * R ^ N)
  refine ⟨C₁ * A, fun ν hν t ht ↦ ?_⟩
  set e : ℝ := rexp (-(π ^ 2 * r ^ 2 * (ν ^ 2 * t)))
  set σ : 𝓢(E, ℂ) := cutoffHeatSymbol hχ hχc hν.ne' t
  have hσ : 𝓕⁻ (fun ξ : E ↦ ((χ (ν⁻¹ • ξ) * rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) =
      ⇑(𝓕⁻ σ : 𝓢(E, ℂ)) := by
    rw [fourierInv_coe, funext (cutoffHeatSymbol_apply hχ hχc hν.ne' t)]
  rw [hσ]
  -- `σ` vanishes outside the ball of radius `ν R`, is bounded by `A₀ e`, and its `N`-th
  -- derivatives are bounded by `A₁ e ν⁻ᴺ = A₁ R^N e (ν R)⁻ᴺ`.
  refine (hC σ (t := ν * R) (A := A * e) (mul_pos hν hR)
    ((support_cutoffHeatSymbol_subset hχ hχc hR₀ hν t).trans
      (closedBall_subset_closedBall (by gcongr; exact le_max_left _ _)))
    (fun ξ ↦ ?_) (fun i ξ ↦ ?_)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_cutoffHeatSymbol hχ hχc hν,
      pow_zero, one_mul]
    exact (hA₀ (ν ^ 2 * t) (by positivity) (ν⁻¹ • ξ)).trans (by gcongr; exact le_max_left _ _)
  · rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ N (σ : E → ℂ) ξ).le_opNorm _).trans ?_
    simp only [b.orthonormal.1 i, Finset.prod_const_one, mul_one]
    rw [norm_iteratedFDeriv_cutoffHeatSymbol hχ hχc hν, mul_pow, div_eq_mul_inv, mul_inv,
      ← inv_pow, ← inv_pow]
    calc ν⁻¹ ^ N * ‖iteratedFDeriv ℝ N (fun η ↦ χ η *
          rexp (-(4 * π ^ 2 * (ν ^ 2 * t) * ‖η‖ ^ 2))) (ν⁻¹ • ξ)‖ ≤ ν⁻¹ ^ N * (A₁ * e) :=
          mul_le_mul_of_nonneg_left (hA₁ (ν ^ 2 * t) (by positivity) (ν⁻¹ • ξ)) (by positivity)
      _ = A₁ * R ^ N * e * (ν⁻¹ ^ N * R⁻¹ ^ N) := by
          rw [inv_pow R N]
          field_simp
      _ ≤ A * e * (ν⁻¹ ^ N * R⁻¹ ^ N) := by gcongr; exact le_max_right _ _

end Kernel

/-! ### The heat flow of a function with frequencies in an annulus -/

section HeatFlow

open Distribution

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If `χ = 1` near the annulus `r ≤ ‖ξ‖ ≤ R`, then on a tempered distribution `u` with Fourier
transform in the annulus `ν r ≤ ‖ξ‖ ≤ ν R` the heat semigroup is the Fourier multiplier with the
Schwartz symbol `χ (ν⁻¹ ξ) exp(-4π² t ‖ξ‖²)`. -/
private theorem heatSemigroup_eq_fourierMultiplierCLM_cutoffHeatSymbol {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {r R : ℝ}
    (hχ1 : ∀ ξ ∈ closedBall (0 : E) R \ ball 0 r, ∀ᶠ η in 𝓝 ξ, χ η = 1) {ν : ℝ} (hν : 0 < ν)
    (t : ℝ≥0) {u : 𝓢'(E, F)}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (closedBall 0 (ν * R) \ ball 0 (ν * r))ᶜ) :
    TemperedDistribution.heatSemigroup E F t u =
      TemperedDistribution.fourierMultiplierCLM F (cutoffHeatSymbol hχ hχc hν.ne' t) u := by
  -- At time `0` the symbol is the cutoff `χ (ν⁻¹ ·)`, whose multiplier fixes `u`.
  set σ₀ : 𝓢(E, ℂ) := cutoffHeatSymbol hχ hχc hν.ne' 0
  have hσ₀ (ξ : E) : σ₀ ξ = (χ (ν⁻¹ • ξ) : ℂ) := by simp [σ₀]
  have hfix : TemperedDistribution.fourierMultiplierCLM F σ₀ u = u := by
    refine TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn hu
      σ₀.hasTemperateGrowth fun ξ hξ hξA ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hξ
    have hmem : ν⁻¹ • ξ ∈ closedBall (0 : E) R \ ball 0 r := by
      simpa [norm_inv_smul_le_iff hν, le_norm_inv_smul_iff hν] using hξA
    filter_upwards [(continuous_const_smul ν⁻¹).continuousAt.eventually (hχ1 _ hmem)] with η hη
    simp [hσ₀, hη]
  conv_lhs => rw [← hfix]
  rw [TemperedDistribution.heatSemigroup_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply σ₀.hasTemperateGrowth
      (TemperedDistribution.hasTemperateGrowth_heatSymbol t)]
  congr 2
  funext ξ
  simp [hσ₀]

/-- **The heat flow of a function with frequencies in an annulus.** Let `0 < r` and `R` be real.
There is a constant `C`, depending only on `r`, `R` and `E`, such that for every complex Banach
space `F`, every `1 ≤ p ≤ ∞`, every frequency scale `ν > 0`, every time `t ≥ 0` and every `f ∈ Lᵖ`
whose Fourier transform vanishes outside the annulus `ν r ≤ ‖ξ‖ ≤ ν R`, the heat flow `e^{tΔ} f` is
an `Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`. -/
theorem exists_heatSemigroup_eq_and_norm_le_of_isVanishingOn_fourier {r : ℝ} (hr : 0 < r)
    (R : ℝ) :
    ∃ C, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : ℝ}, 0 < ν → ∀ (t : ℝ≥0) (f : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (ν * R) \ ball 0 (ν * r))ᶜ →
      ∃ g : Lp F p (volume : Measure E),
        TemperedDistribution.heatSemigroup E F t (f : 𝓢'(E, F)) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (ν ^ 2 * t))) * ‖f‖ := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχ0⟩ :=
    ((isCompact_closedBall (0 : E) R).diff isOpen_ball).exists_contDiff_cutoff_eventuallyEq_one
      (K := closedBall 0 R \ ball 0 r) (U := (closedBall 0 (r / 2))ᶜ)
      isClosed_closedBall.isOpen_compl
      fun ξ hξ hξr ↦ hξ.2 (closedBall_subset_ball (half_lt_self hr) hξr)
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_mul_exp_le hχ hχc (half_pos hr)
    fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hχ0 h (mem_closedBall_zero_iff.2 hξ.le)
  refine ⟨C, fun {F} _ _ _ {p} _ ν hν t f hf ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le
    (cutoffHeatSymbol hχ hχc hν.ne' t) f
  refine ⟨g, (heatSemigroup_eq_fourierMultiplierCLM_cutoffHeatSymbol hχ hχc hχ1 hν t hf).trans hg,
    hgn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [funext (cutoffHeatSymbol_apply hχ hχc hν.ne' t)]
  refine (hC ν hν t t.coe_nonneg).trans_eq ?_
  ring_nf

/-- **The heat flow of a function with frequencies in an annulus**, for the heat semigroup
`TauCeti.heatSemigroup` on `Lᵖ`, `1 ≤ p < ∞`: if the Fourier transform of `f ∈ Lᵖ` vanishes outside
the annulus `ν r ≤ ‖ξ‖ ≤ ν R`, then `‖e^{tΔ} f‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`. -/
theorem exists_norm_heatSemigroup_le_of_isVanishingOn_fourier {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) {ν : ℝ}, 0 < ν → ∀ (t : ℝ≥0)
      (f : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (ν * R) \ ball 0 (ν * r))ᶜ →
        ‖heatSemigroup hp t f‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (ν ^ 2 * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_heatSemigroup_eq_and_norm_le_of_isVanishingOn_fourier (E := E) hr R
  refine ⟨C, fun {F} _ _ _ {p} _ hp ν hν t f hf ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := hC hν t f hf
  rw [TemperedDistribution.heatSemigroup_toTemperedDistribution hp] at hg
  rwa [Lp.toTemperedDistribution_injective hg]

/-- **The heat flow of a frequency block.** Let `0 < r` and `R` be real. There is a constant `C`,
depending only on `r`, `R` and `E`, such that for every complex Banach space `F`, every
`1 ≤ p ≤ ∞`, every scale `ν > 0`, every time `t ≥ 0`, every symbol `m` that vanishes outside the
annulus `ν r ≤ ‖ξ‖ ≤ ν R` and every tempered distribution `u` for which `m(D) u` is an `Lᵖ` function
`f`, the heat flow `e^{tΔ} m(D) u` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`.

No bound on `m` is needed, since the right-hand side is the norm of `m(D) u`. Temperate growth of
`m` is not assumed either, but without it `m(D)` is the junk value `0`
(`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`) and the statement
reads `0 = 0`, so it has content only for symbols of temperate growth. -/
theorem exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : ℝ}, 0 < ν → ∀ (t : ℝ≥0) {m : E → ℂ},
      (∀ ξ, m ξ ≠ 0 → ν * r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ ν * R) →
      ∀ (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      TemperedDistribution.fourierMultiplierCLM F m u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.fourierMultiplierCLM F m u) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (ν ^ 2 * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_heatSemigroup_eq_and_norm_le_of_isVanishingOn_fourier (E := E) hr R
  refine ⟨C, fun {F} _ _ _ {p} _ ν hν t m hm u f hf ↦ ?_⟩
  rw [hf]
  refine hC hν t f (hf ▸ TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM
    (fun ξ hξ ↦ ?_) u)
  by_contra h
  exact hξ ⟨mem_closedBall_zero_iff.2 (hm ξ h).2, fun h' ↦
    (mem_ball_zero_iff.1 h').not_ge (hm ξ h).1⟩

/-- **The heat flow of a homogeneous block of an arbitrary cutoff.** Let `0 < r` and `R` be real.
There is a constant `C`, depending only on `r`, `R` and `E`, with the following property. Let
`χ` be equal to `1` on the closed ball of radius `r` and to `0` outside the closed ball of radius
`R`. For every `1 ≤ p ≤ ∞`, every `j ∈ ℤ`, every time `t ≥ 0` and every tempered distribution `u`
whose block `Pⱼ u = (χ (2^{-(j+1)} D) - χ (2^{-j} D)) u` is an `Lᵖ` function `f`, the heat flow
`e^{tΔ} Pⱼ u` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-π² r² 4^j t / 4) ‖f‖_p`.

Smoothness of `χ` is not assumed, but without temperate growth of its symbol the block `Pⱼ` is the
junk value `0` (`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), so
the statement has content only for smooth cutoffs `χ`. -/
theorem exists_heatSemigroup_fourierMultiplierCLM_comp_inv_smul_sub_comp_inv_smul_eq_and_norm_le
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ {χ : E → ℝ}, (∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) → (∀ ξ, R < ‖ξ‖ → χ ξ = 0) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)),
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ ((χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℝ) : ℂ)) u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.fourierMultiplierCLM F
            (fun ξ ↦ ((χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℝ) : ℂ)) u) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le (E := E) hr (2 * R)
  refine ⟨C, fun {χ} h1 h0 {F} _ _ _ {p} _ j t u f hf ↦ ?_⟩
  have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast]
    norm_num
  refine h4 ▸ hC (zpow_pos two_pos j) t (fun ξ hξ ↦ ?_) u f hf
  rw [zpow_add_one₀ two_ne_zero, mul_comm _ (2 : ℝ)] at hξ
  exact mul_le_norm_and_norm_le_of_comp_inv_smul_sub_comp_inv_smul_ne_zero hr h1 h0
    (zpow_pos two_pos j) (Complex.ofReal_ne_zero.1 hξ)

/-- **The heat flow of an inhomogeneous block of an arbitrary cutoff.** Let `0 < r` and `R` be real.
There is a constant `C`, depending only on `r`, `R` and `E`, with the following property. Let
`ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` be the dyadic partition
(`TauCeti.IsDyadicTelescope.isDyadicPartition`) of a cutoff function `χ` equal to `1` on the closed
ball of radius `r` and to `0` outside the closed ball of radius `R`. For every `1 ≤ p ≤ ∞`, every
`j`, every time `t ≥ 0` and every tempered distribution `u` whose block `ψ_{j+1}(D) u` is an `Lᵖ`
function `f`, the heat flow `e^{tΔ} ψ_{j+1}(D) u` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-π² r² 4^j t / 4) ‖f‖_p`.

Smoothness of `χ` is not assumed, but without temperate growth of the symbol `ψ_{j+1}(D)` is the
junk value `0` (`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), so
the statement has content only for smooth cutoffs `χ`. The block `ψ₀(D)` has no such decay: for
smooth `χ` it fixes the constant functions, and so does the heat flow. -/
theorem exists_heatSemigroup_fourierMultiplierCLM_telescope_succ_eq_and_norm_le {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ {χ : E → ℝ} {ψ : ℕ → E → ℝ}, (∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) → (∀ ξ, R < ‖ξ‖ → χ ξ = 0) →
      (∀ j ξ, ψ (j + 1) ξ = χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)),
      TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (ψ (j + 1) ξ : ℂ)) u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (ψ (j + 1) ξ : ℂ)) u) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
    exists_heatSemigroup_fourierMultiplierCLM_comp_inv_smul_sub_comp_inv_smul_eq_and_norm_le
      (E := E) hr R
  refine ⟨C, fun {χ ψ} h1 h0 hψ {F} _ _ _ {p} _ j t u f hf ↦ ?_⟩
  simp only [hψ] at hf ⊢
  exact_mod_cast hC h1 h0 (j : ℤ) t u f (by exact_mod_cast hf)

/-- **The heat flow of the blocks of a smooth dyadic family.** Let `ψ₀, ψ₁, …` be a smooth dyadic
family (`TauCeti.IsDyadicFamily`), for instance a dyadic partition. There are constants `C ≥ 1`,
`c > 0` and `K` such that for every `1 ≤ p ≤ ∞`, every `j`, every time `t ≥ 0` and every tempered
distribution `u` whose block `ψⱼ(D) u` is an `Lᵖ` function `f`, the heat flow `e^{tΔ} ψⱼ(D) u` is an
`Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-c (4^j - K) t) ‖f‖_p`.

The finitely many blocks with `4^j ≤ K`, on which the estimate gives no decay, are those whose
symbols may be supported near the origin. -/
theorem IsDyadicFamily.exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le
    {ψ : ℕ → E → ℝ} (hψ : IsDyadicFamily ψ) :
    ∃ C c K : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) = g ∧
          ‖g‖ ≤ C * rexp (-(c * ((4 ^ j - K) * t))) * ‖f‖ := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨C, hC⟩ := TauCeti.exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le (E := E)
    (half_pos ha) b
  set c : ℝ := π ^ 2 * (a / 2) ^ 2 / 4
  have hc : 0 < c := by positivity
  have h4 (j : ℕ) : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
    rw [pow_right_comm]
    norm_num
  refine ⟨max C 1, c, (2 / a) ^ 2, le_max_right _ _, hc, fun {F} _ _ _ {p} _ j t u f hf ↦ ?_⟩
  rcases le_total (2 / a) (2 ^ j) with hj | hj
  · -- Here `2 ≤ 2^j a`, so `ψⱼ` is supported where `2^j a / 2 ≤ ‖ξ‖`.
    rw [div_le_iff₀ ha] at hj
    obtain ⟨g, hg, hgn⟩ := hC (pow_pos two_pos j) t (fun ξ hξ ↦ by
      obtain ⟨h₁, h₂⟩ := hab j ξ (Complex.ofReal_ne_zero.1 hξ)
      exact ⟨by linarith, h₁⟩) u f hf
    refine ⟨g, hg, hgn.trans ?_⟩
    rw [h4]
    gcongr
    · exact le_max_left _ _
    · exact sub_le_self _ (by positivity)
  · -- On the remaining blocks the heat semigroup is a contraction.
    obtain ⟨g, hg, hgn⟩ := TemperedDistribution.exists_heatSemigroup_eq_and_norm_le t f
    refine ⟨g, hf ▸ hg, hgn.trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_exp ?_)))⟩
    have hK : (4 : ℝ) ^ j - (2 / a) ^ 2 ≤ 0 :=
      sub_nonpos.2 (h4 j ▸ pow_le_pow_left₀ (by positivity) hj 2)
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonpos_of_nonneg hK t.coe_nonneg))

/-- **The heat flow of a homogeneous Littlewood–Paley block.** Let `Pⱼ`, `j ∈ ℤ`, be the
homogeneous Littlewood–Paley blocks built from the bump function `φ`. There is a constant `C`,
depending only on `φ` and `E`, such that for every complex Banach space `F`, every `1 ≤ p ≤ ∞`,
every `j ∈ ℤ`, every time `t ≥ 0` and every tempered distribution `u` whose block `Pⱼ u`, with
frequencies of size `2^j`, is an `Lᵖ` function `f`, the heat flow `e^{tΔ} Pⱼ u` is an `Lᵖ` function
`g` with

`‖g‖_p ≤ C exp(-π² φ.rIn² 4^j t / 16) ‖f‖_p`.

The constant does not depend on `j`, also for the low frequencies `j ≤ 0`. -/
theorem exists_heatSemigroup_homogeneousLittlewoodPaleyBlock_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) :
    ∃ C, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)),
      TemperedDistribution.homogeneousLittlewoodPaleyBlock F φ j u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.homogeneousLittlewoodPaleyBlock F φ j u) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * φ.rIn ^ 2 / 16 * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_heatSemigroup_fourierMultiplierCLM_eq_and_norm_le (E := E)
    (half_pos φ.rIn_pos) φ.rOut
  refine ⟨C, fun {F} _ _ _ {p} _ j t u f hf ↦ ?_⟩
  rw [TemperedDistribution.homogeneousLittlewoodPaleyBlock_apply] at hf ⊢
  obtain ⟨g, hg, hgn⟩ := hC (zpow_pos two_pos j) t (fun ξ hξ ↦ by
    obtain ⟨h₁, h₂⟩ := φ.tsupport_littlewoodPaley_subset j
      (subset_tsupport _ (Complex.ofReal_ne_zero.1 hξ))
    rw [zpow_sub_one₀ two_ne_zero] at h₁
    exact ⟨h₁.trans_eq' (by ring), h₂⟩) u f hf
  refine ⟨g, hg, hgn.trans_eq ?_⟩
  have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast]
    norm_num
  rw [h4]
  ring_nf

/-- **The heat flow of a Littlewood–Paley block.** There is a constant `C`, depending only on `φ`
and `E`, such that for every complex Banach space `F`, every `1 ≤ p ≤ ∞`, every `j`, every time
`t ≥ 0` and every tempered distribution `u` whose block `Δ_{j+1} u`, with frequencies of size `2^j`,
is an `Lᵖ` function `f`, the heat flow `e^{tΔ} Δ_{j+1} u` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C exp(-π² φ.rIn² 4^j t / 4) ‖f‖_p`. -/
theorem exists_heatSemigroup_littlewoodPaleyBlock_succ_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) :
    ∃ C, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)),
      TemperedDistribution.littlewoodPaleyBlock F φ (j + 1) u = f →
      ∃ g : Lp F p (volume : Measure E), TemperedDistribution.heatSemigroup E F t
          (TemperedDistribution.littlewoodPaleyBlock F φ (j + 1) u) = g ∧
          ‖g‖ ≤ C * rexp (-(π ^ 2 * φ.rIn ^ 2 / 4 * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_heatSemigroup_homogeneousLittlewoodPaleyBlock_eq_and_norm_le φ
  refine ⟨C, fun {F} _ _ _ {p} _ j t u f hf ↦ ?_⟩
  rw [← TemperedDistribution.homogeneousLittlewoodPaleyBlock_natCast φ j.succ_ne_zero] at hf ⊢
  obtain ⟨g, hg, hgn⟩ := hC ((j + 1 : ℕ) : ℤ) t u f hf
  refine ⟨g, hg, hgn.trans_eq ?_⟩
  rw [zpow_natCast, pow_succ]
  ring_nf

end HeatFlow

end TauCeti

/-! ### The heat flow of every Littlewood–Paley block of a tempered distribution -/

namespace TemperedDistribution

open MeasureTheory Real TauCeti
open scoped NNReal ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (φ : ContDiffBump (0 : E))

/-- The Littlewood–Paley blocks commute with the heat semigroup. -/
theorem littlewoodPaleyBlock_heatSemigroup_comm (j : ℕ) (t : ℝ≥0) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (heatSemigroup E F t u) =
      heatSemigroup E F t (littlewoodPaleyBlock F φ j u) := by
  rw [heatSemigroup_eq_fourierMultiplierCLM]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ _ j u

/-- The Riesz derivatives of the homogeneous blocks commute with the heat semigroup:
`|D|^s Pⱼ e^{tΔ} u = e^{tΔ} |D|^s Pⱼ u`. -/
theorem rieszDerivBlock_heatSemigroup_comm (s : ℝ) (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j (heatSemigroup E F t u) =
      heatSemigroup E F t (rieszDerivBlock F φ s j u) := by
  rw [heatSemigroup_eq_fourierMultiplierCLM]
  exact rieszDerivBlock_fourierMultiplierCLM_comm φ _ s j u

/-- The homogeneous blocks commute with the heat semigroup: `Pⱼ e^{tΔ} u = e^{tΔ} Pⱼ u`. -/
theorem homogeneousLittlewoodPaleyBlock_heatSemigroup_comm (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (heatSemigroup E F t u) =
      heatSemigroup E F t (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simpa only [rieszDerivBlock_zero_left] using rieszDerivBlock_heatSemigroup_comm φ 0 j t u

/-- The heat semigroup preserves the space `𝓢'_h` of distributions vanishing at low frequencies. -/
theorem heatSemigroup_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (t : ℝ≥0) :
    heatSemigroup E F t u ∈ vanishingAtLowFrequencies F φ := by
  rw [heatSemigroup_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_mem_vanishingAtLowFrequencies φ _ hu

variable [CompleteSpace F]

/-- **The heat flow of every Littlewood–Paley block.** There are constants `C ≥ 1` and `c > 0`,
depending only on `φ`, `E` and `F`, such that for every `1 ≤ p ≤ ∞`, every `j`, every `t ≥ 0`
and every tempered distribution `u` whose block `Δⱼ u` is an `Lᵖ` function `f`, the block
`Δⱼ e^{tΔ} u` is an `Lᵖ` function `g` with `‖g‖_p ≤ C exp(-c (4^j - 1) t) ‖f‖_p`. The factor
`exp(-c (4^j - 1) t)` is `1` for the low-frequency block `j = 0`. -/
theorem exists_littlewoodPaleyBlock_heatSemigroup_eq_and_norm_le :
    ∃ C c, 1 ≤ C ∧ 0 < c ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ j u = f →
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (heatSemigroup E F t u) = g ∧
          ‖g‖ ≤ C * rexp (-(c * ((4 ^ j - 1) * t))) * ‖f‖ := by
  obtain ⟨C, hC⟩ := TauCeti.exists_heatSemigroup_littlewoodPaleyBlock_succ_eq_and_norm_le φ
  have hc : 0 < π ^ 2 * φ.rIn ^ 2 / 16 := by have := φ.rIn_pos; positivity
  refine ⟨max C 1, π ^ 2 * φ.rIn ^ 2 / 16, le_max_right _ _, hc,
    fun {p} _ j t u f hf ↦ ?_⟩
  rw [littlewoodPaleyBlock_heatSemigroup_comm]
  cases j with
  | zero =>
    obtain ⟨g, hg, hgn⟩ := exists_heatSemigroup_eq_and_norm_le t f
    refine ⟨g, hf ▸ hg, hgn.trans ?_⟩
    simp only [pow_zero, sub_self, zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  | succ j =>
    obtain ⟨g, hg, hgn⟩ := hC j t u f hf
    refine ⟨g, hg, hgn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
        ((le_max_right _ _).trans' zero_le_one)) (norm_nonneg _))⟩
    -- `(4^{j+1} - 1) / 16 ≤ 4^j / 4`.
    have h : π ^ 2 * φ.rIn ^ 2 / 4 * (4 ^ j * t) =
        π ^ 2 * φ.rIn ^ 2 / 16 * ((4 ^ (j + 1) - 1) * t) + π ^ 2 * φ.rIn ^ 2 / 16 * t := by
      ring
    linarith [mul_nonneg hc.le t.coe_nonneg]

/-- **Frequency-localised smoothing.** There are `C` and `c > 0`, depending only on `φ`, `r`, `E`
and `F`, such that for every `1 ≤ p ≤ ∞`, `j ∈ ℤ`, `t ≥ 0` and `f ∈ Lᵖ`, `|D|^r Pⱼ e^{tΔ} f` is an
`Lᵖ` function with norm at most `C 2^{rj} exp (-c 4^j t) ‖f‖_p`. -/
theorem exists_rieszDerivBlock_heatSemigroup_eq_and_norm_le (r : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (t : ℝ≥0)
      (f : Lp F p (volume : Measure E)), ∃ g : Lp F p (volume : Measure E),
        rieszDerivBlock F φ r j (heatSemigroup E F t (f : 𝓢'(E, F))) = g ∧
          ‖g‖ ≤ C * 2 ^ (r * j) * exp (-(c * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨L, hL⟩ := exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero (F := F) φ
  obtain ⟨C₀, h₀⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₁, h₁⟩ :=
    TauCeti.exists_heatSemigroup_homogeneousLittlewoodPaleyBlock_eq_and_norm_le φ
  obtain ⟨C₂, h₂⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ r
  have hrIn := φ.rIn_pos
  set c₁ : ℝ := π ^ 2 * φ.rIn ^ 2 / 16
  refine ⟨2 * L * (max C₂ 0 * (max C₁ 0 * max C₀ 0)), c₁ * 4 ^ (-L : ℤ), by positivity,
    by positivity, fun {p} _ j t f ↦ ?_⟩
  choose f₀ hf₀ hf₀n using fun k : ℤ ↦ h₀ k f
  choose f₁ hf₁ hf₁n using fun k : ℤ ↦ h₁ k t f (f₀ k) (hf₀ k)
  choose f₂ hf₂ hf₂n using fun k : ℤ ↦ h₂ j (f₁ k)
  refine ⟨∑ k ∈ Finset.Ico (j - L) (j + L), f₂ k, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_sum]
    -- `|D|^r Pⱼ` only sees the blocks `Pₖ` with `|k - j| < L`.
    refine ((hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ r j _).unique
      (hasSum_sum_of_ne_finset_zero fun k hk ↦
        hL r j k (fun hk' ↦ hk (Finset.Ioo_subset_Ico_self hk')) _)).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [homogeneousLittlewoodPaleyBlock_heatSemigroup_comm, hf₁, hf₂]
  · calc ‖∑ k ∈ Finset.Ico (j - L) (j + L), f₂ k‖
        ≤ ∑ _k ∈ Finset.Ico (j - L) (j + L), max C₂ 0 * 2 ^ (r * j) *
            (max C₁ 0 * exp (-(c₁ * 4 ^ (-L : ℤ) * (4 ^ j * t))) * (max C₀ 0 * ‖f‖)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have h4 : (4 : ℝ) ^ (-L : ℤ) * 4 ^ j ≤ 4 ^ k := by
            rw [← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by linarith [(Finset.mem_Ico.1 hk).1])
          have hexp : exp (-(c₁ * (4 ^ k * t))) ≤ exp (-(c₁ * 4 ^ (-L : ℤ) * (4 ^ j * t))) := by
            rw [exp_le_exp, neg_le_neg_iff, mul_assoc, ← mul_assoc _ _ (t : ℝ)]
            gcongr
          calc ‖f₂ k‖ ≤ C₂ * 2 ^ (r * j) * ‖f₁ k‖ := hf₂n k
            _ ≤ max C₂ 0 * 2 ^ (r * j) * ‖f₁ k‖ := by gcongr; exact le_max_left _ _
            _ ≤ _ := by
              gcongr
              refine (hf₁n k).trans ?_
              gcongr
              · exact le_max_left _ _
              · exact (hf₀n k).trans (by gcongr; exact le_max_left _ _)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico_sub_add]
          push_cast
          ring

end TemperedDistribution

/-! ### The heat flow of band-limited functions at small times -/

namespace TauCeti

open MeasureTheory Metric Real Filter Topology FourierTransform Distribution Semigroups
open scoped NNReal ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On a tempered distribution `u` whose Fourier transform vanishes off the closed ball of radius
`R`, `e^{tΔ} u - u` is the Fourier multiplier by `χ (exp(-4π² t ‖ξ‖²) - 1)`, for every Schwartz
`χ` equal to one near that ball. -/
private theorem heatSemigroup_sub_eq_fourierMultiplierCLM {χ : 𝓢(E, ℂ)} {R : ℝ}
    (hχ1 : tsupport (⇑χ - 1) ⊆ (closedBall 0 R)ᶜ) {t : ℝ≥0} {u : 𝓢'(E, F)}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (closedBall 0 R)ᶜ) :
    TemperedDistribution.heatSemigroup E F t u - u =
      TemperedDistribution.fourierMultiplierCLM F
        ⇑(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ ((rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) χ -
          χ) u := by
  set h : E → ℂ := fun ξ ↦ ((rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)
  have hh : h.HasTemperateGrowth := TemperedDistribution.hasTemperateGrowth_heatSymbol t
  have hσ : ⇑(SchwartzMap.smulLeftCLM ℂ h χ - χ) = ⇑χ * h - ⇑χ := by
    funext ξ
    simp [SchwartzMap.smulLeftCLM_apply_apply hh, mul_comm]
  -- Since `u` is reproduced by `χ`, `χ(D) u = u` and `(χ e^{tΔ})(D) u = e^{tΔ} u`.
  have hχu : TemperedDistribution.fourierMultiplierCLM F χ u = u :=
    TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn hu χ.hasTemperateGrowth hχ1
  have hχh : TemperedDistribution.fourierMultiplierCLM F (⇑χ * h) u =
      TemperedDistribution.heatSemigroup E F t u := by
    rw [← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      χ.hasTemperateGrowth hh, hχu, TemperedDistribution.heatSemigroup_eq_fourierMultiplierCLM]
  -- The multiplier is linear in its symbol.
  have hsub : TemperedDistribution.fourierMultiplierCLM F (⇑χ * h - ⇑χ) u =
      TemperedDistribution.fourierMultiplierCLM F (⇑χ * h) u -
        TemperedDistribution.fourierMultiplierCLM F χ u := by
    simp only [TemperedDistribution.fourierMultiplierCLM_apply, TemperedDistribution.smulLeftCLM_sub
      (χ.hasTemperateGrowth.mul hh) χ.hasTemperateGrowth, sub_apply,
      FourierTransform.fourierInv_sub]
  rw [hσ, hsub, hχh, hχu]

variable [CompleteSpace F]

/-- **The heat flow of band-limited functions tends to the identity, uniformly.** For every `R`
there is a function `c` of time, depending on `R` but not on `p` or `f`, with `c t → 0` as
`t → 0`, such that for every `1 ≤ p ≤ ∞`, every `t ≥ 0` and every `f ∈ Lᵖ` whose Fourier
transform vanishes outside the closed ball of radius `R`, `e^{tΔ} f - f` is an `Lᵖ` function `g`
with `‖g‖_p ≤ c t ‖f‖_p`. This includes `p = ∞`, where the heat semigroup is not strongly
continuous on all of `L^∞`. -/
theorem exists_heatSemigroup_sub_eq_and_norm_le_of_isVanishingOn_fourier (R : ℝ) :
    ∃ c : ℝ≥0 → ℝ, Tendsto c (𝓝 0) (𝓝 0) ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : ℝ≥0)
      (f : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ →
      ∃ g : Lp F p (volume : Measure E),
        TemperedDistribution.heatSemigroup E F t (f : 𝓢'(E, F)) - f = g ∧ ‖g‖ ≤ c t * ‖f‖ := by
  -- A smooth cutoff `χ`, equal to one near the closed ball, reproduces `f`.
  obtain ⟨χ, -, -, hχ⟩ :=
    (isCompact_closedBall (0 : E) R).exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ _)
  have hχ1 : tsupport (⇑χ - 1) ⊆ (closedBall 0 R)ᶜ := fun ξ hξ hξR ↦
    notMem_tsupport_iff_eventuallyEq.2
      ((eventually_nhdsSet_iff_forall.1 hχ ξ hξR).mono fun η hη ↦ by simp [hη]) hξ
  -- The heat symbol at time `t`.
  set h : ℝ≥0 → E → ℂ := fun t ξ ↦ ((rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)
  have hh (t : ℝ≥0) : (h t).HasTemperateGrowth :=
    TemperedDistribution.hasTemperateGrowth_heatSymbol t
  -- The kernel `κ = 𝓕⁻ χ` of the reproducing multiplier, as an `L¹` function. The kernel of the
  -- multiplier `χ e^{tΔ}` is its heat flow `e^{tΔ} κ`.
  have hp1 : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  set κ : Lp ℂ 1 (volume : Measure E) := (𝓕⁻ χ).toLp 1
  have hκ (t : ℝ≥0) : (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (h t) χ)).toLp 1 =
      heatSemigroup (E := E) (F := ℂ) hp1 t κ := by
    -- On Schwartz functions, the multiplier `e^{tΔ}` sends `𝓕⁻ χ` to `𝓕⁻ (χ e^{tΔ})`.
    have hS : SchwartzMap.fourierMultiplierCLM ℂ (h t) (𝓕⁻ χ) =
        𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (h t) χ) := by
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    have hT : TemperedDistribution.heatSemigroup E ℂ t ((𝓕⁻ χ : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) =
        ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (h t) χ) : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) := by
      rw [TemperedDistribution.heatSemigroup_eq_fourierMultiplierCLM,
        TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (hh t), hS]
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [← TemperedDistribution.heatSemigroup_toTemperedDistribution hp1,
      Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq, hT]
  refine ⟨fun t ↦ ‖heatSemigroup (E := E) (F := ℂ) hp1 t κ - κ‖, ?_, fun {p} _ t f hf ↦ ?_⟩
  · have h0 := (heatSemigroup (E := E) (F := ℂ) hp1).continuousAt_zero_tendsto κ
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h0)
  -- The symbol `χ e^{tΔ} - χ`, whose multiplier is `e^{tΔ} - 1` on functions band-limited to the
  -- ball.
  set σ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (h t) χ - χ
  obtain ⟨g, hg, -, hgn⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq σ f (q := p)
      (r := 1) le_rfl (by rw [inv_one, add_comm])
  refine ⟨g, ?_, hgn.trans_eq ?_⟩
  · rw [← hg, heatSemigroup_sub_eq_fourierMultiplierCLM hχ1 hf]
  · -- The kernel of `σ` is `e^{tΔ} κ - κ`.
    have h𝓕σ : (𝓕⁻ σ).toLp 1 = heatSemigroup (E := E) (F := ℂ) hp1 t κ - κ := by
      have hL := map_sub (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure E))
        (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (h t) χ)) (𝓕⁻ χ)
      simp only [SchwartzMap.toLpCLM_apply] at hL
      rw [← hκ, FourierTransform.fourierInv_sub, hL]
    dsimp only
    rw [← h𝓕σ, SchwartzMap.norm_toLp, SchwartzMap.fourierInv_coe]

/-! ### The gain of the heat flow on dyadic weights -/

section DyadicWeights

/-- **The gain of the heat flow on dyadic weights.** For `σ ≥ 0` and `c > 0` there is `A ≥ 0` with
`(4^j)^σ exp (-c (4^j - 1) t) ≤ A max 1 (t^{-σ})` for every `j` and every `t > 0`. On the
`j`-th Littlewood–Paley block the heat flow at time `t` decays like `exp (-c (4^j - 1) t)`, and
raising the regularity index by `2σ` multiplies the weight of that block by `(4^j)^σ`. -/
theorem exists_four_pow_rpow_mul_exp_neg_le {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) :
    ∃ A, 0 ≤ A ∧ ∀ (j : ℕ) {t : ℝ}, 0 < t →
      ((4 : ℝ) ^ j) ^ σ * exp (-(c * ((4 ^ j - 1) * t))) ≤ A * max 1 (t ^ (-σ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_rpow_mul_exp_neg_mul_le hσ hc
  refine ⟨exp c * M, by positivity, fun j t ht ↦ ?_⟩
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  rcases le_total t 1 with h1 | h1
  · -- For `t ≤ 1`, write `(4^j)^σ = (4^j t)^σ t^{-σ}` and use the bound at `x = 4^j t`.
    have hx : ((4 : ℝ) ^ j) ^ σ = (4 ^ j * t) ^ σ * t ^ (-σ) := by
      rw [mul_rpow (by positivity) ht.le, mul_assoc, ← rpow_add ht, add_neg_cancel, rpow_zero,
        mul_one]
    have he : -(c * ((4 ^ j - 1) * t)) = c * t + -(c * (4 ^ j * t)) := by ring
    calc ((4 : ℝ) ^ j) ^ σ * exp (-(c * ((4 ^ j - 1) * t)))
        = exp (c * t) * ((4 ^ j * t) ^ σ * exp (-(c * (4 ^ j * t)))) * t ^ (-σ) := by
          rw [hx, he, exp_add]
          ring
      _ ≤ exp c * M * t ^ (-σ) := by
          have hct : exp (c * t) ≤ exp c := exp_le_exp.2 (by nlinarith)
          have hMx := hM (4 ^ j * t) (by positivity)
          gcongr
      _ ≤ exp c * M * max 1 (t ^ (-σ)) := by gcongr; exact le_max_right _ _
  · -- For `t ≥ 1` the exponential only decreases in `t`, so use the bound at `x = 4^j`.
    have he : -(c * ((4 ^ j - 1) * 1)) = c + -(c * 4 ^ j) := by ring
    calc ((4 : ℝ) ^ j) ^ σ * exp (-(c * ((4 ^ j - 1) * t)))
        ≤ ((4 : ℝ) ^ j) ^ σ * exp (-(c * ((4 ^ j - 1) * 1))) := by
          gcongr
      _ = exp c * (((4 : ℝ) ^ j) ^ σ * exp (-(c * 4 ^ j))) := by
          rw [he, exp_add]
          ring
      _ ≤ exp c * M := by gcongr; exact hM _ (by positivity)
      _ ≤ exp c * M * max 1 (t ^ (-σ)) := le_mul_of_one_le_right (by positivity)
          (le_max_left _ _)

/-- **The gain of the heat flow on dyadic Besov weights.** For `σ ≥ 0` and `c > 0` there is
`A ≥ 0` with `2^{js'} exp (-c (4^j - 1) t) ≤ A max 1 (t^{-σ}) 2^{js}` for every `j`, every `t > 0`
and all orders `s' ≤ s + 2σ`: a Littlewood–Paley block decaying under the heat flow like
`exp (-c (4^j - 1) t)` gains `2σ` orders of regularity at the cost of `max 1 (t^{-σ})`. -/
theorem exists_two_rpow_mul_exp_neg_le {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) :
    ∃ A, 0 ≤ A ∧ ∀ {s s' : ℝ}, s' ≤ s + 2 * σ → ∀ (j : ℕ) {t : ℝ}, 0 < t →
      (2 : ℝ) ^ (s' * j) * exp (-(c * ((4 ^ j - 1) * t))) ≤ A * max 1 (t ^ (-σ)) * 2 ^ (s * j) := by
  obtain ⟨A, hA0, hA⟩ := exists_four_pow_rpow_mul_exp_neg_le hσ hc
  refine ⟨A, hA0, fun {s s'} hs' j t ht ↦ ?_⟩
  -- Raising the order from `s` to `s + 2σ` multiplies the weight `2^{js}` by `(4^j)^σ`.
  have h4 : (4 : ℝ) ^ j = 2 ^ (2 * j : ℝ) := by
    rw [rpow_mul zero_le_two, rpow_natCast, rpow_two]
    norm_num
  have hw : (2 : ℝ) ^ ((s + 2 * σ) * j) = ((4 : ℝ) ^ j) ^ σ * 2 ^ (s * j) := by
    rw [h4, ← rpow_mul zero_le_two, ← rpow_add two_pos]
    ring_nf
  have hs'j : (2 : ℝ) ^ (s' * j) ≤ ((4 : ℝ) ^ j) ^ σ * 2 ^ (s * j) :=
    (rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right hs' j.cast_nonneg)).trans_eq hw
  calc (2 : ℝ) ^ (s' * j) * exp (-(c * ((4 ^ j - 1) * t)))
      ≤ ((4 : ℝ) ^ j) ^ σ * 2 ^ (s * j) * exp (-(c * ((4 ^ j - 1) * t))) := by gcongr
    _ = ((4 : ℝ) ^ j) ^ σ * exp (-(c * ((4 ^ j - 1) * t))) * 2 ^ (s * j) := by ring
    _ ≤ A * max 1 (t ^ (-σ)) * 2 ^ (s * j) :=
        mul_le_mul_of_nonneg_right (hA j ht) (by positivity)

end DyadicWeights

end TauCeti
