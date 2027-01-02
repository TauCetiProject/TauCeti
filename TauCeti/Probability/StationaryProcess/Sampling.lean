/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.StationaryProcess.SpectralMeasure
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Fourier.SincSeries
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Band-limited sampling for stationary processes

A continuous-time stationary family `X : ℝ → E` in a complex inner product space, continuous at `0`,
whose spectral measure is carried by the open frequency band `(-W, W)` is reconstructed in norm from
its samples on any shifted critical grid `α + k / (2 W)`:

`∑_{k = -N}^N sinc (π (2 W (t - α) - k)) • X (α + k / (2 W)) → X t` as `N → ∞`

(`TauCeti.IsInnerStationary.tendsto_sum_sinc`). Completeness of `E` is not needed, nor is a strict
positivity assumption on `W`: when `W ≤ 0` the open band `(-W, W)` is empty, forcing the spectral
measure and hence `‖X s‖` to vanish identically.

## Method of proof

The Gram identity between `X` and the plane waves `(spectralMeasure X).expLp (2 * π * t)`
(`TauCeti.IsInnerStationary.inner_expLp_spectralMeasure`) identifies the squared norm of any finite
linear combination of samples with the spectral integral of the squared modulus of the corresponding
exponential polynomial. Factoring out the shift phase `exp (2 π i α ξ)` reduces the sampling error
integrand to `|S_N(x, ξ / W) - exp (π i x ξ / W)|²`, where `x = 2 W (t - α)` and `S_N` is the
symmetric cardinal-sine partial sum studied in `TauCeti.Analysis.Fourier.SincSeries`. Combining its
uniform bound (`TauCeti.exists_bound_sum_Icc_sinc_mul_exp`) and pointwise convergence on `(-1, 1)`
(`TauCeti.tendsto_sum_Icc_sinc_mul_exp`) with dominated convergence against the finite spectral
measure concludes.

## Main results

* `TauCeti.IsInnerStationary.tendsto_sum_sinc`: the band-limited sampling theorem for stationary
  families in a complex seminormed inner product space.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:12, p. 119 (in angular frequency with sample spacing `π / ω₀`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped InnerProductSpace Topology

namespace TauCeti

/-- Factoring out the shift phase `exp (2 π i α ξ)` rescales the frequency integrand to `θ = ξ / W`
and `x = 2 W (t - α)`. -/
private theorem norm_sampling_phase_eq {W : ℝ} (hW : W ≠ 0) (α t ξ : ℝ) (N : ℕ) :
    ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) *
          cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I)) -
      cexp (2 * π * ξ * t * I)‖ =
      ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
      cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I)‖ := by
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW
  have hphase (k : ℤ) :
      cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I) =
        cexp (2 * π * ξ * α * I) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp
  have htarget : cexp (2 * π * ξ * t * I) =
      cexp (2 * π * ξ * α * I) *
        cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hfactor :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) *
            cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I)) -
        cexp (2 * π * ξ * t * I) =
      cexp (2 * π * ξ * α * I) *
        ((∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
        cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I)) := by
    rw [htarget, mul_sub (cexp _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hphase]; ring
  have harg : 2 * (π : ℂ) * ξ * α * I = ((2 * π * ξ * α : ℝ) : ℂ) * I := by push_cast; ring
  rw [hfactor, norm_mul, harg, norm_exp_ofReal_mul_I, one_mul]

section Sampling

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- For a stationary family continuous at `0`, the squared norm of any finite linear combination
equals the spectral integral of the squared modulus of the corresponding exponential polynomial. -/
private theorem norm_sum_smul_sq_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (τ : ι → ℝ) :
    ‖∑ i ∈ s, a i • X (τ i)‖ ^ 2 =
      ∫ ξ, ‖∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)‖ ^ 2 ∂spectralMeasure X := by
  have hnorm : ‖∑ i ∈ s, a i • X (τ i)‖ =
      ‖∑ i ∈ s, a i • (spectralMeasure X).expLp (2 * π * τ i)‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_sum_smul_sum_smul, inner_sum_smul_sum_smul]
    simp_rw [hX.inner_expLp_spectralMeasure hc]
  rw [hnorm]
  refine Lp.norm_sq_eq_integral_of_ae_eq ?_
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ a i • (spectralMeasure X).expLp (2 * π * τ i)),
    (eventually_all_finset s).mpr fun i _ ↦
      Lp.coeFn_smul (a i) ((spectralMeasure X).expLp (2 * π * τ i)),
    (eventually_all_finset s).mpr fun i _ ↦ (spectralMeasure X).coeFn_expLp (2 * π * τ i)]
    with ξ hsum hsmul hexp
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hsmul i hi, Pi.smul_apply, smul_eq_mul, hexp i hi, Real.inner_apply]
  congr 2; push_cast; ring

/-- The squared norm of the difference between a finite linear combination of samples and `X t`,
as a spectral integral. -/
private theorem norm_sum_smul_sub_sq_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (τ : ι → ℝ) (t : ℝ) :
    ‖(∑ i ∈ s, a i • X (τ i)) - X t‖ ^ 2 =
      ∫ ξ, ‖(∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)) - cexp (2 * π * ξ * t * I)‖ ^ 2
        ∂spectralMeasure X := by
  classical
  let s' : Finset (Option ι) := insert none (s.map ⟨some, Option.some_injective ι⟩)
  have hnone : (none : Option ι) ∉ s.map ⟨some, Option.some_injective ι⟩ := by simp
  have h := norm_sum_smul_sq_eq_integral_spectralMeasure hX hc s'
    (Option.elim' (-1) a) (Option.elim' t τ)
  simp only [s', Finset.sum_insert hnone, Finset.sum_map, Function.Embedding.coeFn_mk,
    Option.elim'_none, Option.elim'_some, neg_one_smul, neg_one_mul, neg_add_eq_sub] at h
  exact h

/-- When `W ≤ 0`, `Set.Ioo (-W) W` is empty, so vanishing of the spectral measure outside it forces
`‖X s‖ = 0` for every `s : ℝ`. -/
private theorem norm_eq_zero_of_spectralMeasure_Ioo_compl_eq_zero (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {W : ℝ} (hW : W ≤ 0)
    (hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0) (s : ℝ) :
    ‖X s‖ = 0 := by
  rw [Set.Ioo_eq_empty_of_le (by linarith), Set.compl_empty] at hband
  have hsq : ‖X 0‖ ^ 2 = 0 := by
    rw [← hX.spectralMeasure_real_univ hc, Measure.real_def, hband, ENNReal.toReal_zero]
  exact (hX.norm_apply_eq s).trans (sq_eq_zero_iff.mp hsq)

/-- **The band-limited sampling theorem for stationary processes.** Let `X : ℝ → E` be a stationary
family in a complex seminormed inner product space, continuous at `0`, whose spectral measure is
carried by the open band `(-W, W)`. Then for all real `α` and `t`, the symmetric sampling sums with
spacing `1 / (2 W)` converge to `X t` in norm. Completeness of `E` is not needed, and no sign
hypothesis on `W` is required (for `W ≤ 0` the open band is empty and `‖X s‖ = 0` identically). -/
theorem IsInnerStationary.tendsto_sum_sinc (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    {W : ℝ} (hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0) (α t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) atTop
      (𝓝 (X t)) := by
  rcases le_or_gt W 0 with hW | hW
  · have hzero := norm_eq_zero_of_spectralMeasure_Ioo_compl_eq_zero hX hc hW hband
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_const_nhds.congr fun N ↦ (le_antisymm ?_ (norm_nonneg _)).symm
    calc _ ≤ (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ‖(Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))‖) + ‖X t‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ = 0 := by simp [norm_smul, hzero]
  set x : ℝ := 2 * W * (t - α)
  obtain ⟨C, hC⟩ := exists_bound_sum_Icc_sinc_mul_exp x
  have hsq : Tendsto (fun N : ℕ ↦ ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) - X t‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [norm_sum_smul_sub_sq_eq_integral_spectralMeasure hX hc,
      norm_sampling_phase_eq hW.ne' α t]
    rw [← integral_zero ℝ ℝ (μ := spectralMeasure X)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C + 1) ^ 2)
      (fun N ↦ (by fun_prop : Continuous fun ξ : ℝ ↦ ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
        cexp (π * x * ((ξ / W : ℝ) : ℂ) * I)‖ ^ 2).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all _ fun ξ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have harg : (π : ℂ) * x * ((ξ / W : ℝ) : ℂ) * I = ((π * x * (ξ / W) : ℝ) : ℂ) * I := by
        push_cast; ring
      refine (norm_sub_le _ _).trans ?_
      rw [harg, norm_exp_ofReal_mul_I]
      linarith [hC N (ξ / W)]
    · filter_upwards [ae_iff.mpr hband] with ξ hξ
      have hθ : ξ / W ∈ Set.Ioo (-1 : ℝ) 1 := by
        obtain ⟨hlo, hhi⟩ := hξ
        exact ⟨by rw [lt_div_iff₀ hW]; linarith, by rw [div_lt_iff₀ hW]; linarith⟩
      have hlim := (tendsto_sum_Icc_sinc_mul_exp x hθ).sub_const
        (cexp (π * x * ((ξ / W : ℝ) : ℂ) * I))
      rw [sub_self] at hlim
      simpa only [norm_zero, zero_pow two_ne_zero] using (hlim.norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end Sampling

/-! ### Concrete checks and sharpness counterexamples -/

/-- Sharpness of the open-band condition `spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0` in
`IsInnerStationary.tendsto_sum_sinc`: for the boundary tone `X t = exp (2 π i W t) • z` with
`W > 0` and `z ≠ 0`, the spectral measure is carried by the closed band `[-W, W]`, yet at
`α = 0, t = 1 / (4 W)` the sampling partial sums tend to `0 ≠ i • z`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {W : ℝ} (hW : 0 < W)
    {z : E} (hz : z ≠ 0) :
    let X : ℝ → E := fun t ↦ cexp (2 * π * W * t * I) • z
    IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
      spectralMeasure X (Set.Icc (-W) W)ᶜ = 0 ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (1 / (4 * W) - 0) - k)) : ℂ) • X (0 + k / (2 * W))) atTop
        (𝓝 (X (1 / (4 * W)))) := by
  intro X
  have hstat : IsInnerStationary ℂ X := isInnerStationary_exp_smul W z
  have hcont : ContinuousAt X 0 := (by unfold X; fun_prop : Continuous X).continuousAt
  have hclosed : spectralMeasure X (Set.Icc (-W) W)ᶜ = 0 := by
    rw [spectralMeasure_exp_smul, smul_apply, Measure.dirac_apply' _
      measurableSet_Icc.compl, Set.indicator_of_notMem (by simp [hW.le]), smul_zero]
  refine ⟨hstat, hcont, hclosed, fun hlim ↦ ?_⟩
  have h0 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * W * (1 / (4 * W) - 0) - k)) : ℂ) • X (0 + k / (2 * W)))
      atTop (𝓝 0) := by
    have hr := ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_sum_Icc_sinc_mul_neg_one_zpow (1 / 2))).smul_const z
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, ofReal_zero, zero_smul] at hr
    refine hr.congr fun N ↦ ?_
    simp only [Function.comp_def, ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hhalf : 2 * W * (1 / (4 * W) - 0) = 1 / 2 := by field_simp [hW.ne']; ring
    have hexp : cexp (2 * π * W * ((0 + (k : ℝ) / (2 * W) : ℝ) : ℂ) * I) = (-1 : ℂ) ^ k := by
      have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW.ne'
      rw [show 2 * (π : ℂ) * W * ((0 + (k : ℝ) / (2 * W) : ℝ) : ℂ) * I = ↑k * (π * I) by
        push_cast; field_simp; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    simp only [X, hhalf, hexp, smul_smul, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one]
  have hXval : X (1 / (4 * W)) = I • z := by
    have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW.ne'
    have harg : 2 * (π : ℂ) * W * ((1 / (4 * W) : ℝ) : ℂ) * I = (π / 2 : ℂ) * I := by
      push_cast; field_simp; ring
    simp only [X, harg, Complex.exp_pi_div_two_mul_I]
  have hEq := tendsto_nhds_unique h0 hlim
  rw [hXval] at hEq
  exact (smul_ne_zero I_ne_zero hz) hEq.symm

/-- Sharpness of `IsInnerStationary ℂ X` in `IsInnerStationary.tendsto_sum_sinc`: a single point
spike at `t = 1 / 4` is continuous at `0` with vanishing spectral measure, yet every sample at
`k / 2` is `0`. -/
example :
    let X : ℝ → ℂ := fun t ↦ if t = 1 / 4 then 1 else 0
    ContinuousAt X 0 ∧ spectralMeasure X (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))) atTop
        (𝓝 (X (1 / 4))) := by
  intro X
  have hcont : ContinuousAt X 0 := by
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    exact (ite_eq_right ht.ne).symm
  have hμ : spectralMeasure X = 0 := by
    have h0 : (0 : Measure ℝ) = spectralMeasure X := Measure.eq_spectralMeasure 0 fun τ ↦ by
      simp [autocov_def, X]
    exact h0.symm
  have hsample (k : ℤ) : X (0 + (k : ℝ) / (2 * 1)) = 0 := by
    have hne : (0 : ℝ) + (k : ℝ) / (2 * 1) ≠ 1 / 4 := fun h ↦ by
      have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
      omega
    simp only [X, ite_eq_right hne]
  refine ⟨hcont, by simp [hμ], fun hlim ↦ ?_⟩
  simp only [hsample, smul_zero, Finset.sum_const_zero] at hlim
  have hEq := tendsto_nhds_unique tendsto_const_nhds hlim
  simp [X] at hEq

/-- Sharpness of `ContinuousAt X 0` in `IsInnerStationary.tendsto_sum_sinc`: the orthonormal
family `t ↦ δ_t` in `ℓ²(ℝ)` is stationary with vanishing spectral measure (its autocovariance is
discontinuous), yet `X (1 / 4)` is orthogonal to every sample `X (k / 2)`. -/
example :
    let X : ℝ → lp (fun _ : ℝ ↦ ℂ) 2 := fun t ↦ lp.single 2 t (1 : ℂ)
    IsInnerStationary ℂ X ∧ spectralMeasure X (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))) atTop
        (𝓝 (X (1 / 4))) := by
  intro X
  have hinner (s t : ℝ) : ⟪X s, X t⟫_ℂ = if s = t then 1 else 0 := by
    simp only [X, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs with h <;> simp
  have hstat : IsInnerStationary ℂ X := isInnerStationary_iff.mpr fun s t ↦ by
    rw [hinner, hinner]
    have : s = t ↔ (0 : ℝ) = t - s := by constructor <;> intro h <;> linarith
    simp [this]
  have hμ : spectralMeasure X = 0 := by
    rw [spectralMeasure_def]
    refine bochnerMeasure_eq_zero_of_not fun ⟨hcont, _⟩ ↦ ?_
    have h0 := congr_fun (hcont.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const
      (g := fun _ ↦ 0) fun τ hτ ↦ by
        simp [autocov_def, hinner, neg_eq_zero.not.mpr hτ, eq_comm]) 0
    rw [neg_zero, autocov_def, hinner, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  refine ⟨hstat, by simp [hμ], fun hlim ↦ ?_⟩
  have horth (N : ℕ) : ⟪X (1 / 4), ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (1 / 4 : ℝ) ≠ 0 + (k : ℝ) / (2 * 1) := fun h ↦ by
      have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
      omega
    rw [inner_smul_right, hinner, ite_eq_right hne, mul_zero]
  have hproj := ((innerSL ℂ (X (1 / 4))).continuous.tendsto _).comp hlim
  simp only [Function.comp_def, innerSL_apply_apply, horth] at hproj
  have hEq := tendsto_nhds_unique tendsto_const_nhds hproj
  rw [hinner, ite_eq_left rfl] at hEq
  exact zero_ne_one hEq

/-- Positive check: any tone `t ↦ exp (2 π i ν t) • z` with frequency `|ν| < W` lies in the open
band `(-W, W)` and is reconstructed by `IsInnerStationary.tendsto_sum_sinc`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {W ν : ℝ} (hν : |ν| < W)
    (z : E) (α t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) •
          (cexp (2 * π * ν * ((α + k / (2 * W) : ℝ) : ℂ) * I) • z)) atTop
      (𝓝 (cexp (2 * π * ν * t * I) • z)) := by
  let X : ℝ → E := fun s ↦ cexp (2 * π * ν * s * I) • z
  have hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0 := by
    rw [spectralMeasure_exp_smul, smul_apply, Measure.dirac_apply' _
      measurableSet_Ioo.compl, Set.indicator_of_notMem, smul_zero]
    simp [abs_lt.mp hν]
  exact (isInnerStationary_exp_smul ν z).tendsto_sum_sinc
    (by unfold X; fun_prop : Continuous X).continuousAt hband α t

/-- Positive check: the exponential family `t ↦ (ξ ↦ exp (2 π i t ξ))` in `L²` of Lebesgue measure
restricted to `(-W, W)` has autocovariance `2 W sinc (2 π W τ)` and is reconstructed by
`IsInnerStationary.tendsto_sum_sinc`. -/
example {W : ℝ} (hW : 0 < W) (α t : ℝ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (-W) W)
    let _ : IsFiniteMeasure μ := ⟨by simp⟩
    let X : ℝ → Lp ℂ 2 μ := fun s ↦ μ.expLp (2 * π * s)
    (∀ τ : ℝ, autocov X τ = ((2 * W * Real.sinc (2 * π * W * τ) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) atTop
        (𝓝 (X t)) := by
  intro μ _ X
  have hstat : IsInnerStationary ℂ X := μ.isInnerStationary_expLp
  have hcov (τ : ℝ) : autocov X τ = ((2 * W * Real.sinc (2 * π * W * τ) : ℝ) : ℂ) := by
    rw [autocov_def, Measure.inner_expLp_two_pi_mul, sub_zero]
    dsimp only [μ]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hF := (fourier_indicator_Icc_eq_intervalIntegral (by linarith : -W ≤ W)
      (1 : ℝ → ℂ) (-τ)).symm.trans (fourier_indicator_Icc_one (by linarith : -W ≤ W) (-τ))
    have hcongr : ∫ ξ in (-W)..W, cexp (2 * π * ξ * τ * I) =
        ∫ ξ in (-W)..W, cexp (↑(-2 * π * ξ * (-τ)) * I) • (1 : ℝ → ℂ) ξ :=
      intervalIntegral.integral_congr fun ξ _ ↦ by
        simp only [Pi.one_apply, smul_eq_mul, mul_one]; congr 1; push_cast; ring
    rw [hcongr, hF]
    have harg : π * (W - -W) * -τ = -(2 * π * W * τ) := by ring
    rw [harg, Real.sinc_neg]
    simp [sub_neg_eq_add, ← two_mul]
  have hcont : ContinuousAt X 0 :=
    hstat.continuousAt_autocov_zero_iff.mp
      (by rw [funext hcov]; exact (by fun_prop : Continuous _).continuousAt)
  have hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0 := by
    rw [μ.spectralMeasure_expLp, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.compl_inter_self, measure_empty]
  exact ⟨hcov, hstat.tendsto_sum_sinc hcont hband α t⟩

end TauCeti
