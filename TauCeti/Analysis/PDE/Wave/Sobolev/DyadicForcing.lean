/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.DyadicForcing
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.PDE.Strichartz.HomogeneousSobolev
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series

/-!
# The retarded wave integral of a forcing term with square-summable dyadic blocks

On a nontrivial real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`,
`j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump function `φ`. For
wave-admissible pairs `(q, r)` and `(q₁, r₁)` with `r < ∞`, Hölder conjugates `p₁` and `r₁'` of
`q₁` and `r₁`, and `σ = γ + γ₁ - 1` the sum of their scaling-critical regularities minus one, the
retarded Duhamel integral `u(t) = ∫_{s < t} D⁻¹ sin((t - s)D) F(s) ds` of an integrable forcing
term `F : ℝ → L²(E)` satisfies the retarded Strichartz estimate in square-sum form

`‖u‖_{L^q_t L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ F‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`

(`ContDiffBump.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum_sq_rpow`).
This file treats forcing terms in the completion of the class defined by the right side: `F(s)` is
a tempered distribution at every time `s`, known only through its blocks `Gⱼ(s) = Pⱼ F(s)`, which
are `L²` functions integrable in time with

`∑ⱼ 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x} < ∞`.

It shows that the dyadic series of the retarded integrals of the blocks

`∑ⱼ ∫_{s < t} D⁻¹ sin((t - s)D) Gⱼ(s) ds`

converges in `L^q_t L^r_x` along the finite sets of scales, to some `U : ℝ → L^r`, with

`‖U‖_{L^q_t L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`

and `C` independent of `F`, and that `U` is the retarded integral of `F` when `F` is an integrable
`L²` forcing term whose retarded integral exists at almost every time. This holds at the pairs
`(q, r)` with `2 ≤ q < ∞` and `r < ∞`, the time exponent `2` in dimension `n ≥ 4` only
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq`),
and at the pairs `(∞, r)` with `2 ≤ r < ∞` and `γ = n / 2 - n / r` (in the `ContDiffBump`
namespace, `exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq`).

These are the `ℓ²` counterparts of the theorems of `TauCeti.Analysis.PDE.Wave.DyadicForcing`, where
the dyadic norms of the forcing are summed in `ℓ¹`. The `ℓ¹` class is contained in the `ℓ²` one, so
the forcing terms here are more general, at the price of `r < ∞`, where the Littlewood–Paley square
function is bounded, and of convergence in mixed norm only. They are the forcing counterparts of the
evolutions of data in the homogeneous Sobolev spaces `\dot H^γ`
(`TauCeti.Analysis.PDE.Wave.Sobolev.Data`).

## The argument

The blocks are almost orthogonal and bounded in mixed norm uniformly in the scale: there are `L`
and `K` such that `‖Pₖ Gⱼ‖_{L^{p₁}_t L^{r₁'}_x}` vanishes unless `|k - j| < L` and is at most
`K ‖Gⱼ‖_{L^{p₁}_t L^{r₁'}_x}` (in the namespace `TemperedDistribution`,
`exists_eLpNorm_eLpNorm_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock`).
So for a finite set `t` of scales the weighted blocks of `∑_{j ∈ t} Gⱼ` are dominated by the
discrete convolution of the kernel `K 2^{dσ}`, `|d| < L`, with the weighted norms of the `Gⱼ`,
`j ∈ t`, and Young's inequality (`DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le'`) turns
the square-sum estimate for the integrable forcing term `∑_{j ∈ t} Gⱼ` into

`‖∑_{j ∈ t} ∫_{s < t'} D⁻¹ sin((t' - s)D) Gⱼ(s) ds‖_{L^q_{t'} L^r_x}`
`  ≤ K' (∑_{j ∈ t} 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`.

A series whose partial sums obey such a bound converges in mixed norm
(`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow`). For an `L²` forcing
term `f`, the blocks of `f - ∑_{j ∈ s} Gⱼ` are those of the `Gⱼ` with `j ∉ s`
(`ContDiffBump.fourierMultiplierCLM_sub_sum_eq_sum_sdiff`), so the same domination bounds the
retarded integral of `f` minus the partial sum over `s` by the tail of the square sum outside `s`,
and the limit is the retarded integral of `f`.

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq`:
  the dyadic series of the retarded integrals of square-summable blocks converges, with the
  retarded Strichartz estimate in square-sum form, at the pairs with `2 ≤ q < ∞` and `r < ∞`.
* `exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq` in the
  namespace `ContDiffBump`: the same at the pairs `(∞, r)` with `r < ∞`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Sections 2.2 and 8.2.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TauCeti TemperedDistribution
open scoped ENNReal NNReal SchwartzMap DiscreteConvolution

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- Let `xⱼ : ℝ → L²` be families whose images under a multiplier `Pₖ` vanish in mixed norm unless
`|k - j| < L` and cost at most the factor `K` otherwise. For a finite set `t ⊆ A` of scales, the
weighted mixed norm `2^{kσ} ‖∑_{j ∈ t} Pₖ xⱼ‖_{L^{p₁}_s L^{r₁'}_x}` is at most the discrete
convolution at `k` of the kernel `K 2^{dσ}`, `|d| < L`, with the weighted mixed norms
`2^{jσ} ‖xⱼ‖_{L^{p₁}_s L^{r₁'}_x}`, `j ∈ A`. -/
private theorem ofReal_mul_eLpNorm_eLpNorm_sum_le_addRingConvolution {p₁ r₁' : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hr₁' : 1 ≤ r₁') (σ : ℝ) {L : ℕ} {K : ℝ≥0∞} {k : ℤ}
    {m : Lp ℂ ∞ (volume : Measure E)} {x : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)}
    (hx : ∀ j, AEStronglyMeasurable (x j))
    (hfar : ∀ j : ℤ, k ∉ Finset.Ioo (j - L) (j + L) →
      eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ m (x j s)) r₁' volume) p₁ volume = 0)
    (hnear : ∀ j,
      eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ m (x j s)) r₁' volume) p₁ volume ≤
        K * eLpNorm (fun s ↦ eLpNorm (x j s) r₁' volume) p₁ volume)
    (t : Finset ℤ) {A : Set ℤ} (htA : (t : Set ℤ) ⊆ A) :
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * eLpNorm (fun s ↦
        eLpNorm (⇑(∑ j ∈ t, Lp.fourierMultiplierCLM ℂ m (x j s))) r₁' volume) p₁ volume ≤
      ((((Finset.Ioo (-(L : ℤ)) L : Finset ℤ) : Set ℤ).indicator
          fun d ↦ K * ENNReal.ofReal (((2 : ℝ) ^ d) ^ σ)) ⋆ᵣ₊
        A.indicator fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (x j s) r₁' volume) p₁ volume) k := by
  set N : ℤ → ℝ≥0∞ := fun j ↦
    eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ m (x j s)) r₁' volume) p₁ volume
  have hPx (j : ℤ) : AEStronglyMeasurable fun s ↦ Lp.fourierMultiplierCLM ℂ m (x j s) :=
    (Lp.fourierMultiplierCLM ℂ m).continuous.comp_aestronglyMeasurable (hx j)
  -- Minkowski's inequality in `L^{r₁'}_x` at each time, then in `L^{p₁}_s`.
  have hmink : eLpNorm (fun s ↦ eLpNorm (⇑(∑ j ∈ t, Lp.fourierMultiplierCLM ℂ m (x j s)))
      r₁' volume) p₁ volume ≤ ∑ j ∈ t, N j := by
    calc _ ≤ eLpNorm (∑ j ∈ t, fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ m (x j s)) r₁' volume)
          p₁ volume := by
          have hsum : AEStronglyMeasurable
              (fun s ↦ ∑ j ∈ t, Lp.fourierMultiplierCLM ℂ m (x j s)) :=
            t.aestronglyMeasurable_fun_sum fun j _ ↦ hPx j
          refine eLpNorm_mono_eNorm (hsum.aemeasurable_eLpNorm_Lp .rfl r₁').aestronglyMeasurable
            fun s ↦ ?_
          simp only [eNorm_eq_self, Finset.sum_apply]
          rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)]
          exact eLpNorm_sum_le hr₁'
      _ ≤ ∑ j ∈ t, N j := eLpNorm_sum_le hp₁
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * eLpNorm (fun s ↦
        eLpNorm (⇑(∑ j ∈ t, Lp.fourierMultiplierCLM ℂ m (x j s))) r₁' volume) p₁ volume
      ≤ ∑ j ∈ t, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * N j := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right hmink _
    _ = ∑' j, (t : Set ℤ).indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * N j) j :=
        sum_eq_tsum_indicator _ _
    _ ≤ _ := tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ t
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 hj), Set.indicator_of_mem (htA hj)]
    by_cases hd : k - j ∈ Finset.Ioo (-(L : ℤ)) L
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hd)]
      calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * N j
          = ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ σ) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
              N j := by
            rw [← TauCeti.ofReal_zpow_add_rpow two_pos, sub_add_cancel]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k - j)) ^ σ) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
              (K * eLpNorm (fun s ↦ eLpNorm (x j s) r₁' volume) p₁ volume) := by
            gcongr
            exact hnear j
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (by exact_mod_cast hd), zero_mul]
      have hk : k ∉ Finset.Ioo (j - L) (j + L) := fun hk ↦ hd (by
        simp only [Finset.mem_Ioo] at hk ⊢
        omega)
      exact le_of_eq (by simp only [N, hfar j hk, mul_zero])
  · rw [Set.indicator_of_notMem (by exact_mod_cast hj)]
    exact zero_le

/-- **Forcing terms made of blocks.** Under the square-sum retarded estimate
`‖u‖_{L^q_t L^r_x} ≤ C (∑ₖ 2^{2kσ} ‖Pₖ F‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}` for integrable `L²` forcing
terms `F`, there is `K < ∞` such that the following holds for every family of blocks
`Gⱼ(s) = Pⱼ F(s)`, integrable in time. If an integrable forcing term `H` has, at every scale `k`,
the block `Pₖ H = ∑_{j ∈ tₖ} Pₖ Gⱼ` for some finite sets `tₖ ⊆ A` of scales, then its retarded
integral has mixed norm at most `K (∑_{j ∈ A} 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`. -/
private theorem exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_of_eq_sum
    {q r p₁ r₁' : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hr₁' : 1 ≤ r₁') {σ : ℝ}
    (hC : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (F s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (F s)) r₁' volume) p₁
              volume) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∀ (H : ℝ → Lp ℂ 2 (volume : Measure E)) (A : Set ℤ) (t : ℤ → Finset ℤ), Integrable H →
        (∀ k, (t k : Set ℤ) ⊆ A) →
        (∀ k s, Lp.fourierMultiplierCLM ℂ (m k) (H s) =
          ∑ j ∈ t k, Lp.fourierMultiplierCLM ℂ (m k) (G j s)) →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (H s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          K * (∑' j, A.indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) j ^ 2) ^ (2⁻¹ : ℝ) := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨L, K₀, hLK⟩ :=
    exists_eLpNorm_eLpNorm_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock (G := ℂ) φ
  set c : ℤ → ℝ≥0∞ := ((Finset.Ioo (-(L : ℤ)) L : Finset ℤ) : Set ℤ).indicator
    fun d ↦ (K₀ : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ d) ^ σ)
  have hc : ∑' d, c d ≠ ∞ := by
    rw [← sum_eq_tsum_indicator]
    exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨C * ∑' d, c d, ENNReal.mul_ne_top ENNReal.coe_ne_top hc,
    fun m hm F G hG hint H A t hH htA hHt ↦ ?_⟩
  -- Only the blocks `Pₖ` with `|k - j| < L` see `Gⱼ`, and each costs at most the factor `K₀`.
  have hblock (j k : ℤ) := hLK (p := p₁) hr₁' (hint j).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ⟨F s, hG j s⟩) (hm k)
  refine (hC m hm H hH).trans ?_
  calc (C : ℝ≥0∞) * (∑' k : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) *
        eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m k) (H s)) r₁' volume) p₁
          volume) ^ 2) ^ (2⁻¹ : ℝ)
      ≤ C * (∑' k, (c ⋆ᵣ₊ A.indicator fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) k ^ 2) ^ (2⁻¹ : ℝ) := by
        gcongr with k
        simp only [hHt k, ← map_sum]
        simp only [map_sum]
        exact ofReal_mul_eLpNorm_eLpNorm_sum_le_addRingConvolution hp₁ hr₁' σ
          (fun j ↦ (hint j).aestronglyMeasurable) (fun j ↦ (hblock j k).1)
          (fun j ↦ (hblock j k).2) (t k) (htA k)
    _ ≤ C * ((∑' d, c d) * (∑' j, A.indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) j ^ 2) ^ (2⁻¹ : ℝ)) := by
        gcongr
        exact DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le' _ _
    _ = _ := (mul_assoc ..).symm

/-- **Summation of square-summable blocks.** If the retarded Duhamel integrals of integrable `L²`
forcing terms satisfy the square-sum estimate
`‖u‖_{L^q_t L^r_x} ≤ C (∑ₖ 2^{2kσ} ‖Pₖ F‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`, then for a forcing term `F`
given by blocks `Gⱼ(s) = Pⱼ F(s)` in `L²`, integrable in time, with
`∑ⱼ 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x} < ∞`, the series of the retarded integrals of the `Gⱼ`
converges in mixed norm, with the same estimate up to a constant, and its sum is the retarded
integral of `F` when `F` is an integrable `L²` forcing term whose retarded integral exists at almost
every time. -/
private theorem exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_sq
    {q r p₁ r₁' : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hr₁' : 1 ≤ r₁') {σ : ℝ}
    (hC : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (F s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (F s)) r₁' volume) p₁
              volume) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ C' : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2 ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C' * (∑' j : ℤ, (ENNReal.ofReal
          (((2 : ℝ) ^ j) ^ σ) * eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2) ^
            (2⁻¹ : ℝ) ∧
        ∀ f : ℝ → Lp ℂ 2 (volume : Measure E), Integrable f → (∀ s, (f s : 𝓢'(E, ℂ)) = F s) →
          (∀ᵐ t, IntegrableOn (fun τ ↦ waveSinPropagator ℂ (t - τ) (f τ)) (Set.Iio t)) →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (f τ)) := by
  obtain ⟨K, hK, hKH⟩ :=
    φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_of_eq_sum hp₁ hr₁' hC
  refine ⟨K.toNNReal, fun F G hG hint hS ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦ (φ.memLp_ofReal_littlewoodPaley j ∞).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞).coeFn_toLp
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  -- The retarded integrands of the blocks are integrable, so the partial sums of the series are
  -- the retarded integrals of the partial sums of the blocks.
  have hint' (j : ℤ) (t : ℝ) : Integrable fun τ ↦ waveSinPropagator ℂ (t - τ) (G j τ) :=
    integrable_waveSinPropagator_sub_apply (hint j)
      (φ.integrable_waveSinPropagator_apply_of_eq_homogeneousLittlewoodPaleyBlock (hint j)
        fun s ↦ ⟨F s, hG j s⟩) t
  have hsum (s : Finset ℤ) (t : ℝ) :
      ∑ j ∈ s, ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ) =
        ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (∑ j ∈ s, G j τ) := by
    rw [← integral_finsetSum s fun j _ ↦ (hint' j t).integrableOn]
    simp only [map_sum]
  obtain ⟨U, hlim, hle, hU⟩ := exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow hq
    (g := fun j t ↦ ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))
    (fun j ↦ aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
      (hint j).aestronglyMeasurable) hK hS fun s ↦ by
        simp only [hsum]
        exact hKH m hm F G hG hint _ _ (fun _ ↦ s) (integrable_finsetSum s fun j _ ↦ hint j)
          (fun _ ↦ subset_rfl) fun k τ ↦ map_sum _ _ _
  refine ⟨U, hlim, hle, fun f hf hfF hfi ↦ hU _
    (aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub hf.aestronglyMeasurable)
    fun s₀ ↦ ?_⟩
  -- The blocks `Gⱼ` are the `L²` blocks of `f`.
  have hGf (j : ℤ) (τ : ℝ) : G j τ = Lp.fourierMultiplierCLM ℂ (m j) (f τ) :=
    Lp.toTemperedDistribution_injective (by
      dsimp only
      rw [hG j τ, ← hfF τ, homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j)])
  -- At almost every time the difference is the retarded integral of `f - ∑_{j ∈ s₀} Gⱼ`.
  have hdiff : (fun t ↦ eLpNorm (⇑((∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (f τ)) -
      ∑ j ∈ s₀, ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) =ᵐ[volume]
      fun t ↦ eLpNorm ((∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ)
        (f τ - ∑ j ∈ s₀, G j τ) : Lp ℂ 2 (volume : Measure E))) r volume := by
    filter_upwards [hfi] with t ht
    rw [← integral_finsetSum s₀ fun j _ ↦ (hint' j t).integrableOn,
      ← integral_sub ht (integrable_finsetSum s₀ fun j _ ↦ (hint' j t).integrableOn)]
    simp only [map_sub, map_sum]
  rw [eLpNorm_congr_ae hdiff]
  exact hKH m hm F G hG hint _ _ (fun k ↦ Finset.Ioo (k - L) (k + L) \ s₀)
    (hf.sub (integrable_finsetSum s₀ fun j _ ↦ hint j))
    (fun k j hj ↦ (Finset.mem_sdiff.1 hj).2) fun k τ ↦
      φ.fourierMultiplierCLM_sub_sum_eq_sum_sdiff hm hL (fun j ↦ hGf j τ) k s₀

variable [Nontrivial E]

/-- **The retarded wave integral of a forcing term with square-summable blocks.** Let `E` be
nontrivial of dimension `n`, let `Pⱼ` be the homogeneous Littlewood–Paley blocks built from `φ`,
let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞` and `r < ∞`,
and let `(q₁, r₁)` be wave-admissible with `2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`,
where the time exponent `2` is allowed, on either side or on both, in dimension `n ≥ 4`. Put
`γ = n / 2 - n / r - 1 / q` and `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that the following
holds for every family `F(s)` of tempered distributions whose blocks `Gⱼ(s) = Pⱼ F(s)` are `L²`
functions, integrable in time, with `∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x} < ∞`: the
dyadic series `∑ⱼ ∫_{s < t} D⁻¹ sin((t - s)D) Gⱼ(s) ds` converges in `L^q_t L^r_x` to some
`U : ℝ → L^r`, with

`‖U‖_{L^q_t L^r_x} ≤ C (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`,

and if `F` is an integrable forcing term `f : ℝ → L²(E)` whose retarded integral exists at almost
every time, then `U(t) = ∫_{s < t} D⁻¹ sin((t - s)D) f(s) ds` for almost every `t`. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq
    {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 2 ≤ q) (hq_top : q ≠ ∞) (hr_top : r ≠ ∞)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2 ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2) ^ (2⁻¹ : ℝ) ∧
        ∀ f : ℝ → Lp ℂ 2 (volume : Measure E), Integrable f → (∀ s, (f s : 𝓢'(E, ℂ)) = F s) →
          (∀ᵐ t, IntegrableOn (fun τ ↦ waveSinPropagator ℂ (t - τ) (f τ)) (Set.Iio t)) →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (f τ)) :=
  φ.exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_sq
    (one_le_two.trans hq) (ENNReal.HolderConjugate.one_le p₁ q₁)
    (ENNReal.HolderConjugate.one_le r₁' r₁)
    (φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum_sq_rpow
      (p₁ := p₁) (r₁' := r₁') hq hq_top hr_top hqr hq2 hq₁ hqr₁ hq₁2)

/-- **The retarded wave integral of a forcing term with square-summable blocks, at the pairs
`(∞, r)`.** Let `E` be nontrivial of dimension `n`, let `Pⱼ` be the homogeneous Littlewood–Paley
blocks built from `φ`, let `2 ≤ r < ∞` and `γ = n / 2 - n / r`. Let `(q₁, r₁)` be wave-admissible
with `2 ≤ q₁ ≤ ∞` and `2 ≤ r₁`, with Hölder conjugates `p₁` and `r₁'`, where `q₁ = 2` only in
dimension `n ≥ 4`, and put `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that the following
holds for every family `F(s)` of tempered distributions whose blocks `Gⱼ(s) = Pⱼ F(s)` are `L²`
functions, integrable in time, with `∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x} < ∞`: the
dyadic series `∑ⱼ ∫_{s < t} D⁻¹ sin((t - s)D) Gⱼ(s) ds` converges in `L^∞_t L^r_x` to some
`U : ℝ → L^r`, with

`‖U‖_{L^∞_t L^r_x} ≤ C (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}_t L^{r₁'}_x})^{1/2}`,

and if `F` is an integrable forcing term `f : ℝ → L²(E)` whose retarded integral exists at almost
every time, then `U(t) = ∫_{s < t} D⁻¹ sin((t - s)D) f(s) ds` for almost every `t`. At `r = 2` the
weight is `2^{j(γ₁ - 1)}`, and the estimate bounds `‖U(t)‖₂` uniformly in time. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 ≤ r) (hr_top : r ≠ ∞) {p₁ q₁ r₁ r₁' : ℝ≥0∞}
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2 ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) ∞ volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2) ^ (2⁻¹ : ℝ) ∧
        ∀ f : ℝ → Lp ℂ 2 (volume : Measure E), Integrable f → (∀ s, (f s : 𝓢'(E, ℂ)) = F s) →
          (∀ᵐ t, IntegrableOn (fun τ ↦ waveSinPropagator ℂ (t - τ) (f τ)) (Set.Iio t)) →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (f τ)) :=
  φ.exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_sq le_top
    (ENNReal.HolderConjugate.one_le p₁ q₁) (ENNReal.HolderConjugate.one_le r₁' r₁)
    (φ.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum_sq_rpow
      (p₁ := p₁) (r₁' := r₁') hr hr_top hq₁ hr₁ hqr₁ hq₁2)

end ContDiffBump
