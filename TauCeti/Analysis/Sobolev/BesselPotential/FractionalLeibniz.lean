/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Paraproduct
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.LittlewoodPaley.Synthesis
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.LpSeminorm.SquareSum

/-!
# The fractional Leibniz rule in `Lᵖ`

Let `V` be a finite-dimensional real inner product space, `F` a complex Hilbert space, `s > 0` and
`1 < p < ∞`. Write `J^s` for the Bessel potential, the Fourier multiplier with symbol
`(1 + ‖ξ‖ ^ 2) ^ (s / 2)`, so that `H^{s,p}` is normed by `‖J^s u‖_p`. This file proves the
**fractional Leibniz rule**, or **Kato–Ponce inequality**: there is a constant `C` with

`‖J^s (f g)‖_p ≤ C (‖f‖_∞ ‖J^s g‖_p + ‖J^s f‖_p ‖g‖_∞)`

for all Schwartz functions `f : V → ℂ` and `g : V → F`
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`). Each factor carries the `s`
derivatives in turn while the other one enters only through its supremum. For `p = 2` this is the
tame product estimate `TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le`. For `p ≠ 2`
the Besov norms do not see `H^{s,p}`, and the estimate goes through the Littlewood–Paley square
function instead. Together with the bound `‖u‖_∞ ≤ C ‖J^s u‖_p` for `s > n / p`, it bounds
products in `H^{s,p}` for every order `s > n / p`, including the orders `0 < s < 1`, which
interpolation between integer orders does not reach
(`TemperedDistribution.MemSobolev.exists_memSobolev_complexBilin`).

## The argument

Let `Δₖ` be the Littlewood–Paley blocks of a bump function and `Sₖ = ∑_{i < k} Δᵢ` the
low-frequency truncations, on Schwartz functions (`SchwartzMap.littlewoodPaleyBlock`,
`SchwartzMap.littlewoodPaleyLowPass`). Since `S_{k+1} = Sₖ + Δₖ`, the products telescope:

`S_K f · S_K g = ∑_{k < K} hₖ`, `hₖ = Sₖ f · Δₖ g + Δₖ f · S_{k+1} g`.

* **Spectra.** Each term `hₖ` has spectrum in the ball of radius `2^k (2 φ.rOut)`, as a product of
  two functions with spectra in balls of radius `2^k φ.rOut`
  (`SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass`,
  `MeasureTheory.Lp.isVanishingOn_fourier_smul_closedBall`).
* **Sizes.** The truncations are bounded on `L^∞` uniformly in `k`
  (`SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le`), so
  `‖hₖ‖ ≤ A (‖f‖_∞ ‖Δₖ g‖ + ‖g‖_∞ ‖Δₖ f‖)` pointwise.
* **Synthesis.** Since `s > 0`, a finite sum of functions with spectra in dyadic balls is bounded in
  `H^{s,p}` by the `Lᵖ` norm of its weighted square function
  (`TauCeti.exists_besselPotential_sum_eq_and_eLpNorm_le_of_ball`). By the triangle inequality in
  `ℓ²`, the square function of the `hₖ` is at most `A ‖f‖_∞` times that of the `Δₖ g` plus
  `A ‖g‖_∞` times that of the `Δₖ f`, and the Littlewood–Paley characterization of `H^{s,p}` in
  `TauCeti.Analysis.Fourier.LittlewoodPaley.BesselPotential` bounds these by `‖J^s g‖_p` and
  `‖J^s f‖_p`. Positivity of `s` lets all terms be treated alike,
  without separating paraproducts with spectra in annuli from resonant terms.
* **The limit.** On the indices `K ≤ k < K'` the weight `2^{ks}` is at most `2^{-K} 2^{k(s+1)}`,
  so the same bound at the order `s + 1` makes `J^s (S_K f · S_K g)` a Cauchy sequence in `Lᵖ`. By
  Bony's decomposition `S_K f · S_K g → f g` as tempered distributions
  (`TemperedDistribution.tendsto_toTemperedDistribution_smul_of_littlewoodPaleyLowPass_eq`), so the
  limit is `J^s (f g)`.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.6
  and 2.8.
-/

public section

open scoped ENNReal NNReal SchwartzMap FourierTransform
open MeasureTheory Filter Metric TemperedDistribution Distribution Function Topology

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The `k`-th term `Sₖ f · Δₖ g + Δₖ f · S_{k+1} g` of the product `f g`, as an `L²` function. -/
private noncomputable def piece (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) (k : ℕ) :
    Lp F 2 (volume : Measure V) :=
  (SchwartzMap.littlewoodPaleyLowPass ℂ φ k f).toLp ∞ volume •
      (SchwartzMap.littlewoodPaleyBlock F φ k g).toLp 2 volume +
    (SchwartzMap.littlewoodPaleyBlock ℂ φ k f).toLp ∞ volume •
      (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g).toLp 2 volume

omit [CompleteSpace F] in
private theorem piece_ae_eq (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) (k : ℕ) :
    piece φ f g k =ᵐ[volume]
      fun x ↦ SchwartzMap.littlewoodPaleyLowPass ℂ φ k f x •
          SchwartzMap.littlewoodPaleyBlock F φ k g x +
        SchwartzMap.littlewoodPaleyBlock ℂ φ k f x •
          SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g x := by
  filter_upwards [Lp.coeFn_add
      ((SchwartzMap.littlewoodPaleyLowPass ℂ φ k f).toLp ∞ volume •
        (SchwartzMap.littlewoodPaleyBlock F φ k g).toLp 2 volume)
      ((SchwartzMap.littlewoodPaleyBlock ℂ φ k f).toLp ∞ volume •
        (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g).toLp 2 volume),
    Lp.coeFn_lpSMul (r := 2) ((SchwartzMap.littlewoodPaleyLowPass ℂ φ k f).toLp ∞ volume)
      ((SchwartzMap.littlewoodPaleyBlock F φ k g).toLp 2 volume),
    Lp.coeFn_lpSMul (r := 2) ((SchwartzMap.littlewoodPaleyBlock ℂ φ k f).toLp ∞ volume)
      ((SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g).toLp 2 volume),
    (SchwartzMap.littlewoodPaleyLowPass ℂ φ k f).coeFn_toLp ENNReal.top_ne_zero volume,
    (SchwartzMap.littlewoodPaleyBlock F φ k g).coeFn_toLp two_ne_zero volume,
    (SchwartzMap.littlewoodPaleyBlock ℂ φ k f).coeFn_toLp ENNReal.top_ne_zero volume,
    (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g).coeFn_toLp two_ne_zero volume]
    with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
  rw [piece, h₀, Pi.add_apply, h₁, h₂, Pi.smul_apply', Pi.smul_apply', h₃, h₄, h₅, h₆]

/-- **The spectrum of a term.** The Fourier transform of the `k`-th term vanishes outside the
closed ball of radius `2^k (2 φ.rOut)`. -/
private theorem isVanishingOn_fourier_piece (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ))
    (g : 𝓢(V, F)) (k : ℕ) :
    IsVanishingOn (𝓕 (piece φ f g k : 𝓢'(V, F)) : 𝓢'(V, F))
      (closedBall 0 (2 ^ k * (2 * φ.rOut)))ᶜ := by
  have hR : 0 ≤ (2 : ℝ) ^ k * φ.rOut := by positivity [φ.rOut_pos]
  have h₁ := Lp.isVanishingOn_fourier_smul_closedBall (r := 2)
    (u := (SchwartzMap.littlewoodPaleyLowPass ℂ φ k f).toLp ∞ volume)
    (v := (SchwartzMap.littlewoodPaleyBlock F φ k g).toLp 2 volume) hR hR
    (by simpa only [Lp.toTemperedDistribution_toLp_eq] using
      SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass φ (j := k) (n := k) (by omega) f)
    (by simpa only [Lp.toTemperedDistribution_toLp_eq] using
      SchwartzMap.isVanishingOn_fourier_littlewoodPaleyBlock φ k g)
  have h₂ := Lp.isVanishingOn_fourier_smul_closedBall (r := 2)
    (u := (SchwartzMap.littlewoodPaleyBlock ℂ φ k f).toLp ∞ volume)
    (v := (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g).toLp 2 volume) hR hR
    (by simpa only [Lp.toTemperedDistribution_toLp_eq] using
      SchwartzMap.isVanishingOn_fourier_littlewoodPaleyBlock φ k f)
    (by simpa only [Lp.toTemperedDistribution_toLp_eq] using
      SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass φ (n := k) le_rfl g)
  have hR' : (2 : ℝ) ^ k * φ.rOut + 2 ^ k * φ.rOut = 2 ^ k * (2 * φ.rOut) := by ring
  rw [add_zero, hR'] at h₁ h₂
  rw [piece, Lp.toTemperedDistribution_add, FourierAdd.fourier_add]
  exact h₁.add h₂

omit [CompleteSpace F] in
/-- **The terms are dominated by the blocks**, with the `L^∞` norms of the truncations. -/
private theorem ae_enorm_piece_le (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ)) (g : 𝓢(V, F))
    (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure V), ‖piece φ f g k x‖ₑ ≤
      eLpNorm (SchwartzMap.littlewoodPaleyLowPass ℂ φ k f) ∞ volume *
          ‖SchwartzMap.littlewoodPaleyBlock F φ k g x‖ₑ +
        eLpNorm (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g) ∞ volume *
          ‖SchwartzMap.littlewoodPaleyBlock ℂ φ k f x‖ₑ := by
  filter_upwards [piece_ae_eq φ f g k,
    ae_le_eLpNormEssSup (μ := volume) (f := SchwartzMap.littlewoodPaleyLowPass ℂ φ k f),
    ae_le_eLpNormEssSup (μ := volume) (f := SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g)]
    with x hx h₁ h₂
  rw [hx]
  calc ‖SchwartzMap.littlewoodPaleyLowPass ℂ φ k f x • SchwartzMap.littlewoodPaleyBlock F φ k g x +
        SchwartzMap.littlewoodPaleyBlock ℂ φ k f x •
          SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g x‖ₑ
      ≤ ‖SchwartzMap.littlewoodPaleyLowPass ℂ φ k f x‖ₑ *
            ‖SchwartzMap.littlewoodPaleyBlock F φ k g x‖ₑ +
          ‖SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g x‖ₑ *
            ‖SchwartzMap.littlewoodPaleyBlock ℂ φ k f x‖ₑ := by
        rw [← eNorm_smul, mul_comm, ← eNorm_smul]
        exact eNorm_add_le _ _
    _ ≤ _ := by
        gcongr
        exacts [h₁.trans eLpNormEssSup_le_eLpNorm_top, h₂.trans eLpNormEssSup_le_eLpNorm_top]

omit [CompleteSpace F] in
/-- **Telescoping.** The first `K` terms add up to `S_K f · S_K g`. -/
private theorem sum_piece_ae_eq (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ)) (g : 𝓢(V, F))
    (K : ℕ) :
    (∑ k ∈ Finset.range K, piece φ f g k : Lp F 2 volume) =ᵐ[volume]
      fun x ↦ SchwartzMap.littlewoodPaleyLowPass ℂ φ K f x •
        SchwartzMap.littlewoodPaleyLowPass F φ K g x := by
  induction K with
  | zero =>
    refine (Lp.coeFn_zero F 2 (volume : Measure V)).trans (Eventually.of_forall fun x ↦ ?_)
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range K, piece φ f g k) (piece φ f g K), ih,
      piece_ae_eq φ f g K] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    simp only [SchwartzMap.littlewoodPaleyLowPass_succ, add_apply, smul_add, add_smul]
    abel

/-- The first `K` terms add up to `S_K f · S_K g`, as tempered distributions. -/
private theorem coe_sum_piece (φ : ContDiffBump (0 : V)) (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) (K : ℕ) :
    ((∑ k ∈ Finset.range K, piece φ f g k : Lp F 2 volume) : 𝓢'(V, F)) =
      (((SchwartzMap.littlewoodPaleyLowPass ℂ φ K f).toLp ∞ volume •
        (SchwartzMap.littlewoodPaleyLowPass F φ K g).toLp ∞ volume : Lp F ∞ volume) :
          𝓢'(V, F)) := by
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 ?_
  filter_upwards [sum_piece_ae_eq φ f g K, Lp.coeFn_lpSMul (r := ∞)
      ((SchwartzMap.littlewoodPaleyLowPass ℂ φ K f).toLp ∞ volume)
      ((SchwartzMap.littlewoodPaleyLowPass F φ K g).toLp ∞ volume),
    (SchwartzMap.littlewoodPaleyLowPass ℂ φ K f).coeFn_toLp ENNReal.top_ne_zero volume,
    (SchwartzMap.littlewoodPaleyLowPass F φ K g).coeFn_toLp ENNReal.top_ne_zero volume]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', h₃, h₄]

/-- The weighted square function `(∑_{k ∈ t} (2^{kr} ‖Δₖ u(x)‖)²)^{1/2}` of a Schwartz function. -/
private noncomputable def sqFun (φ : ContDiffBump (0 : V)) (r : ℝ) (t : Finset ℕ) (u : 𝓢(V, F))
    (x : V) : ℝ≥0∞ :=
  (∑ k ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ r) *
    ‖SchwartzMap.littlewoodPaleyBlock F φ k u x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)

omit [CompleteSpace F] in
private theorem measurable_sqFun (φ : ContDiffBump (0 : V)) (r : ℝ) (t : Finset ℕ)
    (u : 𝓢(V, F)) : Measurable (sqFun φ r t u) :=
  (Finset.measurable_sum _ fun k _ ↦
    (measurable_const.mul
      (SchwartzMap.littlewoodPaleyBlock F φ k u).continuous.eNorm.measurable).pow_const
        2).pow_const _

/-- **The square function of the blocks is bounded by the Bessel-potential norm**, at every
weight `r`. -/
private theorem exists_eLpNorm_sqFun_le (φ : ContDiffBump (0 : V)) (r : ℝ) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : 𝓢(V, F)) (t : Finset ℕ), eLpNorm (sqFun φ r t u) p volume ≤
      C * eLpNorm (SchwartzMap.fourierMultiplierCLM F
        (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) u) p volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_tsum_inhomogeneousLittlewoodPaley_le_mul_eLpNorm_fourierMultiplierCLM
      (F := F) r hp hp_top
  refine ⟨C, fun u t ↦ (eLpNorm_mono_eNorm (measurable_sqFun φ r t u).aestronglyMeasurable
    fun x ↦ ?_).trans (hC u)⟩
  -- The weighted block `2^{kr} Δₖ` is the multiplier with symbol `2^{kr} ψₖ`.
  have hblk (k : ℕ) : ‖SchwartzMap.fourierMultiplierCLM F
      (fun ξ ↦ ((((2 : ℝ) ^ k) ^ r * φ.inhomogeneousLittlewoodPaley k ξ : ℝ) : ℂ)) u x‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ r) * ‖SchwartzMap.littlewoodPaleyBlock F φ k u x‖ₑ := by
    have hsym : (fun ξ ↦ ((((2 : ℝ) ^ k) ^ r * φ.inhomogeneousLittlewoodPaley k ξ : ℝ) : ℂ)) =
        ((((2 : ℝ) ^ k) ^ r : ℝ) : ℂ) • fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) := by
      funext ξ
      simp
    rw [hsym, SchwartzMap.fourierMultiplierCLM_smul
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k), smul_apply,
      smul_apply, eNorm_smul, Complex.eNorm_of_nonneg (by positivity),
      SchwartzMap.littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  simp only [eNorm_eq_self, sqFun, hblk]
  gcongr
  exact sum_le_tsum _

omit [CompleteSpace F] in
/-- **Tails of square functions.** On indices `k ≥ K` the weight `2^{ks}` is at most
`2^{-K} 2^{k(s+1)}`. -/
private theorem sqFun_le_of_le (φ : ContDiffBump (0 : V)) (s : ℝ) {t : Finset ℕ} {K : ℕ}
    (ht : ∀ k ∈ t, K ≤ k) (u : 𝓢(V, F)) (x : V) :
    sqFun φ s t u x ≤ ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ * sqFun φ (s + 1) t u x := by
  rw [sqFun, sqFun, ← ENNReal.sum_mul_sq_rpow_inv_two]
  simp_rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹)]
  gcongr with k hk
  have hK : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (ht k hk)
  calc ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ k) ^ s * 1 := (mul_one _).symm
    _ ≤ ((2 : ℝ) ^ k) ^ s * (((2 : ℝ) ^ K)⁻¹ * 2 ^ k) := by
        gcongr
        exact (one_le_inv_mul₀ (by positivity)).2 hK
    _ = ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ k) ^ (s + 1) := by
        rw [Real.rpow_add_one (by positivity)]
        ring

/-- **The square function of the terms**, pointwise: with `A` the `L¹` norm of the kernel of the
truncations, it is at most `A ‖f‖_∞ S_t g + A ‖g‖_∞ S_t f` almost everywhere, where `S_t` is the
weighted square function over `t`. -/
private theorem ae_rpow_sum_piece_le (φ : ContDiffBump (0 : V)) (s : ℝ) (f : 𝓢(V, ℂ))
    (g : 𝓢(V, F)) (t : Finset ℕ) :
    ∀ᵐ x ∂(volume : Measure V),
      (∑ k ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ‖piece φ f g k x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) ≤
        ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm f ∞ volume *
            sqFun φ s t g x +
          ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm g ∞ volume *
            sqFun φ s t f x := by
  set α := ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm f ∞ volume
  set β := ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm g ∞ volume
  filter_upwards [ae_all_iff.2 fun k ↦ ae_enorm_piece_le φ f g k] with x hx
  calc (∑ k ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ‖piece φ f g k x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)
      ≤ (∑ k ∈ t, (α * (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
            ‖SchwartzMap.littlewoodPaleyBlock F φ k g x‖ₑ) +
          β * (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
            ‖SchwartzMap.littlewoodPaleyBlock ℂ φ k f x‖ₑ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simp_rw [ENNReal.rpow_two, one_div]
        gcongr with k
        calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ‖piece φ f g k x‖ₑ
            ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
                (eLpNorm (SchwartzMap.littlewoodPaleyLowPass ℂ φ k f) ∞ volume *
                    ‖SchwartzMap.littlewoodPaleyBlock F φ k g x‖ₑ +
                  eLpNorm (SchwartzMap.littlewoodPaleyLowPass F φ (k + 1) g) ∞ volume *
                    ‖SchwartzMap.littlewoodPaleyBlock ℂ φ k f x‖ₑ) := by
              gcongr
              exact hx k
          _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
                (α * ‖SchwartzMap.littlewoodPaleyBlock F φ k g x‖ₑ +
                  β * ‖SchwartzMap.littlewoodPaleyBlock ℂ φ k f x‖ₑ) := by
              gcongr
              · exact SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le φ k f
              · exact SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le φ (k + 1) g
          _ = _ := by ring
    _ ≤ _ := ENNReal.Lp_add_le _ _ _ one_le_two
    _ = α * sqFun φ s t g x + β * sqFun φ s t f x := by
        simp_rw [ENNReal.rpow_two, one_div, ENNReal.sum_mul_sq_rpow_inv_two, sqFun]

/-- **Finite sums of the terms.** For `s > 0`, the Bessel potential
`J^s ∑_{k ∈ t} (Sₖ f · Δₖ g + Δₖ f · S_{k+1} g)` is an `L²` function whose `Lᵖ` norm is at most
`C (‖f‖_∞ ‖S_t g‖_p + ‖g‖_∞ ‖S_t f‖_p)`, with `S_t` the weighted square functions over `t`. -/
private theorem exists_besselPotential_sum_piece_eq_and_eLpNorm_le (φ : ContDiffBump (0 : V))
    {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) (t : Finset ℕ),
      ∃ G : Lp F 2 (volume : Measure V),
        besselPotential V F s (∑ k ∈ t, (piece φ f g k : 𝓢'(V, F))) = G ∧
        eLpNorm G p volume ≤ C * (eLpNorm f ∞ volume * eLpNorm (sqFun φ s t g) p volume +
          eLpNorm g ∞ volume * eLpNorm (sqFun φ s t f) p volume) := by
  -- The terms have spectra in the balls of radii `2^k (2 φ.rOut)`.
  obtain ⟨C₀, hC₀⟩ :=
    exists_besselPotential_sum_eq_and_eLpNorm_le_of_ball (V := V) (F := F) hs (2 * φ.rOut) hp hp_top
  set A : ℝ := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨C₀ * A.toNNReal, fun f g t ↦ ?_⟩
  obtain ⟨G, hG, hGn⟩ := hC₀ (piece φ f g) t fun k _ ↦ isVanishingOn_fourier_piece φ f g k
  refine ⟨G, hG, hGn.trans ?_⟩
  have hmeas : AEStronglyMeasurable (fun x ↦
      (∑ k ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ‖piece φ f g k x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
      volume :=
    ((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (aemeasurable_const.mul (Lp.aestronglyMeasurable _).eNorm).pow_const 2).pow_const
        _).aestronglyMeasurable
  calc (C₀ : ℝ≥0∞) * eLpNorm (fun x ↦
        (∑ k ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * ‖piece φ f g k x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
          p volume
      ≤ C₀ * eLpNorm (fun x ↦ ENNReal.ofReal A * eLpNorm f ∞ volume * sqFun φ s t g x +
          ENNReal.ofReal A * eLpNorm g ∞ volume * sqFun φ s t f x) p volume := by
        gcongr 1
        refine eLpNorm_mono_eNorm_ae hmeas ((ae_rpow_sum_piece_le φ s f g t).mono fun x hx ↦ ?_)
        simpa only [eNorm_eq_self] using hx
    _ ≤ C₀ * (ENNReal.ofReal A * eLpNorm f ∞ volume * eLpNorm (sqFun φ s t g) p volume +
          ENNReal.ofReal A * eLpNorm g ∞ volume * eLpNorm (sqFun φ s t f) p volume) := by
        gcongr 1
        refine (eLpNorm_add_le hp.le).trans_eq ?_
        rw [eLpNorm_const_mul_ennreal_of_pos (by positivity),
          eLpNorm_const_mul_ennreal_of_pos (by positivity)]
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.ofReal]
        ring

/-- **The limit.** Let `Gₖ ∈ L²` be bounded in `Lᵖ` by `M`, with `‖G_{K'} - G_K‖_p ≤ 2^{-K} B` for
`K ≤ K'`. If the `Gₖ` converge to a Schwartz function `w` as tempered distributions, then
`‖w‖_p ≤ M`: the `Gₖ` are a Cauchy sequence in `Lᵖ`, whose limit is `w`. -/
private theorem eLpNorm_le_of_tendsto_toTemperedDistribution {p : ℝ≥0∞} (hp : 1 ≤ p)
    {G : ℕ → Lp F 2 (volume : Measure V)} {w : 𝓢(V, F)} {M B : ℝ≥0∞} (hM : M ≠ ∞)
    (hB : B ≠ ∞) (hGM : ∀ K, eLpNorm (G K) p volume ≤ M)
    (hGB : ∀ K K', K ≤ K' →
      eLpNorm (G K' - G K : Lp F 2 volume) p volume ≤ ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ * B)
    (hT : Tendsto (fun K ↦ (G K : 𝓢'(V, F))) atTop (𝓝 (w : 𝓢'(V, F)))) :
    eLpNorm w p volume ≤ M := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hmem (K : ℕ) : MemLp (G K) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 ((hGM K).trans_lt hM.lt_top)
  set H : ℕ → Lp F p (volume : Measure V) := fun K ↦ (hmem K).toLp (G K)
  have hHsub (K K' : ℕ) (h : K ≤ K') : ‖H K' - H K‖ ≤ ((2 : ℝ) ^ K)⁻¹ * B.toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (((hmem K').coeFn_toLp.sub (hmem K).coeFn_toLp).trans (Lp.coeFn_sub (G K') (G K)).symm))]
    calc _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ * B).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) (hGB K K' h)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hanti {N n : ℕ} (h : N ≤ n) : ((2 : ℝ) ^ n)⁻¹ * B.toReal ≤ ((2 : ℝ) ^ N)⁻¹ * B.toReal := by
    gcongr
    exact one_le_two
  have hcauchy : CauchySeq H := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ ((2 : ℝ) ^ N)⁻¹ * B.toReal)
      (fun n m N hn hm ↦ ?_) ?_
    · rcases le_total n m with h | h
      · rw [dist_comm, dist_eq_norm]
        exact (hHsub n m h).trans (hanti hn)
      · rw [dist_eq_norm]
        exact (hHsub m n h).trans (hanti hm)
    · simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul_const B.toReal
  obtain ⟨H₀, hH⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- The limit in `Lᵖ` is also the limit in `𝓢'`, which is `w`.
  have hcoe : (H₀ : 𝓢'(V, F)) = (w : 𝓢'(V, F)) := by
    refine tendsto_nhds_unique
      (((Lp.toTemperedDistributionCLM F volume p).continuous.tendsto H₀).comp hH) ?_
    refine hT.congr fun K ↦ ?_
    simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply]
    exact Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 (hmem K).coeFn_toLp.symm
  have hw : H₀ = w.toLp p volume :=
    Lp.toTemperedDistribution_injective (hcoe.trans (Lp.toTemperedDistribution_toLp_eq w).symm)
  rw [← eLpNorm_congr_ae (w.coeFn_toLp (zero_lt_one.trans_le hp).ne' volume), ← Lp.eNorm_def, ← hw]
  refine le_of_tendsto' ((continuous_eNorm.tendsto H₀).comp hH) fun K ↦ ?_
  rw [Function.comp_apply, Lp.eNorm_def, eLpNorm_congr_ae (hmem K).coeFn_toLp]
  exact hGM K

omit [CompleteSpace F] in
/-- The square function over `K ≤ k < K'` at weight `s` is at most `2^{-K}` times that at weight
`s + 1`. -/
private theorem eLpNorm_sqFun_Ico_le (φ : ContDiffBump (0 : V)) (s : ℝ) (p : ℝ≥0∞) (u : 𝓢(V, F))
    (K K' : ℕ) : eLpNorm (sqFun φ s (Finset.Ico K K') u) p volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ * eLpNorm (sqFun φ (s + 1) (Finset.Ico K K') u) p volume := by
  rw [← eLpNorm_const_mul_ennreal (measurable_sqFun φ (s + 1) _ u).aestronglyMeasurable]
  refine eLpNorm_mono_eNorm (measurable_sqFun φ s _ u).aestronglyMeasurable fun x ↦ ?_
  simp only [eNorm_eq_self]
  exact sqFun_le_of_le φ s (fun k hk ↦ (Finset.mem_Ico.1 hk).1) u x

/-- **Convergence of the partial sums.** By Bony's decomposition, the partial sums
`S_K f · S_K g` of the terms converge to `f g` as tempered distributions, and so their Bessel
potentials converge to `J^s (f g)`. -/
private theorem tendsto_besselPotential_sum_piece (φ : ContDiffBump (0 : V)) (s : ℝ)
    (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) :
    Tendsto (fun K ↦ besselPotential V F s
        (∑ k ∈ Finset.range K, (piece φ f g k : 𝓢'(V, F)))) atTop
      (𝓝 ((SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM F (f : V → ℂ) g) : 𝓢(V, F)) : 𝓢'(V, F))) := by
  have h := ((besselPotential V F s).continuous.tendsto _).comp
    (tendsto_toTemperedDistribution_smul_of_littlewoodPaleyLowPass_eq φ (f.toLp ∞ volume)
      (g.toLp ∞ volume) (a := fun j ↦ (SchwartzMap.littlewoodPaleyLowPass ℂ φ j f).toLp ∞ volume)
      (b := fun j ↦ (SchwartzMap.littlewoodPaleyLowPass F φ j g).toLp ∞ volume) (fun j ↦ by
        rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
          SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass])
      (fun j ↦ by
        rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
          SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass]))
  -- The `L^∞` product of `f` and `g` is the Schwartz function `f • g`. Unfolding `f.toLp` to
  -- `MemLp.toLp` puts the left factor in the form `Lp.toTemperedDistribution_smul_eq` expects.
  rw [SchwartzMap.toLp_of_ne_zero f ENNReal.top_ne_zero,
    Lp.toTemperedDistribution_smul_eq (p := ∞) (q := ∞) (r := ∞) f.hasTemperateGrowth,
    Lp.toTemperedDistribution_toLp_eq, smulLeftCLM_toTemperedDistributionCLM_eq,
    besselPotential_toTemperedDistributionCLM_eq] at h
  refine h.congr fun K ↦ ?_
  rw [Function.comp_apply, ← coe_sum_piece, Lp.toTemperedDistribution_sum]

/-- **The tails.** If `Gₜ = J^s ∑_{k ∈ t}` of the terms, bounded as in
`exists_besselPotential_sum_piece_eq_and_eLpNorm_le`, then `G_{K'} - G_K`, the Bessel potential of
the terms with `K ≤ k < K'`, is bounded by `2^{-K}` times the square functions of weight `s + 1`. -/
private theorem eLpNorm_sub_le_of_besselPotential_sum_piece_eq (φ : ContDiffBump (0 : V)) {s : ℝ}
    {p : ℝ≥0∞} {C : ℝ≥0} {f : 𝓢(V, ℂ)} {g : 𝓢(V, F)} {G : Finset ℕ → Lp F 2 (volume : Measure V)}
    (hG : ∀ t, besselPotential V F s (∑ k ∈ t, (piece φ f g k : 𝓢'(V, F))) = G t)
    (hGn : ∀ t, eLpNorm (G t) p volume ≤ C * (eLpNorm f ∞ volume *
      eLpNorm (sqFun φ s t g) p volume + eLpNorm g ∞ volume * eLpNorm (sqFun φ s t f) p volume))
    {K K' : ℕ} (hKK' : K ≤ K') :
    eLpNorm (G (Finset.range K') - G (Finset.range K) : Lp F 2 volume) p volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ * (C * (eLpNorm f ∞ volume *
        eLpNorm (sqFun φ (s + 1) (Finset.Ico K K') g) p volume + eLpNorm g ∞ volume *
          eLpNorm (sqFun φ (s + 1) (Finset.Ico K K') f) p volume)) := by
  have hsub : G (Finset.range K') - G (Finset.range K) = G (Finset.Ico K K') :=
    Lp.toTemperedDistribution_injective (by
      simp only [Lp.toTemperedDistribution_sub, ← hG, ← map_sub,
        ← Finset.sum_range_add_sum_Ico _ hKK', add_sub_cancel_left])
  rw [hsub]
  refine (hGn _).trans ?_
  calc (C : ℝ≥0∞) * (eLpNorm f ∞ volume * eLpNorm (sqFun φ s (Finset.Ico K K') g) p volume +
        eLpNorm g ∞ volume * eLpNorm (sqFun φ s (Finset.Ico K K') f) p volume)
      ≤ C * (eLpNorm f ∞ volume * (ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ *
          eLpNorm (sqFun φ (s + 1) (Finset.Ico K K') g) p volume) +
        eLpNorm g ∞ volume * (ENNReal.ofReal ((2 : ℝ) ^ K)⁻¹ *
          eLpNorm (sqFun φ (s + 1) (Finset.Ico K K') f) p volume)) := by
        gcongr
        · exact eLpNorm_sqFun_Ico_le φ s p g K K'
        · exact eLpNorm_sqFun_Ico_le φ s p f K K'
    _ = _ := by ring

/-- **The fractional Leibniz rule in `Lᵖ`** (the Kato–Ponce inequality). Let `s > 0` and
`1 < p < ∞`, and write `J^s` for the Fourier multiplier with symbol `(1 + ‖ξ‖ ^ 2) ^ (s / 2)`, the
Bessel potential. There is a constant `C` such that for all Schwartz functions `f : V → ℂ` and
`g : V → F`,

`‖J^s (f g)‖_p ≤ C (‖f‖_∞ ‖J^s g‖_p + ‖J^s f‖_p ‖g‖_∞)`.

The `s` derivatives fall on one factor at a time, and the other factor enters only through its
supremum. -/
theorem exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)),
      eLpNorm (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (SchwartzMap.smulLeftCLM F (f : V → ℂ) g)) p volume ≤
        C * (eLpNorm f ∞ volume * eLpNorm (SchwartzMap.fourierMultiplierCLM F
            (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) g) p volume +
          eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) p volume * eLpNorm g ∞ volume) := by
  set φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C₁, hC₁⟩ := exists_besselPotential_sum_piece_eq_and_eLpNorm_le (F := F) φ hs hp hp_top
  obtain ⟨Cg, hCg⟩ := exists_eLpNorm_sqFun_le (F := F) φ s hp hp_top
  obtain ⟨Cf, hCf⟩ := exists_eLpNorm_sqFun_le (F := ℂ) φ s hp hp_top
  obtain ⟨Cg', hCg'⟩ := exists_eLpNorm_sqFun_le (F := F) φ (s + 1) hp hp_top
  obtain ⟨Cf', hCf'⟩ := exists_eLpNorm_sqFun_le (F := ℂ) φ (s + 1) hp hp_top
  refine ⟨C₁ * max Cg Cf, fun f g ↦ ?_⟩
  choose G hG hGn using hC₁ f g
  -- Write `J^r u` for the Bessel potentials of `f` and `g`, and `a`, `b` for their sup norms.
  set Jg : ℝ → ℝ≥0∞ := fun r ↦ eLpNorm (SchwartzMap.fourierMultiplierCLM F
    (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) g) p volume
  set Jf : ℝ → ℝ≥0∞ := fun r ↦ eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) f) p volume
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hJg_ne (r : ℝ) : Jg r ≠ ∞ := ((SchwartzMap.fourierMultiplierCLM F
    (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) g).memLp p hp0 volume).eLpNorm_ne_top
  have hJf_ne (r : ℝ) : Jf r ≠ ∞ := ((SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) f).memLp p hp0 volume).eLpNorm_ne_top
  have hfin (c d : ℝ≥0) (r : ℝ) :
      (C₁ : ℝ≥0∞) * (eLpNorm f ∞ volume * (c * Jg r) + eLpNorm g ∞ volume * (d * Jf r)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (f.memLp ∞ ENNReal.top_ne_zero volume).eLpNorm_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hJg_ne r)),
      ENNReal.mul_ne_top (g.memLp ∞ ENNReal.top_ne_zero volume).eLpNorm_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hJf_ne r))⟩)
  -- The partial sums `G_K` are bounded by `M` and Cauchy in `Lᵖ`; their limit is `J^s (f g)`.
  refine (eLpNorm_le_of_tendsto_toTemperedDistribution hp.le (G := fun K ↦ G (Finset.range K))
    (M := C₁ * (eLpNorm f ∞ volume * (Cg * Jg s) + eLpNorm g ∞ volume * (Cf * Jf s)))
    (B := C₁ * (eLpNorm f ∞ volume * (Cg' * Jg (s + 1)) + eLpNorm g ∞ volume * (Cf' * Jf (s + 1))))
    (hfin Cg Cf s) (hfin Cg' Cf' (s + 1)) (fun K ↦ (hGn _).trans ?_)
    (fun K K' hKK' ↦ (eLpNorm_sub_le_of_besselPotential_sum_piece_eq φ hG hGn hKK').trans ?_)
    ((tendsto_besselPotential_sum_piece φ s f g).congr fun K ↦ hG _)).trans ?_
  · gcongr
    exacts [hCg g _, hCf f _]
  · gcongr
    exacts [hCg' g _, hCf' f _]
  · calc (C₁ : ℝ≥0∞) * (eLpNorm f ∞ volume * (Cg * Jg s) + eLpNorm g ∞ volume * (Cf * Jf s))
        ≤ C₁ * (eLpNorm f ∞ volume * (↑(max Cg Cf) * Jg s) +
          eLpNorm g ∞ volume * (↑(max Cg Cf) * Jf s)) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = _ := by
          push_cast
          ring

end TauCeti
