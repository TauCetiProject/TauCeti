/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.MeasureTheory.Function.Lp.SquareFunction.LowerBound

/-!
# The Littlewood–Paley square function inequality fails at `p = 1`

Let `φ` be a smooth bump function on a nonzero finite-dimensional real inner product space `V`,
and let `Pⱼ` be the `L²` Fourier multipliers whose symbols are the homogeneous Littlewood–Paley
cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`, `j ∈ ℤ`, or the pieces `ψ₀ = φ, ψ₁, ψ₂, …` of the
inhomogeneous partition. For `1 < p < ∞` the square function `S f = (∑ⱼ ‖Pⱼ f‖²)^{1/2}` satisfies
`‖S f‖_p ≤ C ‖f‖_p` (`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le` and
`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`). This file
shows that the inequality fails at `p = 1`, for both partitions and for functions with values in
any nonzero complex Hilbert space `F`. In the `ContDiffBump` namespace:

* for the homogeneous cutoffs, some `f ∈ L²(V, F)` with `‖f‖₁ < ∞` has `‖S f‖₁ = ∞`
  (`exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top`), so no
  constant works
  (`not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`);
* for the inhomogeneous partition, no constant `C` has `‖S f‖₁ ≤ C ‖f‖₁` for every `f ∈ L²(V, F)`
  (`not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`).

Both hypotheses on the dimensions are needed: if `F = 0` both sides vanish, and if `V = 0` every
homogeneous cutoff vanishes, while the inhomogeneous partition is `ψ₀ = 1`, `ψⱼ = 0` for `j ≥ 1`,
so that `S f = ‖f‖`.

## The argument

If `n²` of the blocks `Pⱼ f` each have `L¹` norm at least `c`, then `‖S f‖₁ ≥ n c`
(`TauCeti.card_rpow_inv_two_mul_le_eLpNorm_one_tsum_enorm_sq_rpow`), by the Cauchy–Schwarz
inequality. Such functions are easy to write down on the Fourier side. Let `f` be the
function whose Fourier transform is `φ (2^{-N} ·)`, which is `1` on the ball of radius `2^N φ.rIn`.
Every cutoff `ψⱼ` supported in that ball satisfies `ψⱼ φ (2^{-N} ·) = ψⱼ`, so `Pⱼ f = 𝓕⁻ ψⱼ`
exactly, and `𝓕⁻ ψⱼ` is an `L¹`-normalized dilate of `𝓕⁻ ψ₀`, whose `L¹` norm `c` is positive.
Meanwhile `f` is an `L¹`-normalized dilate of `𝓕⁻ φ`, so `‖f‖₁` does not depend on `N`.

For the homogeneous cutoffs infinitely many `ψⱼ`, all those with `2^j φ.rOut ≤ φ.rIn`, are
supported in the ball of radius `φ.rIn`, and already `N = 0` gives `‖S f‖₁ = ∞`. For the
inhomogeneous partition the blocks `ψ₁, …, ψ_{n²}` are supported in the ball once `N` is `n²` plus
a constant depending on `φ`, and `‖S f‖₁ ≥ n c` while `‖f‖₁` stays fixed.

Scalar functions are carried to `F` by `z ↦ z • v` for a unit vector `v`, which commutes with the
blocks and preserves pointwise norms.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.1 (the Littlewood–Paley theorem
  for `1 < p < ∞`).
-/

public section

noncomputable section

open MeasureTheory
open scoped FourierTransform ENNReal NNReal SchwartzMap

namespace ContDiffBump

/-! ### Blocks of a band-limited function -/

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- Carrying a scalar Schwartz function to `F` along a unit vector `v` preserves its `L¹` norm. -/
private theorem eLpNorm_one_compLp_toSpanSingleton_toLp {v : F} (hv : ‖v‖ = 1) (ρ : 𝓢(V, ℂ)) :
    eLpNorm ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp
      (ρ.toLp 2 : Lp ℂ 2 (volume : Measure V))) 1
      volume = eLpNorm ρ 1 volume := by
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) ρ.continuous.aestronglyMeasurable ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp
    (ρ.toLp 2 : Lp ℂ 2 (volume : Measure V)), ρ.coeFn_toLp 2 volume] with x h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.toSpanSingleton_apply, norm_smul, hv, mul_one]

/-- **A block of a band-limited function.** If `σ` is `1` on the support of the cutoff `τ`, so that
`τ σ = τ`, then the multiplier with symbol `τ` sends the function `𝓕⁻ σ`, carried to `F` along a
unit vector, to `𝓕⁻ τ` carried along the same vector; in particular its `L¹` norm is that of
`𝓕⁻ τ`. -/
private theorem eLpNorm_one_fourierMultiplierCLM_compLp_eq {m : Lp ℂ ∞ (volume : Measure V)}
    {σ τ : 𝓢(V, ℂ)} (hm : m =ᵐ[volume] ⇑τ) (hστ : ∀ ξ, τ ξ * σ ξ = τ ξ) {v : F}
    (hv : ‖v‖ = 1) :
    eLpNorm (Lp.fourierMultiplierCLM F m
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume))) 1
      volume = eLpNorm (𝓕⁻ (τ : V → ℂ)) 1 volume := by
  have h : (𝓕⁻ τ).toLp 2 = Lp.fourierMultiplierCLM ℂ m ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume) :=
    SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul m hm fun ξ ↦ by
      simp [FourierTransform.fourier_fourierInv_eq, hστ]
  rw [Lp.fourierMultiplierCLM_compLp, ← h, eLpNorm_one_compLp_toSpanSingleton_toLp hv,
    SchwartzMap.fourierInv_coe]

/-- The kernel `𝓕⁻ ψ₀` of the homogeneous block at scale `1` has positive `L¹` norm. -/
private theorem eLpNorm_one_fourierInv_littlewoodPaley_zero_ne_zero [Nontrivial V]
    (φ : ContDiffBump (0 : V)) :
    eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≠ 0 := by
  rw [← coe_littlewoodPaleySchwartz, ← SchwartzMap.fourierInv_coe]
  intro h
  rw [eLpNorm_eq_zero_iff one_ne_zero] at h
  have h0 : 𝓕⁻ (φ.littlewoodPaleySchwartz 0) = 0 := SchwartzMap.ext (congrFun
    ((Continuous.ae_eq_iff_eq volume (SchwartzMap.continuous _) continuous_zero).1 h))
  obtain ⟨ξ, hξ⟩ := φ.exists_littlewoodPaley_pos 0
  have h1 := congrArg (fun σ : 𝓢(V, ℂ) ↦ 𝓕 σ ξ) h0
  have h2 : (𝓕 (0 : 𝓢(V, ℂ))) ξ = 0 := by simp
  simp only [FourierTransform.fourier_fourierInv_eq, littlewoodPaleySchwartz_apply, h2] at h1
  exact hξ.ne' (by exact_mod_cast h1)

/-- The `L¹` norm of the block `Pⱼ` applied to a band-limited function whose Fourier transform is
`1` on the support of `ψⱼ` is the `L¹` norm of `𝓕⁻ ψ₀`. -/
private theorem eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq (φ : ContDiffBump (0 : V))
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) {σ : 𝓢(V, ℂ)}
    (hσ : ∀ ξ, ‖ξ‖ < 2 ^ j * φ.rOut → σ ξ = 1) {v : F} (hv : ‖v‖ = 1) :
    eLpNorm (Lp.fourierMultiplierCLM F m
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume))) 1
      volume = eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume := by
  have hm' : m =ᵐ[volume] ⇑(φ.littlewoodPaleySchwartz j) := by
    rw [coe_littlewoodPaleySchwartz]
    exact hm
  rw [eLpNorm_one_fourierMultiplierCLM_compLp_eq hm' (fun ξ ↦ ?_) hv, coe_littlewoodPaleySchwartz]
  · simp_rw [φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply j]
    -- At `p = 1` the dilation factor `2^{j (n - n / p)}` is `1`.
    rw [TauCeti.eLpNorm_fourierInv_comp_inv_smul (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))
      (zpow_pos two_pos j) 1]
    simp
  · rcases lt_or_ge ‖ξ‖ (2 ^ j * φ.rOut) with hξ | hξ
    · rw [hσ ξ hξ, mul_one]
    · rw [littlewoodPaleySchwartz_apply, φ.littlewoodPaley_eq_zero_of_le_norm hξ,
        Complex.ofReal_zero, zero_mul]

/-! ### The failure at `p = 1` -/

/-- **The homogeneous Littlewood–Paley square function is not integrable for some integrable
function.** Let `V` and the complex Hilbert space `F` be nonzero, let `φ` be a smooth bump function
on `V`, and let `Pⱼ`, `j ∈ ℤ`, be the `L²` Fourier multipliers with the homogeneous cutoffs
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` as symbols. Some `f ∈ L²(V, F)` with `‖f‖₁ < ∞` has

`‖(∑_{j ∈ ℤ} ‖Pⱼ f‖²)^{1/2}‖₁ = ∞`.

One such `f` is the inverse Fourier transform of `φ`, times a unit vector of `F`. Each symbol enters
as any element of `L^∞` almost everywhere equal to `ψⱼ`. -/
theorem exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top
    [Nontrivial V] [Nontrivial F] (φ : ContDiffBump (0 : V))
    {m : ℤ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    ∃ f : Lp F 2 (volume : Measure V), eLpNorm f 1 volume ≠ ∞ ∧
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume = ∞ := by
  obtain ⟨v, hv⟩ : ∃ v : F, ‖v‖ = 1 := exists_norm_eq F zero_le_one
  obtain ⟨k, hk⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set σ := φ.inhomogeneousLittlewoodPaleySchwartz 0
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2), ?_, ?_⟩
  · rw [eLpNorm_one_compLp_toSpanSingleton_toLp hv]
    exact ((𝓕⁻ σ).memLp 1 volume).eLpNorm_ne_top
  -- Every cutoff `ψⱼ` with `j ≤ -k` is supported in the ball of radius `φ.rIn`, where `φ = 1`.
  have hblock (j : ℤ) (hj : j ≤ -k) :
      eLpNorm (Lp.fourierMultiplierCLM F (m j)
          ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2))) 1 volume =
        eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume := by
    refine eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq φ (hm j) (fun ξ hξ ↦ ?_) hv
    have hle : (2 : ℝ) ^ j * φ.rOut ≤ φ.rIn := by
      calc (2 : ℝ) ^ j * φ.rOut ≤ 2 ^ (-(k : ℤ)) * (2 ^ k * φ.rIn) :=
            mul_le_mul (zpow_le_zpow_right₀ one_le_two hj) hk.le φ.rOut_pos.le
              (zpow_nonneg zero_le_two _)
          _ = φ.rIn := by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            simp
    simp [σ, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hξ.le.trans hle))]
  -- The `n²` blocks with `-k - n² < j ≤ -k` give `‖S f‖₁ ≥ n ‖𝓕⁻ ψ₀‖₁`.
  have hlow (n : ℕ) : n * eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j)
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2)) x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) 1 volume := by
    have h := TauCeti.card_rpow_inv_two_mul_le_eLpNorm_one_tsum_enorm_sq_rpow
      (Finset.Ioc (-(k : ℤ) - n ^ 2) (-k)) (fun j _ ↦ Lp.aestronglyMeasurable _)
      fun j hj ↦ (hblock j (Finset.mem_Ioc.1 hj).2).ge
    have hn : ((n ^ 2 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) = n := by
      simpa using ENNReal.pow_rpow_inv_natCast two_ne_zero (n : ℝ≥0∞)
    rwa [Int.card_Ioc, sub_sub_cancel, ← Nat.cast_pow, Int.toNat_natCast, hn] at h
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt
    (eLpNorm_one_fourierInv_littlewoodPaley_zero_ne_zero φ) h
  exact (hlow n).not_gt hn

/-- **The homogeneous Littlewood–Paley inequality fails at `p = 1`.** Let `V` and the complex
Hilbert space `F` be nonzero, let `φ` be a smooth bump function on `V`, and let `Pⱼ`, `j ∈ ℤ`,
be the `L²` Fourier multipliers with the homogeneous cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`
as symbols. No constant `C` satisfies

`‖(∑_{j ∈ ℤ} ‖Pⱼ f‖²)^{1/2}‖₁ ≤ C ‖f‖₁`

for every `f ∈ L²(V, F)`, unlike every exponent `1 < p < ∞`
(`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`). Each symbol
enters as any element of `L^∞` almost everywhere equal to `ψⱼ`. -/
theorem not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le
    [Nontrivial V] [Nontrivial F] (φ : ContDiffBump (0 : V))
    {m : ℤ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hSf⟩ :=
    exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top (F := F)
      φ hm
  have h := hC f
  rw [hSf, top_le_iff] at h
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf h

/-- The inhomogeneous witnesses: for every `n`, the function `f` whose Fourier transform is
`φ (2^{-N} ·)` for a suitable `N`, carried to `F` along a unit vector, has `‖f‖₁ = ‖𝓕⁻ φ‖₁`, while
its blocks `Δ₁ f, …, Δ_{n²} f` are the kernels `𝓕⁻ ψⱼ`, so that its square function has `L¹` norm
at least `n ‖𝓕⁻ ψ₀‖₁`. -/
private theorem exists_eLpNorm_one_eq_and_nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow
    (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) {v : F}
    (hv : ‖v‖ = 1) (n : ℕ) :
    ∃ f : Lp F 2 (volume : Measure V),
      eLpNorm f 1 volume = eLpNorm (𝓕⁻ fun ξ ↦ (φ ξ : ℂ)) 1 volume ∧
      n * eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤
        eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
          volume := by
  obtain ⟨k, hk⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set N := n ^ 2 + k with hN
  set σ : 𝓢(V, ℂ) := ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaleySchwartz j
  have hσ (ξ : V) :
      σ ξ = ((∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) := by
    simp [σ]
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2), ?_, ?_⟩
  · -- The partial sum `σ` is the dilate `φ (2^{-N} ·)`, and at `p = 1` dilation is harmless.
    rw [eLpNorm_one_compLp_toSpanSingleton_toLp hv, SchwartzMap.fourierInv_coe]
    have h : (σ : V → ℂ) = fun ξ ↦ (fun η ↦ (φ η : ℂ)) (((2 : ℝ) ^ N)⁻¹ • ξ) :=
      funext fun ξ ↦ by rw [hσ, φ.sum_inhomogeneousLittlewoodPaley_range]
    rw [h, TauCeti.eLpNorm_fourierInv_comp_inv_smul (fun η ↦ (φ η : ℂ)) (pow_pos two_pos N) 1]
    simp
  -- The blocks `Δⱼ f`, `1 ≤ j ≤ n²`, are the kernels `𝓕⁻ ψⱼ`.
  have hblock (j : ℕ) (hj : j ∈ Finset.Icc 1 (n ^ 2)) :
      eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤ eLpNorm
        (Lp.fourierMultiplierCLM F (m j)
          ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2))) 1 volume := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.1 hj
    have hm' : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley (j : ℤ) ξ : ℂ) := by
      rw [← φ.inhomogeneousLittlewoodPaley_of_ne_zero (by omega : j ≠ 0)]
      exact hm j
    refine (eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq φ hm' (fun ξ hξ ↦ ?_) hv).ge
    rw [hσ, φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le, Complex.ofReal_one]
    calc ‖ξ‖ ≤ 2 ^ (j : ℤ) * φ.rOut := hξ.le
      _ ≤ 2 ^ j * (2 ^ k * φ.rIn) := by rw [zpow_natCast]; gcongr
      _ ≤ 2 ^ N * φ.rIn := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by rw [hN]; omega))
          φ.rIn_pos.le
  have h := TauCeti.card_rpow_inv_two_mul_le_eLpNorm_one_tsum_enorm_sq_rpow
    (Finset.Icc 1 (n ^ 2)) (fun j _ ↦ Lp.aestronglyMeasurable _) hblock
  have hn : ((n ^ 2 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) = n := by
    simpa using ENNReal.pow_rpow_inv_natCast two_ne_zero (n : ℝ≥0∞)
  rwa [Nat.card_Icc, Nat.add_sub_cancel, hn] at h

/-- **The Littlewood–Paley inequality fails at `p = 1`.** Let `V` and the complex Hilbert space `F`
be nonzero, let `φ` be a smooth bump function on `V`, and let `Δⱼ`, `j ∈ ℕ`, be the `L²` Fourier
multipliers with the pieces `ψ₀ = φ`, `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` of the inhomogeneous
Littlewood–Paley partition as symbols. No constant `C` satisfies

`‖(∑ⱼ ‖Δⱼ f‖²)^{1/2}‖₁ ≤ C ‖f‖₁`

for every `f ∈ L²(V, F)`, unlike every exponent `1 < p < ∞`
(`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`). The functions whose Fourier
transforms are the dilates `φ (2^{-N} ·)`, times a unit vector of `F`, have the same `L¹` norm for
every `N`, while the `L¹` norms of their square functions are unbounded. Each symbol enters as any
element of `L^∞` almost everywhere equal to `ψⱼ`. -/
theorem not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_sq_rpow_le [Nontrivial V]
    [Nontrivial F] (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ : ∃ v : F, ‖v‖ = 1 := exists_norm_eq F zero_le_one
  -- `‖𝓕⁻ φ‖₁` is finite, since `𝓕⁻ φ` is a Schwartz function.
  have hA : eLpNorm (𝓕⁻ fun ξ ↦ (φ ξ : ℂ)) 1 volume ≠ ∞ := by
    have hφ : ⇑(φ.inhomogeneousLittlewoodPaleySchwartz 0) = fun ξ ↦ (φ ξ : ℂ) := by
      funext ξ
      simp
    have h := (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 0)).memLp 1 volume
    rw [SchwartzMap.fourierInv_coe, hφ] at h
    exact h.eLpNorm_ne_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt
    (eLpNorm_one_fourierInv_littlewoodPaley_zero_ne_zero φ)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hA)
  obtain ⟨f, hf, hSf⟩ :=
    exists_eLpNorm_one_eq_and_nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow φ hm hv n
  exact (hSf.trans ((hC f).trans_eq (by rw [hf]))).not_gt hn

end ContDiffBump
