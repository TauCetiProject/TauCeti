/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.LowPass
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.ProductSpectrum
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicSeries
import TauCeti.Analysis.Normed.Lp.Holder

/-!
# Off-diagonal decay of the terms of the periodic paraproducts

Let `ψ` be the dyadic partition of a smooth cutoff function `χ`, equal to `1` on the ball of radius
`ρ` and to `0` outside the ball of radius `R` in `ℝᵈ` (`TauCeti.IsDyadicTelescope`), with periodic
blocks `Pⱼ = ψⱼ(D)` and low-frequency cut-offs `S_m = ∑_{k < m} Pₖ`. Let `Δₖ` be the periodic
Littlewood–Paley blocks of a bump function `φ`, which define the periodic Besov spaces. This file
bounds the block `Δₖ` of the `j`-th term `S_{j-N} c · Pⱼ c'` of Bony's paraproduct on the torus when
`R ≤ 2^N ρ`: for every `M`,

`‖Δₖ (S_{j-N} c · Pⱼ c')‖_r ≤ C 2^{-M |k - j|} ‖S_j c‖_{p₁} ‖Pⱼ c'‖_{p₂}`, `1/r = 1/p₁ + 1/p₂`.

If `R < 2^N ρ`, the frequencies of the `j`-th term lie in an annulus of size `2^j`, and the blocks
with `|k - j|` large vanish. If `R = 2^N ρ`, for instance for `N = 1` and a cutoff function equal to
`1` on the unit ball and supported in the ball of radius `2`, the outer sphere of the spectrum of
`S_{j-N}` is the inner sphere of the spectrum of `Pⱼ`, and the product may have arbitrarily low
frequencies. These are small: a frequency of size `2^k` in the product needs a frequency of
`S_{j-N} c` within relative distance `t ≈ 2^{k-j}` of the sphere, and the part of `S_{j-N} c` there
has norm `O(t ^ M)` (`TauCeti.UnitAddTorus.exists_dyadicLowPassLp_succ_eq_add_and_norm_le`). The
bound involves `S_j c` rather than `S_{j-N} c` since this part is a Fourier multiplier applied to
`S_j c`.

This is the periodic counterpart of
`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq` on
`ℝᵈ`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {ψ : ℕ → EuclideanSpace ℝ d → ℝ} {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ} {N : ℕ}

/-- **The frequencies of a term of the paraproduct `T_c c'`.** The Fourier coefficients of
`S_{j-N} c · Pⱼ c'` vanish at the frequencies outside the annulus
`2^{j-1} (ρ - 2^{-N} R) ≤ ‖n‖ ≤ 2^{j+1} R`. The inner radius is positive when `2^N ρ > R`. -/
theorem mFourierCoeff_dyadicLowPassLp_smul_dyadicBlockLp_eq_zero (h : IsDyadicTelescope χ ρ R ψ)
    {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] (N j : ℕ)
    (c c' : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ j * (2 * R) < ‖latticePoint n‖ ∨
      ‖latticePoint n‖ < 2 ^ j * ((ρ - R / 2 ^ N) / 2)) :
    mFourierCoeff (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ (j - N) c •
      dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c' :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) n = 0 := by
  rcases le_or_gt j N with hjN | hjN
  · -- For `j ≤ N` the cut-off `S_{j-N} = S_0` vanishes.
    rw [Nat.sub_eq_zero_of_le hjN, dyadicLowPassLp_zero, LinearMap.zero_apply, Lp.zero_smul,
      mFourierCoeff_congr_ae (Lp.coeFn_zero ℂ r volume), mFourierCoeff_zero]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  rw [show m + N + 1 - N = m + 1 by omega]
  have := h.nonneg
  rcases hn with hn | hn
  · refine mFourierCoeff_lpSMul_eq_zero_of_add_lt_norm
      (fun _ ↦ mFourierCoeff_dyadicLowPassLp_succ_eq_zero h c)
      (fun _ hk ↦ mFourierCoeff_dyadicBlockLp_succ_eq_zero h c' (.inr hk))
      (lt_of_le_of_lt ?_ hn)
    have h : (2 : ℝ) ^ m ≤ 2 ^ (m + N + 1) := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith
  · refine mFourierCoeff_lpSMul_eq_zero_of_norm_lt_sub (R₂ := 2 ^ (m + N) * ρ)
      (fun _ ↦ mFourierCoeff_dyadicLowPassLp_succ_eq_zero h c)
      (fun _ hk ↦ mFourierCoeff_dyadicBlockLp_succ_eq_zero h c' (.inl hk)) (hn.trans_eq ?_)
    rw [pow_succ, pow_add]
    field_simp

/-- The cut-off `S_{m+1} c` is bounded by `S_{m+N+1} c`, and so is its part with frequencies close
to the sphere of radius `2^m R`, with a factor `t ^ M`. -/
private theorem exists_dyadicLowPassLp_eq_add_and_norm_le (h : IsDyadicTelescope χ ρ R ψ)
    (hN : R ≤ 2 ^ N * ρ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ) (m : ℕ),
      ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c‖ ≤
        C * ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + N + 1) c‖ ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ g h' : Lp ℂ p (volume : Measure (UnitAddTorus d)),
        dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c = g + h' ∧
          ‖g‖ ≤ C * t ^ M *
            ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + N + 1) c‖ ∧
          ∀ n, 2 ^ m * (R / (1 + t)) < ‖latticePoint n‖ → mFourierCoeff h' n = 0 := by
  obtain ⟨C, hC, hsplit⟩ := exists_dyadicLowPassLp_succ_eq_add_and_norm_le h M
  refine ⟨max (∫ x, ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) x‖) C, le_max_of_le_right hC, fun {p} _ c m ↦ ?_⟩
  rw [← dyadicLowPassLp_succ_mFourierCoeff_dyadicLowPassLp h hN m c]
  refine ⟨(norm_dyadicLowPassLp_mFourierCoeff_le h _ _).trans (by gcongr; exact le_max_left _ _),
    fun t ht ht' ↦ ?_⟩
  obtain ⟨g, h', hgh, hg, hh⟩ := hsplit m
    (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + N + 1) c) t ht ht'
  exact ⟨g, h', hgh, hg.trans (by gcongr; exact le_max_right _ _), hh⟩

/-- **Off-diagonal decay of the terms of the periodic paraproduct `T_c c'`.** Let `ψ` be the dyadic
partition of a smooth cutoff function which is `1` on the ball of radius `ρ` and `0` outside the
ball of radius `R`, let `R ≤ 2^N ρ` and let `M` be a natural number. There is `C ≥ 0`, depending
only on `ψ`, `φ`, `N` and `M`, such that, for `1/r = 1/p₁ + 1/p₂`, the Littlewood–Paley block
`Δₖ (S_{j-N} c · Pⱼ c')` for `φ` has norm at most
`C 2^{-M |k - j|} ‖S_j c‖_{p₁} ‖Pⱼ c'‖_{p₂}` in `Lʳ(𝕋ᵈ)`. -/
theorem exists_norm_littlewoodPaleyBlockLp_dyadicLowPassLp_smul_dyadicBlockLp_le
    (h : IsDyadicTelescope χ ρ R ψ) (φ : ContDiffBump (0 : EuclideanSpace ℝ d))
    (hN : R ≤ 2 ^ N * ρ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] (c c' : (d → ℤ) → ℂ) (k j : ℕ),
      ‖littlewoodPaleyBlockLp φ r k (mFourierCoeff
        (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ (j - N) c •
          dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c' :
            Lp ℂ r (volume : Measure (UnitAddTorus d))))‖ ≤
      C * 2 ^ (-(M * |(k : ℝ) - j|)) *
        (‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ j c‖ *
          ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ j c'‖) := by
  have hρ := h.pos
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_littlewoodPaleyBlockLp_le_of_eq_add φ
    (show 0 < ρ / 4 by positivity) (2 * R) M
  obtain ⟨C₁, hC₁, h₁⟩ := exists_dyadicLowPassLp_eq_add_and_norm_le h hN M
  refine ⟨C₀ * C₁, by positivity, fun {p₁ p₂ r} _ _ _ _ c c' k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · rw [Nat.sub_eq_zero_of_le hjN, dyadicLowPassLp_zero, LinearMap.zero_apply, Lp.zero_smul,
      ← mFourierCoeffLpₗ_apply, map_zero, map_zero, norm_zero]
    positivity
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  have hspec (n : d → ℤ) := mFourierCoeff_dyadicLowPassLp_smul_dyadicBlockLp_eq_zero h
    (p₁ := p₁) (p₂ := p₂) (r := r) (n := n) N (m + N + 1) c c'
  rw [show m + N + 1 - N = m + 1 by omega] at hspec ⊢
  obtain ⟨hu, hsplit⟩ := h₁ (p := p₁) c m
  set v := dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p₂ (m + N + 1) c'
  refine (h₀ _ (m + N + 1)
    (C₁ * (‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ (m + N + 1) c‖ * ‖v‖))
    ((Lp.norm_smul_le _ _).trans (by rw [← mul_assoc]; gcongr)) (fun n hn ↦ hspec n (.inl hn))
    (fun t ht ht' ↦ ?_) k).trans_eq (by ring)
  obtain ⟨g, h', hgh, hg, hh⟩ := hsplit t ht ht'
  refine ⟨g • v, h' • v, by rw [hgh]; exact Lp.smul_add g h' v, ?_, fun n hn ↦ ?_⟩
  · exact ((Lp.norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))).trans_eq
      (by ring)
  · -- The spectra of `h'` and `v` are at distance at least `2^{m+N} ρ t / 2`.
    refine mFourierCoeff_lpSMul_eq_zero_of_norm_lt_sub hh
      (fun _ hk ↦ mFourierCoeff_dyadicBlockLp_succ_eq_zero h c' (.inl hk)) (hn.trans_le ?_)
    have h1 := two_pow_mul_div_one_add_le hρ.le hN m ht.le (by linarith)
    rw [pow_succ]
    linarith

end TauCeti.UnitAddTorus
