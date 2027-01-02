/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Partition
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Low-frequency cut-offs of a smooth dyadic family on the torus

Let `ψ₀, ψ₁, …` be a smooth dyadic family on `ℝᵈ` (`TauCeti.IsDyadicFamily`) with periodic blocks
`Pⱼ c = ψⱼ(D) c` (`TauCeti.UnitAddTorus.dyadicBlockLp`). The **low-frequency cut-off** of a formal
Fourier series `c : ℤᵈ → ℂ` is the trigonometric polynomial `S_m c = ∑_{k < m} Pₖ c`, an element of
`Lᵖ(𝕋ᵈ)`. If `ψ` is the dyadic partition of a smooth cutoff function `χ`, equal to `1` on the ball
of radius `ρ` and to `0` outside the ball of radius `R` (`TauCeti.IsDyadicTelescope`), then for
`m ≥ 1` its Fourier coefficients are `χ(2^{1-m} n) c(n)`, so its frequencies lie in the ball of
radius `2^{m-1} R`. This file bounds `S_m c` in `Lᵖ(𝕋ᵈ)`, uniformly in `m`, when `c` is the
coefficient sequence of an `Lᵖ` function.

As `χ` is smooth, it is flat on the sphere of radius `R` even if its support reaches it, so the part
of `S_{m+1} f̂` with frequencies close to the sphere of radius `2^m R` is small in `Lᵖ(𝕋ᵈ)`: up to
an error of norm `O(t ^ M)`, the frequencies lie in the ball of radius `2^m R / (1 + t)`. This is
used for products of `S_{m+1} f̂` with functions whose frequencies touch that sphere.

The cut-offs of elements of the periodic Besov spaces are studied in
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.LowPass`.

## Main declarations

* `TauCeti.UnitAddTorus.dyadicLowPassLp`: the low-frequency cut-off `S_m` of a dyadic family, as a
  linear map on formal Fourier series, with coefficients
  `TauCeti.UnitAddTorus.mFourierCoeff_dyadicLowPassLp` and, for a cutoff function,
  `TauCeti.UnitAddTorus.mFourierCoeff_dyadicLowPassLp_succ`.
* `TauCeti.UnitAddTorus.norm_dyadicLowPassLp_mFourierCoeff_le`:
  `‖S_m f̂‖_p ≤ ‖𝓕⁻ χ‖_{L¹(ℝᵈ)} ‖f‖_p`.
* `TauCeti.UnitAddTorus.dyadicLowPassLp_succ_mFourierCoeff_dyadicLowPassLp`:
  `S_{m+1} S_{m+N+1} = S_{m+1}` when `R ≤ 2^N ρ`.
* `TauCeti.UnitAddTorus.exists_dyadicLowPassLp_succ_eq_add_and_norm_le`: the decomposition of
  `S_{m+1} f̂` near the edge of its spectrum.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The blocks `dyadicBlockLp` live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℕ → EuclideanSpace ℝ d → ℝ}

/-! ### The cut-offs of a dyadic family -/

/-- The **low-frequency cut-off** `S_m c = ∑_{k < m} ψₖ(D) c` of a formal Fourier series
`c : ℤᵈ → ℂ` for a smooth dyadic family `ψ`, a trigonometric polynomial in `Lᵖ(𝕋ᵈ)`. -/
def dyadicLowPassLp (hψ : IsDyadicFamily ψ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
  ∑ k ∈ Finset.range m, dyadicBlockLp hψ p k

/-- Unfolding `TauCeti.UnitAddTorus.dyadicLowPassLp`. -/
theorem dyadicLowPassLp_eq_sum (hψ : IsDyadicFamily ψ) (m : ℕ) (c : (d → ℤ) → ℂ) :
    dyadicLowPassLp hψ p m c = ∑ k ∈ Finset.range m, dyadicBlockLp hψ p k c := by
  simp [dyadicLowPassLp]

@[simp]
theorem dyadicLowPassLp_zero (hψ : IsDyadicFamily ψ) : dyadicLowPassLp hψ p 0 = 0 := by
  simp [dyadicLowPassLp]

/-- `S_{m+1} = S_m + P_m`: the cut-off of index `m + 1` is the cut-off of index `m` plus the block
of index `m`. -/
theorem dyadicLowPassLp_succ (hψ : IsDyadicFamily ψ) (m : ℕ) :
    dyadicLowPassLp hψ p (m + 1) = dyadicLowPassLp hψ p m + dyadicBlockLp hψ p m :=
  Finset.sum_range_succ _ m

/-- The Fourier coefficients of `S_m c` are `(∑_{k < m} ψₖ(n)) c(n)`. -/
@[simp]
theorem mFourierCoeff_dyadicLowPassLp (hψ : IsDyadicFamily ψ) (m : ℕ) (c : (d → ℤ) → ℂ)
    (n : d → ℤ) :
    mFourierCoeff (dyadicLowPassLp hψ p m c) n =
      (∑ k ∈ Finset.range m, (ψ k (latticePoint n) : ℂ)) * c n := by
  rw [dyadicLowPassLp_eq_sum, ← mFourierCoeffCLM_apply, map_sum]
  simp only [mFourierCoeffCLM_apply, mFourierCoeff_dyadicBlockLp, ← Finset.sum_mul]

variable (p) in
/-- For a dyadic partition, each Fourier coefficient of `S_m c` is eventually equal to that of
`c`. -/
theorem eventually_mFourierCoeff_dyadicLowPassLp_eq (hψ : IsDyadicPartition ψ) (c : (d → ℤ) → ℂ)
    (n : d → ℤ) :
    ∀ᶠ m in atTop, mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p m c) n = c n := by
  obtain ⟨N, hN⟩ := hψ.exists_sum_eq_one ‖latticePoint n‖
  filter_upwards [eventually_ge_atTop N] with m hm
  have hsum := hN _ (Finset.range_subset_range.2 hm) _ le_rfl
  rw [mFourierCoeff_dyadicLowPassLp, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

/-! ### The cut-offs of a cutoff function -/

section Telescope

variable {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ}

/-- For the partition of a cutoff function `χ`, the Fourier coefficients of `S_{m+1} c` are
`χ(2^{-m} n) c(n)`. -/
theorem mFourierCoeff_dyadicLowPassLp_succ (h : IsDyadicTelescope χ ρ R ψ) (m : ℕ)
    (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c) n =
      (χ (((2 : ℝ) ^ m)⁻¹ • latticePoint n) : ℂ) * c n := by
  rw [mFourierCoeff_dyadicLowPassLp, ← Complex.ofReal_sum, h.sum_range_succ]

/-- The cut-off `S_{m+1} c` has frequencies in the ball of radius `2^m R`. -/
theorem mFourierCoeff_dyadicLowPassLp_succ_eq_zero (h : IsDyadicTelescope χ ρ R ψ) {m : ℕ}
    (c : (d → ℤ) → ℂ) {n : d → ℤ} (hn : 2 ^ m * R < ‖latticePoint n‖) :
    mFourierCoeff (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c) n = 0 := by
  rw [mFourierCoeff_dyadicLowPassLp_succ h, h.eq_zero, Complex.ofReal_zero, zero_mul]
  rwa [norm_inv_smul_of_nonneg (by positivity), lt_div_iff₀' (by positivity)]

/-- The cut-off `S_{m+1}` does not change the coefficients of frequency at most `2^m ρ`. -/
theorem mFourierCoeff_dyadicLowPassLp_succ_eq (h : IsDyadicTelescope χ ρ R ψ) {m : ℕ}
    (c : (d → ℤ) → ℂ) {n : d → ℤ} (hn : ‖latticePoint n‖ ≤ 2 ^ m * ρ) :
    mFourierCoeff (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c) n = c n := by
  rw [mFourierCoeff_dyadicLowPassLp_succ h, h.eq_one, Complex.ofReal_one, one_mul]
  rwa [norm_inv_smul_le_iff (by positivity)]

/-- **The low-frequency cut-offs are bounded on `Lᵖ(𝕋ᵈ)` uniformly in `m`:** for the partition of a
cutoff function `χ` and `f ∈ Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, `‖S_m f̂‖_p ≤ ‖𝓕⁻ χ‖_{L¹(ℝᵈ)} ‖f‖_p`. -/
theorem norm_dyadicLowPassLp_mFourierCoeff_le (h : IsDyadicTelescope χ ρ R ψ) (m : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    ‖dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p m (mFourierCoeff f)‖ ≤
      (∫ x, ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) x‖) * ‖f‖ := by
  rcases m with _ | m
  · simpa using mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg f)
  have hm : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  obtain ⟨g, hg, hgn⟩ := (h.toSchwartzMap.dilate hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  simp only [SchwartzMap.coe_dilate, IsDyadicTelescope.toSchwartzMap_apply] at hg hgn
  rw [integral_norm_fourierInv_comp_smul (fun ξ ↦ (χ ξ : ℂ)) hm] at hgn
  have hfg : dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) (mFourierCoeff f) = g :=
    eq_of_mFourierCoeff_eq <| funext fun n ↦ by rw [mFourierCoeff_dyadicLowPassLp_succ h, hg]
  rwa [hfg]

/-- **A low-frequency cut-off absorbs a wider one.** If `R ≤ 2^N ρ`, then
`S_{m+1} S_{m+N+1} c = S_{m+1} c`: the symbol of `S_{m+N+1}` equals `1` on the frequencies of
`S_{m+1}`. -/
theorem dyadicLowPassLp_succ_mFourierCoeff_dyadicLowPassLp (h : IsDyadicTelescope χ ρ R ψ) {N : ℕ}
    (hN : R ≤ 2 ^ N * ρ) (m : ℕ) (c : (d → ℤ) → ℂ) :
    dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1)
        (mFourierCoeff (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + N + 1) c)) =
      dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) c := by
  refine eq_of_mFourierCoeff_eq (funext fun n ↦ ?_)
  rcases le_or_gt ‖latticePoint n‖ (2 ^ m * R) with hn | hn
  · rw [mFourierCoeff_dyadicLowPassLp_succ h, mFourierCoeff_dyadicLowPassLp_succ_eq h,
      mFourierCoeff_dyadicLowPassLp_succ h]
    calc ‖latticePoint n‖ ≤ 2 ^ m * (2 ^ N * ρ) := hn.trans (by gcongr)
      _ = 2 ^ (m + N) * ρ := by rw [pow_add, mul_assoc]
  · rw [mFourierCoeff_dyadicLowPassLp_succ_eq_zero h _ hn,
      mFourierCoeff_dyadicLowPassLp_succ_eq_zero h _ hn]

/-- **The low-frequency cut-offs near the edge of their spectrum.** Let `ψ` be the dyadic partition
of a cutoff function `χ` vanishing outside the ball of radius `R`, and let `M` be a natural number.
There is `C ≥ 0`, depending only on `χ`, `R` and `M`, with the following property. For
`1 ≤ p ≤ ∞`, `f ∈ Lᵖ(𝕋ᵈ)`, `m : ℕ` and `0 < t ≤ 1 / 2`, the cut-off `S_{m+1} f̂` is a sum `g + h` in
`Lᵖ(𝕋ᵈ)`, where `‖g‖_p ≤ C t ^ M ‖f‖_p` and the frequencies of `h` lie in the ball of radius
`2^m R / (1 + t)`, which is smaller than the ball of radius `2^m R` carrying the frequencies of
`S_{m+1} f̂`. -/
theorem exists_dyadicLowPassLp_succ_eq_add_and_norm_le (h : IsDyadicTelescope χ ρ R ψ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∃ g h' : Lp ℂ p (volume : Measure (UnitAddTorus d)),
        dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p (m + 1) (mFourierCoeff f) = g + h' ∧
          ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
          ∀ n, 2 ^ m * (R / (1 + t)) < ‖latticePoint n‖ → mFourierCoeff h' n = 0 := by
  obtain ⟨C, hC, hsplit⟩ :=
    h.toSchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset
      h.support_toSchwartzMap_subset M
  refine ⟨C, hC, fun {p} _ m f t ht ht' ↦ ?_⟩
  obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hsplit t ht ht'
  have hm : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  -- Rescale the decomposition of the symbol `χ` to the frequency `2^m`.
  obtain ⟨g, hg, hgn⟩ := (σ.dilate hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  obtain ⟨h', hh, -⟩ := (τ.dilate hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  refine ⟨g, h', eq_of_mFourierCoeff_eq (funext fun n ↦ ?_), ?_, fun n hn ↦ ?_⟩
  · have hsym := DFunLike.congr_fun hστ (((2 : ℝ) ^ m)⁻¹ • latticePoint n)
    simp only [IsDyadicTelescope.toSchwartzMap_apply, add_apply] at hsym
    rw [mFourierCoeff_dyadicLowPassLp_succ h, hsym, ← mFourierCoeffCLM_apply (g + h'), map_add,
      mFourierCoeffCLM_apply, mFourierCoeffCLM_apply, hg, hh]
    simp [add_mul]
  · rw [SchwartzMap.coe_dilate, integral_norm_fourierInv_comp_smul _ hm] at hgn
    exact hgn.trans (by gcongr)
  · have hτ0 : τ (((2 : ℝ) ^ m)⁻¹ • latticePoint n) = 0 := by
      by_contra hne
      have := mem_closedBall_zero_iff.1 (hτ hne)
      rw [norm_inv_smul_le_iff (by positivity)] at this
      exact hn.not_ge this
    rw [hh, SchwartzMap.coe_dilate]
    exact mul_eq_zero_of_left hτ0 _

end Telescope

end TauCeti.UnitAddTorus
