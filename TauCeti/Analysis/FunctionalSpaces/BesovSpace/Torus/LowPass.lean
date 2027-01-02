/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicPartition
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.DyadicSeries
import TauCeti.Analysis.Normed.Lp.DyadicWeight
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Low-frequency cut-offs on the torus

Let `ψ₀, ψ₁, …` be a smooth dyadic family on `ℝᵈ` (`TauCeti.IsDyadicFamily`) with periodic blocks
`Pⱼ c = ψⱼ(D) c` (`TauCeti.UnitAddTorus.dyadicBlockLp`). The **low-frequency cut-off** of a formal
Fourier series `c : ℤᵈ → ℂ` is the trigonometric polynomial `S_m c = ∑_{k < m} Pₖ c`, an element of
`Lᵖ(𝕋ᵈ)`. If `ψ` is the dyadic partition of a smooth cutoff function `χ`, equal to `1` on the ball
of radius `ρ` and to `0` outside the ball of radius `R` (`TauCeti.IsDyadicTelescope`), then for
`m ≥ 1` its Fourier coefficients are `χ(2^{1-m} n) c(n)`, so its frequencies lie in the ball of
radius `2^{m-1} R`.

This file bounds `S_m c` in `Lᵖ(𝕋ᵈ)` in terms of the regularity of `c`: uniformly in `m` when `c` is
the coefficient sequence of an `Lᵖ` function, and by a weighted `ℓ^q` sequence when `c` is an
element of a periodic Besov space `B^s_{p,q}(𝕋ᵈ)` with `s < 0`. For a dyadic partition the cut-offs
of `u ∈ B^s_{p,q}(𝕋ᵈ)` converge to `u` in `B^{s'}_{p,q}(𝕋ᵈ)` for every `s' < s`.

As `χ` is smooth, it is flat on the sphere of radius `R` even if its support reaches it, so the part
of `S_{m+1} f̂` with frequencies close to the sphere of radius `2^m R` is small in `Lᵖ(𝕋ᵈ)`: up to
an error of norm `O(t ^ M)`, the frequencies lie in the ball of radius `2^m R / (1 + t)`. This is
used for products of `S_{m+1} f̂` with functions whose frequencies touch that sphere.

The cut-offs `TauCeti.UnitAddTorus.lowPassLp` for the Littlewood–Paley partition of a bump function
`φ` are the case `χ = φ`, `ρ = φ.rIn`, `R = φ.rOut`. For `s > 0` they converge in `Lᵖ(𝕋ᵈ)` to the
image of `c` under the inclusion `B^s_{p,q}(𝕋ᵈ) ⊆ Lᵖ(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.BesovSpace.toLpCLM`).

## Main declarations

* `TauCeti.UnitAddTorus.dyadicLowPassLp`: the low-frequency cut-off `S_m` of a dyadic family, as a
  linear map on formal Fourier series, with coefficients
  `TauCeti.UnitAddTorus.mFourierCoeff_dyadicLowPassLp` and, for a cutoff function,
  `TauCeti.UnitAddTorus.mFourierCoeff_dyadicLowPassLp_succ`.
* `TauCeti.UnitAddTorus.lowPassLp`: the low-frequency cut-off of a bump function.
* `TauCeti.UnitAddTorus.norm_dyadicLowPassLp_mFourierCoeff_le`:
  `‖S_m f̂‖_p ≤ ‖𝓕⁻ χ‖_{L¹(ℝᵈ)} ‖f‖_p`.
* `TauCeti.UnitAddTorus.dyadicLowPassLp_succ_mFourierCoeff_dyadicLowPassLp`:
  `S_{m+1} S_{m+N+1} = S_{m+1}` when `R ≤ 2^N ρ`.
* `TauCeti.UnitAddTorus.exists_dyadicLowPassLp_succ_eq_add_and_norm_le`: the decomposition of
  `S_{m+1} f̂` near the edge of its spectrum.
* `TauCeti.UnitAddTorus.BesovSpace.exists_lp_dyadicLowPassLp_sub_le_of_neg`: for `s < 0`, the
  sequence `2^{sj} ‖S_{j - N} u‖_p` is bounded by an `ℓ^q` sequence of norm at most `(2^{-s} - 1)⁻¹`
  times that of the weighted blocks of `u`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_coeff_eq_dyadicLowPassLp_and_tendsto`: `S_m u → u` in
  `B^{s'}_{p,q}(𝕋ᵈ)` for `s' < s`.
* `TauCeti.UnitAddTorus.BesovSpace.tendsto_lowPassLp`: for `s > 0`, `S_m u → u` in `Lᵖ(𝕋ᵈ)`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.7 and
  2.8.
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (the periodic Besov spaces).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform lp

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ψ : ℕ → EuclideanSpace ℝ d → ℝ}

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
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((1 + ‖latticePoint n‖) / a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ ha] at hJ
  filter_upwards [eventually_ge_atTop J] with m hm
  have hsum : ∑ k ∈ Finset.range m, ψ k (latticePoint n) = 1 := by
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).unique (hψ.hasSum (latticePoint n))
    by_contra h0
    rw [Finset.mem_range, not_lt] at hk
    have h2 : (2 : ℝ) ^ J * a ≤ 2 ^ k * a := by
      gcongr
      exacts [one_le_two, hm.trans hk]
    exact (hJ.trans_le (h2.trans (hab k _ h0).2)).false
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

/-! ### The cut-offs of a bump function -/

section Bump

variable (φ p) in
/-- The **low-frequency cut-off** `S_m c = ∑_{k < m} Δₖ c` of a formal Fourier series
`c : ℤᵈ → ℂ` for the Littlewood–Paley blocks of a bump function, a trigonometric polynomial in
`Lᵖ(𝕋ᵈ)`. -/
def lowPassLp (m : ℕ) : ((d → ℤ) → ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
  dyadicLowPassLp φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily p m

variable (φ p) in
/-- The low-frequency cut-offs of a bump function are those of its Littlewood–Paley partition. -/
@[simp]
theorem dyadicLowPassLp_inhomogeneousLittlewoodPaley (m : ℕ) :
    dyadicLowPassLp φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily p m =
      lowPassLp φ p m := (rfl)

/-- Unfolding `TauCeti.UnitAddTorus.lowPassLp`. -/
theorem lowPassLp_eq_sum (m : ℕ) (c : (d → ℤ) → ℂ) :
    lowPassLp φ p m c = ∑ k ∈ Finset.range m, littlewoodPaleyBlockLp φ p k c := by
  simpa using dyadicLowPassLp_eq_sum (p := p)
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily m c

@[simp]
theorem lowPassLp_zero : lowPassLp φ p 0 = 0 :=
  dyadicLowPassLp_zero _

/-- The Fourier coefficients of `S_{m+1} c` are `φ(2^{-m} n) c(n)`. -/
@[simp]
theorem mFourierCoeff_lowPassLp_succ (m : ℕ) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n =
      (φ (((2 : ℝ) ^ m)⁻¹ • latticePoint n) : ℂ) * c n :=
  mFourierCoeff_dyadicLowPassLp_succ φ.isDyadicTelescope_inhomogeneousLittlewoodPaley m c n

/-- The cut-off `S_{m+1} c` has frequencies in the ball of radius `2^m φ.rOut`. -/
theorem mFourierCoeff_lowPassLp_succ_eq_zero {m : ℕ} (c : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ m * φ.rOut < ‖latticePoint n‖) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n = 0 :=
  mFourierCoeff_dyadicLowPassLp_succ_eq_zero φ.isDyadicTelescope_inhomogeneousLittlewoodPaley c hn

/-- The cut-off `S_{m+1}` does not change the coefficients of frequency at most `2^m φ.rIn`. -/
theorem mFourierCoeff_lowPassLp_succ_eq {m : ℕ} (c : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : ‖latticePoint n‖ ≤ 2 ^ m * φ.rIn) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n = c n :=
  mFourierCoeff_dyadicLowPassLp_succ_eq φ.isDyadicTelescope_inhomogeneousLittlewoodPaley c hn

/-- The Fourier coefficients of a cut-off are bounded by those of the series. -/
theorem norm_mFourierCoeff_lowPassLp_le (m : ℕ) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    ‖mFourierCoeff (lowPassLp φ p m c) n‖ ≤ ‖c n‖ := by
  rcases m with _ | m
  · rw [lowPassLp_zero, LinearMap.zero_apply, ← mFourierCoeffCLM_apply, map_zero, norm_zero]
    exact norm_nonneg _
  · rw [mFourierCoeff_lowPassLp_succ, norm_mul, Complex.norm_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one

variable (φ p) in
/-- Each Fourier coefficient of `S_m c` is eventually equal to that of `c`. -/
theorem eventually_mFourierCoeff_lowPassLp_eq (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    ∀ᶠ m in atTop, mFourierCoeff (lowPassLp φ p m c) n = c n :=
  eventually_mFourierCoeff_dyadicLowPassLp_eq p φ.isDyadicPartition_inhomogeneousLittlewoodPaley c n

/-- **The low-frequency cut-offs are bounded on `Lᵖ(𝕋ᵈ)` uniformly in `m`:** for `f ∈ Lᵖ(𝕋ᵈ)`,
`1 ≤ p ≤ ∞`, `‖S_m f̂‖_p ≤ ‖𝓕⁻ φ‖_{L¹(ℝᵈ)} ‖f‖_p`. -/
theorem norm_lowPassLp_mFourierCoeff_le (m : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    ‖lowPassLp φ p m (mFourierCoeff f)‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ :=
  norm_dyadicLowPassLp_mFourierCoeff_le φ.isDyadicTelescope_inhomogeneousLittlewoodPaley m f

end Bump

namespace BesovSpace

variable {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The low-frequency cut-offs at negative regularity.** For `s < 0`, `u ∈ B^s_{p,q}(𝕋ᵈ)` and a
smooth dyadic family `ψ`, the sequence `2^{sj} ‖S_{j - N} u‖_p` is bounded by an `ℓ^q` sequence of
norm at most `(2^{-s} - 1)⁻¹ ‖(2^{js} ψⱼ(D) u)ⱼ‖`. -/
theorem exists_lp_dyadicLowPassLp_sub_le_of_neg (hψ : IsDyadicFamily ψ) (hs : s < 0) (N : ℕ)
    (u : BesovSpace φ s p q) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) q,
      (∀ j : ℕ, 2 ^ (s * j) * ‖dyadicLowPassLp hψ p (j - N) u.coeff‖ ≤ a j) ∧
        ‖a‖ ≤ (2 ^ (-s) - 1)⁻¹ * ‖weightedDyadicBlocks hψ u‖ := by
  obtain ⟨a, han, ha⟩ :=
    lp.exists_two_rpow_mul_norm_sum_range_sub_le hs (lp.toNorm (weightedDyadicBlocks hψ u))
  refine ⟨a, fun j ↦ ?_, by rwa [lp.norm_toNorm] at han⟩
  rw [dyadicLowPassLp_eq_sum]
  exact ha (fun k ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply]) N j

/-- For a dyadic partition, the blocks of index at least `m` sum to `c - S_m c`. -/
private theorem hasSum_mFourierCoeff_ite_dyadicBlockLp (hψ : IsDyadicPartition ψ) (m : ℕ)
    (c : (d → ℤ) → ℂ) :
    HasSum (fun j ↦ mFourierCoeff (if j < m then 0 else dyadicBlockLp hψ.toIsDyadicFamily p j c :
      Lp ℂ p (volume : Measure (UnitAddTorus d))))
      (c - mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p m c)) := by
  have hlow := hasSum_sum_of_ne_finset_zero (s := Finset.range m) (L := .unconditional ℕ)
    (f := fun j ↦ if j < m then mFourierCoeff (dyadicBlockLp hψ.toIsDyadicFamily p j c) else 0)
    fun j hj ↦ ite_eq_right (by simpa using hj)
  rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.1 hj)] at hlow
  rw [dyadicLowPassLp_eq_sum, ← mFourierCoeffLpₗ_apply, map_sum]
  simp only [mFourierCoeffLpₗ_apply]
  refine ((hasSum_mFourierCoeff_dyadicBlockLp (p := p) hψ c).sub hlow).congr_fun fun j ↦ ?_
  split_ifs
  · rw [← mFourierCoeffLpₗ_apply, map_zero, sub_self]
  · rw [sub_zero]

/-- The tail `u - S_m u = ∑_{j ≥ m} ψⱼ(D) u` of `u ∈ B^s_{p,q}(𝕋ᵈ)` has norm
`O(2^{-(s - s') m})` in `B^{s'}_{p,q}(𝕋ᵈ)`. -/
private theorem exists_coeff_eq_sub_dyadicLowPassLp_and_norm_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) {s s' : ℝ} (hs : s' ≤ s) :
    ∃ C : ℝ, ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace φ s p q) (m : ℕ),
      ∃ t : BesovSpace φ s' p q,
        t.coeff = u.coeff - mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p m u.coeff) ∧
        ‖t‖ ≤ C * 2 ^ (-((s - s') * m)) * ‖u‖ := by
  obtain ⟨L, hL⟩ := exists_dyadicBlockLp_dyadicBlockLp_eq_zero hψ.toIsDyadicFamily
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_eq_zero φ s' L
  obtain ⟨C₂, -, h₂⟩ := exists_norm_weightedDyadicBlocks_le hψ.toIsDyadicFamily φ s
  refine ⟨C₁ * C₂, fun {p q} _ _ u m ↦ ?_⟩
  obtain ⟨t, ht, htn⟩ := h₁
    (fun j ↦ if j < m then 0 else dyadicBlockLp hψ.toIsDyadicFamily p j u.coeff)
    ((2 : ℝ) ^ (-((s - s') * m)) • lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily u))
    (fun j k hjk ↦ by
      split_ifs
      · rw [← mFourierCoeffLpₗ_apply, map_zero, map_zero]
      · rw [← dyadicBlockLp_inhomogeneousLittlewoodPaley]
        exact hL p p j k hjk _)
    fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
        norm_weightedDyadicBlocks_apply]
      split_ifs with hj
      · rw [norm_zero, mul_zero]
        positivity
      · rw [← mul_assoc, ← Real.rpow_add two_pos]
        gcongr
        · exact one_le_two
        · have : (m : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
          nlinarith
  refine ⟨t, ht.unique (hasSum_mFourierCoeff_ite_dyadicBlockLp hψ m _), htn.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_toNorm]
  calc C₁ * (2 ^ (-((s - s') * m)) * ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖)
      ≤ C₁ * (2 ^ (-((s - s') * m)) * (C₂ * ‖u‖)) := by gcongr; exact h₂ u
    _ = _ := by ring

/-- **The low-frequency cut-offs converge at lower regularity.** Let `ψ` be a smooth dyadic
partition, `s' < s` and `u ∈ B^s_{p,q}(𝕋ᵈ)`. The cut-offs `S_m u`, as elements of
`B^{s'}_{p,q}(𝕋ᵈ)`, converge to `u` in the norm of `B^{s'}_{p,q}(𝕋ᵈ)`. -/
theorem exists_coeff_eq_dyadicLowPassLp_and_tendsto (hψ : IsDyadicPartition ψ) {s' : ℝ}
    (hs : s' < s) (u : BesovSpace φ s p q) :
    ∃ v : ℕ → BesovSpace φ s' p q,
      (∀ m, (v m).coeff = mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p m u.coeff)) ∧
        Tendsto v atTop (𝓝 (inclusion φ p hs.le le_rfl u)) := by
  obtain ⟨C, hC⟩ := exists_coeff_eq_sub_dyadicLowPassLp_and_norm_le hψ φ hs.le
  choose t ht htn using hC u
  refine ⟨fun m ↦ inclusion φ p hs.le le_rfl u - t m, fun m ↦ ?_, ?_⟩
  · rw [coeff_sub, coeff_inclusion, ht, sub_sub_cancel]
  · have hlim : Tendsto (fun m : ℕ ↦ C * ((2 : ℝ) ^ (-(s - s'))) ^ m * ‖u‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (neg_neg_of_pos (sub_pos.2 hs)))).const_mul C).mul_const ‖u‖
    have ht0 : Tendsto t atTop (𝓝 0) := squeeze_zero_norm (fun m ↦ (htn m).trans_eq (by
      rw [← Real.rpow_mul_natCast two_pos.le, neg_mul])) hlim
    simpa using tendsto_const_nhds.sub ht0

/-- For `s > 0`, the cut-offs `S_m u` converge to `toLpCLM φ p q hs u` in `Lᵖ(𝕋ᵈ)`. -/
theorem tendsto_lowPassLp (hs : 0 < s) (u : BesovSpace φ s p q) :
    Tendsto (fun m ↦ lowPassLp φ p m u.coeff) atTop (𝓝 (toLpCLM φ p q hs u)) := by
  simpa only [lowPassLp_eq_sum] using (hasSum_littlewoodPaleyBlockLp_toLpCLM hs u).tendsto_sum_nat

end BesovSpace

end TauCeti.UnitAddTorus
