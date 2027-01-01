/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.Normed.Lp.DyadicWeight

/-!
# Low-frequency cut-offs on the torus

Let `Δⱼ` be the periodic Littlewood–Paley blocks of a bump function `φ`
(`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp`). The **low-frequency cut-off** of a formal Fourier
series `c : ℤᵈ → ℂ` is the trigonometric polynomial `S_m c = ∑_{k < m} Δₖ c`, an element of
`Lᵖ(𝕋ᵈ)`. For `m ≥ 1` its Fourier coefficients are `φ(2^{1-m} n) c(n)`, so its frequencies lie in
the ball of radius `2^{m-1} φ.rOut` and they converge to those of `c` as `m → ∞`. This file bounds
`S_m c` in `Lᵖ(𝕋ᵈ)` in terms of the regularity of `c`: uniformly in `m` when `c` is the coefficient
sequence of an `Lᵖ` function, and by a weighted `ℓ^q` sequence when `c` is an element of a periodic
Besov space `B^s_{p,q}(𝕋ᵈ)` with `s < 0`. For `s > 0` the cut-offs converge in `Lᵖ(𝕋ᵈ)`
to the image of `c` under the inclusion `B^s_{p,q}(𝕋ᵈ) ⊆ Lᵖ(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.BesovSpace.toLpCLM`).

As `φ` is smooth, it is flat on the boundary of its support, so the part of `S_{m+1} f̂` with
frequencies close to the sphere of radius `2^m φ.rOut` is small in `Lᵖ(𝕋ᵈ)`: up to an error of norm
`O(t ^ M)`, the frequencies lie in the ball of radius `2^m φ.rOut / (1 + t)`. This is used for
products of `S_{m+1} f̂` with functions whose frequencies touch that sphere.

## Main declarations

* `TauCeti.UnitAddTorus.lowPassLp`: the low-frequency cut-off `S_m`, as a linear map on formal
  Fourier series, with coefficients `TauCeti.UnitAddTorus.mFourierCoeff_lowPassLp_succ`.
* `TauCeti.UnitAddTorus.norm_lowPassLp_mFourierCoeff_le`: `‖S_m f̂‖_p ≤ ‖𝓕⁻ φ‖_{L¹(ℝᵈ)} ‖f‖_p`.
* `TauCeti.UnitAddTorus.lowPassLp_succ_mFourierCoeff_lowPassLp`: `S_{m+1} S_{m+N+1} = S_{m+1}` when
  `φ.rOut ≤ 2^N φ.rIn`.
* `TauCeti.UnitAddTorus.exists_lowPassLp_succ_eq_add_and_norm_le`: the decomposition of
  `S_{m+1} f̂` near the edge of its spectrum.
* `TauCeti.UnitAddTorus.BesovSpace.exists_lp_lowPassLp_sub_le_of_neg`: for `s < 0`, the sequence
  `2^{sj} ‖S_{j - N} u‖_p` is bounded by an `ℓ^q` sequence of norm at most `(2^{-s} - 1)⁻¹ ‖u‖`.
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

variable (φ p) in
/-- The **low-frequency cut-off** `S_m c = ∑_{k < m} Δₖ c` of a formal Fourier series
`c : ℤᵈ → ℂ`, a trigonometric polynomial in `Lᵖ(𝕋ᵈ)`. -/
def lowPassLp (m : ℕ) : ((d → ℤ) → ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
  ∑ k ∈ Finset.range m, littlewoodPaleyBlockLp φ p k

/-- Unfolding `TauCeti.UnitAddTorus.lowPassLp`. -/
theorem lowPassLp_eq_sum (m : ℕ) (c : (d → ℤ) → ℂ) :
    lowPassLp φ p m c = ∑ k ∈ Finset.range m, littlewoodPaleyBlockLp φ p k c := by
  simp [lowPassLp]

@[simp]
theorem lowPassLp_zero : lowPassLp φ p 0 = 0 := by
  simp [lowPassLp]

/-- The Fourier coefficients of `S_{m+1} c` are `φ(2^{-m} n) c(n)`. -/
@[simp]
theorem mFourierCoeff_lowPassLp_succ (m : ℕ) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n =
      (φ (((2 : ℝ) ^ m)⁻¹ • latticePoint n) : ℂ) * c n := by
  rw [lowPassLp_eq_sum, ← mFourierCoeffCLM_apply, map_sum]
  simp only [mFourierCoeffCLM_apply, mFourierCoeff_littlewoodPaleyBlockLp, ← Finset.sum_mul,
    ← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]

/-- The cut-off `S_{m+1} c` has frequencies in the ball of radius `2^m φ.rOut`. -/
theorem mFourierCoeff_lowPassLp_succ_eq_zero {m : ℕ} (c : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : 2 ^ m * φ.rOut < ‖latticePoint n‖) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n = 0 := by
  rw [mFourierCoeff_lowPassLp_succ, ← φ.sum_inhomogeneousLittlewoodPaley_range,
    φ.sum_inhomogeneousLittlewoodPaley_range_eq_zero_of_le_norm hn.le, Complex.ofReal_zero,
    zero_mul]

/-- The cut-off `S_{m+1}` does not change the coefficients of frequency at most `2^m φ.rIn`. -/
theorem mFourierCoeff_lowPassLp_succ_eq {m : ℕ} (c : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : ‖latticePoint n‖ ≤ 2 ^ m * φ.rIn) :
    mFourierCoeff (lowPassLp φ p (m + 1) c) n = c n := by
  rw [mFourierCoeff_lowPassLp_succ, ← φ.sum_inhomogeneousLittlewoodPaley_range,
    φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le hn, Complex.ofReal_one, one_mul]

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
    ∀ᶠ m in atTop, mFourierCoeff (lowPassLp φ p m c) n = c n := by
  obtain ⟨M, hM⟩ := φ.exists_le_two_pow_mul_rIn ‖latticePoint n‖
  filter_upwards [eventually_ge_atTop (M + 1)] with m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_succ M |>.trans_le hm)
  refine mFourierCoeff_lowPassLp_succ_eq c (hM.trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le

/-- **The low-frequency cut-offs are bounded on `Lᵖ(𝕋ᵈ)` uniformly in `m`:** for `f ∈ Lᵖ(𝕋ᵈ)`,
`1 ≤ p ≤ ∞`, `‖S_m f̂‖_p ≤ ‖𝓕⁻ φ‖_{L¹(ℝᵈ)} ‖f‖_p`. -/
theorem norm_lowPassLp_mFourierCoeff_le (m : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    ‖lowPassLp φ p m (mFourierCoeff f)‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ := by
  rcases m with _ | m
  · simpa using mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg f)
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  obtain ⟨g, hg, hgn⟩ := (φ.lowPassSchwartz hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  rw [φ.coe_lowPassSchwartz,
    integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ)) (inv_ne_zero hm)] at hgn
  rwa [eq_of_mFourierCoeff_eq (f := lowPassLp φ p (m + 1) (mFourierCoeff f)) (g := g) <|
    funext fun n ↦ by rw [mFourierCoeff_lowPassLp_succ, hg, φ.lowPassSchwartz_apply]]

/-- **A low-frequency cut-off absorbs a wider one.** If `φ.rOut ≤ 2^N φ.rIn`, then
`S_{m+1} S_{m+N+1} c = S_{m+1} c`: the symbol of `S_{m+N+1}` equals `1` on the frequencies of
`S_{m+1}`. -/
theorem lowPassLp_succ_mFourierCoeff_lowPassLp {N : ℕ} (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (m : ℕ)
    (c : (d → ℤ) → ℂ) :
    lowPassLp φ p (m + 1) (mFourierCoeff (lowPassLp φ p (m + N + 1) c)) =
      lowPassLp φ p (m + 1) c := by
  refine eq_of_mFourierCoeff_eq (funext fun n ↦ ?_)
  rcases le_or_gt ‖latticePoint n‖ (2 ^ m * φ.rOut) with hn | hn
  · rw [mFourierCoeff_lowPassLp_succ, mFourierCoeff_lowPassLp_succ_eq,
      mFourierCoeff_lowPassLp_succ]
    calc ‖latticePoint n‖ ≤ 2 ^ m * (2 ^ N * φ.rIn) := hn.trans (by gcongr)
      _ = 2 ^ (m + N) * φ.rIn := by rw [pow_add, mul_assoc]
  · rw [mFourierCoeff_lowPassLp_succ_eq_zero _ hn, mFourierCoeff_lowPassLp_succ_eq_zero _ hn]

variable (φ) in
/-- **The low-frequency cut-offs near the edge of their spectrum.** Let `M` be a natural number.
There is `C ≥ 0`, depending only on `φ` and `M`, with the following property. For `1 ≤ p ≤ ∞`,
`f ∈ Lᵖ(𝕋ᵈ)`, `m : ℕ` and `0 < t ≤ 1 / 2`, the cut-off `S_{m+1} f̂` is a sum `g + h` in `Lᵖ(𝕋ᵈ)`,
where `‖g‖_p ≤ C t ^ M ‖f‖_p` and the frequencies of `h` lie in the ball of radius
`2^m φ.rOut / (1 + t)`, which is smaller than the ball of radius `2^m φ.rOut` carrying the
frequencies of `S_{m+1} f̂`. -/
theorem exists_lowPassLp_succ_eq_add_and_norm_le (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∃ g h : Lp ℂ p (volume : Measure (UnitAddTorus d)),
        lowPassLp φ p (m + 1) (mFourierCoeff f) = g + h ∧ ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
          ∀ n, 2 ^ m * (φ.rOut / (1 + t)) < ‖latticePoint n‖ → mFourierCoeff h n = 0 := by
  have hφ : Function.support (φ.lowPassSchwartz one_ne_zero) ⊆ Metric.closedBall 0 φ.rOut := by
    simpa using φ.support_lowPassSchwartz_subset one_ne_zero
  obtain ⟨C, s, hC, hsplit⟩ :=
    SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset
      (V := EuclideanSpace ℝ d) (H := ℂ) M
  refine ⟨C * s.sup (schwartzSeminormFamily ℝ (EuclideanSpace ℝ d) ℂ)
    (φ.lowPassSchwartz one_ne_zero), by positivity, fun {p} _ m f t ht ht' ↦ ?_⟩
  obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hsplit _ hφ t ht ht'
  have hm : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  -- Rescale the decomposition of the symbol `φ` to the frequency `2^m`.
  obtain ⟨g, hg, hgn⟩ := (σ.dilate hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  obtain ⟨h, hh, -⟩ := (τ.dilate hm).exists_mFourierCoeff_eq_mul_and_norm_le f
  refine ⟨g, h, eq_of_mFourierCoeff_eq (funext fun n ↦ ?_), ?_, fun n hn ↦ ?_⟩
  · have hsym := DFunLike.congr_fun hστ (((2 : ℝ) ^ m)⁻¹ • latticePoint n)
    simp only [ContDiffBump.lowPassSchwartz_apply, inv_one, one_smul, add_apply] at hsym
    rw [mFourierCoeff_lowPassLp_succ, hsym, ← mFourierCoeffCLM_apply (g + h), map_add,
      mFourierCoeffCLM_apply, mFourierCoeffCLM_apply, hg, hh]
    simp [add_mul]
  · rw [SchwartzMap.coe_dilate, integral_norm_fourierInv_comp_smul _ hm] at hgn
    exact hgn.trans (by gcongr)
  · have hτ0 : τ (((2 : ℝ) ^ m)⁻¹ • latticePoint n) = 0 := by
      by_contra hne
      have := mem_closedBall_zero_iff.1 (hτ hne)
      rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity)] at this
      exact hn.not_ge this
    rw [hh, SchwartzMap.coe_dilate]
    exact mul_eq_zero_of_left hτ0 _

namespace BesovSpace

variable {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The low-frequency cut-offs at negative regularity.** For `s < 0` and `u ∈ B^s_{p,q}(𝕋ᵈ)`, the
sequence `2^{sj} ‖S_{j - N} u‖_p` is bounded by an `ℓ^q` sequence of norm at most
`(2^{-s} - 1)⁻¹ ‖u‖`. -/
theorem exists_lp_lowPassLp_sub_le_of_neg (hs : s < 0) (N : ℕ) (u : BesovSpace φ s p q) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) q,
      (∀ j : ℕ, 2 ^ (s * j) * ‖lowPassLp φ p (j - N) u.coeff‖ ≤ a j) ∧
        ‖a‖ ≤ (2 ^ (-s) - 1)⁻¹ * ‖u‖ := by
  obtain ⟨a, han, ha⟩ :=
    lp.exists_two_rpow_mul_norm_sum_range_sub_le hs (lp.toNorm u.weightedBlocks)
  refine ⟨a, fun j ↦ ?_, by rwa [lp.norm_toNorm, norm_weightedBlocks] at han⟩
  rw [lowPassLp_eq_sum]
  exact ha (fun k ↦ by rw [lp.coe_toNorm, norm_weightedBlocks_apply]) N j

/-- For `s > 0`, the cut-offs `S_m u` converge to `toLpCLM φ p q hs u` in `Lᵖ(𝕋ᵈ)`. -/
theorem tendsto_lowPassLp (hs : 0 < s) (u : BesovSpace φ s p q) :
    Tendsto (fun m ↦ lowPassLp φ p m u.coeff) atTop (𝓝 (toLpCLM φ p q hs u)) := by
  simpa only [lowPassLp_eq_sum] using (hasSum_littlewoodPaleyBlockLp_toLpCLM hs u).tendsto_sum_nat

end BesovSpace

end TauCeti.UnitAddTorus
