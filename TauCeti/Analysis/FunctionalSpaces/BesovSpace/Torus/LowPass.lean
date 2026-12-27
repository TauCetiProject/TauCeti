/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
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
Besov space `B^s_{p,q}(𝕋ᵈ)` with `s < 0`. For `s > 0` the cut-offs converge in `Lᵖ(𝕋ᵈ)`, which gives
the inclusion `B^s_{p,q}(𝕋ᵈ) ⊆ Lᵖ(𝕋ᵈ)`.

## Main declarations

* `TauCeti.UnitAddTorus.lowPassLp`: the low-frequency cut-off `S_m`, as a linear map on formal
  Fourier series, with coefficients `TauCeti.UnitAddTorus.mFourierCoeff_lowPassLp_succ`.
* `TauCeti.UnitAddTorus.norm_lowPassLp_mFourierCoeff_le`: `‖S_m f̂‖_p ≤ ‖𝓕⁻ φ‖_{L¹(ℝᵈ)} ‖f‖_p`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_lp_lowPassLp_sub_le_of_neg`: for `s < 0`, the sequence
  `2^{sj} ‖S_{j - N} u‖_p` is bounded by an `ℓ^q` sequence of norm at most `(2^{-s} - 1)⁻¹ ‖u‖`.
* `TauCeti.UnitAddTorus.BesovSpace.toLpCLM`: the inclusion `B^s_{p,q}(𝕋ᵈ) → Lᵖ(𝕋ᵈ)` for `s > 0`,
  of norm at most `(1 - 2^{-s})⁻¹`.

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
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  -- `S_{m+1}` is the block of index `0` of the bump function `φ(2^{-m} ·)`.
  have hψ (ξ : EuclideanSpace ℝ d) :
      (φ.dilate hm).inhomogeneousLittlewoodPaley 0 ξ = φ (((2 : ℝ) ^ m)⁻¹ • ξ) := by simp
  have hS : lowPassLp φ p (m + 1) (mFourierCoeff f) =
      littlewoodPaleyBlockLp (φ.dilate hm) p 0 (mFourierCoeff f) :=
    eq_of_mFourierCoeff_eq <| funext fun n ↦ by
      rw [mFourierCoeff_lowPassLp_succ, mFourierCoeff_littlewoodPaleyBlockLp, hψ]
  rw [hS]
  refine (norm_littlewoodPaleyBlockLp_le_of_mul_eq
    ((φ.dilate hm).inhomogeneousLittlewoodPaleySchwartz 0) 0 f fun n ↦ by simp).trans_eq ?_
  congr 1
  rw [← integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ)) (inv_ne_zero hm.ne')]
  simp only [ContDiffBump.coe_inhomogeneousLittlewoodPaleySchwartz, hψ]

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

/-! ### The inclusion into `Lᵖ` at positive regularity -/

/-- **The single-block bound, unweighted:** `‖Δⱼ u‖_p ≤ (2^{-s})^j ‖u‖`. -/
theorem norm_littlewoodPaleyBlockLp_le (u : BesovSpace φ s p q) (j : ℕ) :
    ‖littlewoodPaleyBlockLp φ p j u.coeff‖ ≤ (2 ^ (-s)) ^ j * ‖u‖ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, neg_mul, Real.rpow_neg zero_le_two,
    ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact rpow_mul_norm_littlewoodPaleyBlockLp_le u j

/-- For `s > 0`, the blocks of `u ∈ B^s_{p,q}(𝕋ᵈ)` are absolutely summable in `Lᵖ(𝕋ᵈ)`. -/
private theorem summable_norm_littlewoodPaleyBlockLp (hs : 0 < s) (u : BesovSpace φ s p q) :
    Summable fun j ↦ ‖littlewoodPaleyBlockLp φ p j u.coeff‖ :=
  ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos hs))).mul_right ‖u‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_littlewoodPaleyBlockLp_le u)

variable (φ p q) in
/-- **The inclusion `B^s_{p,q}(𝕋ᵈ) ⊆ Lᵖ(𝕋ᵈ)` for `s > 0`.** The blocks `Δⱼ u` of
`u ∈ B^s_{p,q}(𝕋ᵈ)` sum absolutely in `Lᵖ(𝕋ᵈ)` to a function with the Fourier coefficients of `u`,
of norm at most `(1 - 2^{-s})⁻¹ ‖u‖`. -/
def toLpCLM (hs : 0 < s) :
    BesovSpace φ s p q →L[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) :=
  LinearMap.mkContinuous
    { toFun u := ∑' j, littlewoodPaleyBlockLp φ p j u.coeff
      map_add' u v := by
        simp only [coeff_add, map_add]
        exact (summable_norm_littlewoodPaleyBlockLp hs u).of_norm.tsum_add
          (summable_norm_littlewoodPaleyBlockLp hs v).of_norm
      map_smul' a u := by
        simp only [coeff_smul, map_smul, RingHom.id_apply]
        exact (summable_norm_littlewoodPaleyBlockLp hs u).of_norm.tsum_const_smul a }
    (1 - 2 ^ (-s))⁻¹ fun u ↦ by
      have hr : (2 : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
      exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hr).mul_right ‖u‖)
        (norm_littlewoodPaleyBlockLp_le u)

/-- For `s > 0`, the blocks of `u ∈ B^s_{p,q}(𝕋ᵈ)` sum to `toLpCLM φ p q hs u` in `Lᵖ(𝕋ᵈ)`. -/
theorem hasSum_littlewoodPaleyBlockLp_toLpCLM (hs : 0 < s) (u : BesovSpace φ s p q) :
    HasSum (fun j ↦ littlewoodPaleyBlockLp φ p j u.coeff) (toLpCLM φ p q hs u) :=
  (summable_norm_littlewoodPaleyBlockLp hs u).of_norm.hasSum

/-- For `s > 0`, the cut-offs `S_m u` converge to `toLpCLM φ p q hs u` in `Lᵖ(𝕋ᵈ)`. -/
theorem tendsto_lowPassLp (hs : 0 < s) (u : BesovSpace φ s p q) :
    Tendsto (fun m ↦ lowPassLp φ p m u.coeff) atTop (𝓝 (toLpCLM φ p q hs u)) := by
  simpa only [lowPassLp_eq_sum] using (hasSum_littlewoodPaleyBlockLp_toLpCLM hs u).tendsto_sum_nat

/-- The function `toLpCLM φ p q hs u` has the Fourier coefficients of `u`. -/
@[simp]
theorem mFourierCoeff_toLpCLM (hs : 0 < s) (u : BesovSpace φ s p q) :
    mFourierCoeff (toLpCLM φ p q hs u) = u.coeff :=
  funext fun n ↦ by
    have h := ((mFourierCoeffCLM p n).continuous.tendsto _).comp (tendsto_lowPassLp hs u)
    simp only [Function.comp_def, mFourierCoeffCLM_apply] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' <|
      (eventually_mFourierCoeff_lowPassLp_eq φ p u.coeff n).mono fun _ ↦ Eq.symm)

/-- The operator norm of `toLpCLM φ p q hs` is at most `(1 - 2^{-s})⁻¹`, independently of `p`
and `q`. -/
theorem norm_toLpCLM_le (hs : 0 < s) : ‖toLpCLM φ p q hs‖ ≤ (1 - 2 ^ (-s))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos_of_nonneg hs.le)))) _

end BesovSpace

end TauCeti.UnitAddTorus
