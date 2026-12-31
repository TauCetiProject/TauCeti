/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Series with dyadically localized spectra on the torus

Let `fⱼ ∈ Lᵖ(𝕋ᵈ)`, `j ∈ ℕ`, be functions on the torus `𝕋ᵈ = UnitAddTorus d` whose weighted norms
`2^{js} ‖fⱼ‖_p` are bounded by a sequence `w ∈ ℓ^q`. This file shows that `∑ⱼ fⱼ` converges, in the
sense that every Fourier coefficient of the partial sums converges, to an element of the periodic
Besov space `B^s_{p,q}(𝕋ᵈ)` of norm at most `C ‖w‖`, in three cases:

* the Littlewood–Paley blocks `Δₖ fⱼ` vanish for `|j - k| ≥ L`, and `s` is any real number
  (`UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_eq_zero`);
* the frequencies of `fⱼ` lie in the annulus `2^j a ≤ ‖n‖ ≤ 2^j b` with `a > 0` (only the upper
  bound is needed for `j = 0`), and `s` is any real number
  (`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_annulus`);
* the frequencies of `fⱼ` lie in the ball `‖n‖ ≤ 2^j b`, and `s > 0`
  (`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_ball`).

The constant `C` depends only on the bump function, on `s` and on `L` or the radii, not on `p` or
`q`. These are the periodic counterparts of
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero`,
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus` and
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_ball`, with convergence in the tempered
distributions replaced by convergence of the Fourier coefficients.

In the first case only the `fⱼ` with `|j - k| < L` contribute to the block `Δₖ ∑ⱼ fⱼ`, so its
weighted norm is bounded by a window sum of `w`; the second case is an instance of the first. In the
third case all `fⱼ` with `j > k - L` contribute, and `s > 0` makes their contributions
`2^{ks} ‖fⱼ‖_p ≤ 2^{-(j - k)s} wⱼ` summable.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemmas 2.69 and
  2.84.
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (the periodic Besov spaces).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal lp

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

variable (φ) in
/-- **High blocks of low-frequency functions vanish.** For every `b` there is `N` such that
`Δₖ c = 0` for `k ≥ j + N` whenever the frequencies of `c` lie in the ball `‖n‖ ≤ 2^j b`. -/
theorem exists_littlewoodPaleyBlockLp_eq_zero_of_ball (b : ℝ) :
    ∃ N : ℕ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {j k : ℕ} {c : (d → ℤ) → ℂ},
      (∀ n, 2 ^ j * b < ‖latticePoint n‖ → c n = 0) → j + N ≤ k →
      littlewoodPaleyBlockLp φ p k c = 0 := by
  obtain ⟨N, hN⟩ := φ.exists_le_two_pow_mul_rIn b
  refine ⟨N + 1, fun p _ j k c hc hjk ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [show j + (N + 1) + i = j + N + i + 1 by ring]
  refine littlewoodPaleyBlockLp_succ_eq_zero fun n hn ↦ hc n (lt_of_le_of_lt ?_ hn)
  calc (2 : ℝ) ^ j * b ≤ 2 ^ j * (2 ^ N * φ.rIn) := by gcongr
    _ = 2 ^ (j + N) * φ.rIn := by ring
    _ ≤ 2 ^ (j + N + i) * φ.rIn :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le

variable (φ) in
/-- **Low blocks of high-frequency functions vanish.** For every `a > 0` there is `N` such that
`Δₖ c = 0` for `k + N ≤ j` whenever the frequencies of `c` satisfy `‖n‖ ≥ 2^j a`. -/
theorem exists_littlewoodPaleyBlockLp_eq_zero_of_compl_ball {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {j k : ℕ} {c : (d → ℤ) → ℂ},
      (∀ n, ‖latticePoint n‖ < 2 ^ j * a → c n = 0) → k + N ≤ j →
      littlewoodPaleyBlockLp φ p k c = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (φ.rOut / a) one_lt_two
  refine ⟨N, fun p _ j k c hc hkj ↦ ?_⟩
  rw [← map_zero (littlewoodPaleyBlockLp φ p k)]
  refine littlewoodPaleyBlockLp_congr fun n ↦ ?_
  rcases lt_or_ge ‖latticePoint n‖ (2 ^ j * a) with hn | hn
  · rw [hc n hn, Pi.zero_apply]
  · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm, Complex.ofReal_zero, zero_mul, zero_mul]
    refine le_trans ?_ hn
    calc (2 : ℝ) ^ k * φ.rOut ≤ 2 ^ k * (2 ^ N * a) := by
          gcongr
          exact ((div_lt_iff₀ ha).1 hN).le
      _ = 2 ^ (k + N) * a := by ring
      _ ≤ 2 ^ j * a := by gcongr; exact one_le_two

namespace BesovSpace

variable [Fact (1 ≤ q)]

variable (φ) in
/-- **Series of functions with almost disjoint blocks.** For `s : ℝ` and `L : ℕ` there is `C ≥ 0`,
depending only on `φ`, `s` and `L`, with the following property for all `1 ≤ p, q ≤ ∞`. Let
`fⱼ ∈ Lᵖ(𝕋ᵈ)` satisfy `Δₖ fⱼ = 0` whenever `|j - k| ≥ L`, and let `w ∈ ℓ^q` bound their weighted
norms, `2^{js} ‖fⱼ‖_p ≤ wⱼ`. Then the Fourier coefficients of `∑ⱼ fⱼ` converge to those of an
element `v` of `B^s_{p,q}(𝕋ᵈ)` with `‖v‖ ≤ C ‖w‖`. -/
theorem exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_eq_zero (s : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (f : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d))) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j k : ℕ, k + L ≤ j ∨ j + L ≤ k →
        littlewoodPaleyBlockLp φ p k (mFourierCoeff (f j)) = 0) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖f j‖ ≤ w j) →
      ∃ v : BesovSpace φ s p q, HasSum (fun j ↦ mFourierCoeff (f j)) v.coeff ∧
        ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨K, hK, hKf⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  refine ⟨K * 2 ^ (|s| * L) * (2 * L), by positivity, fun {p q} _ _ f w hL hw ↦ ?_⟩
  -- For each frequency `n` only finitely many of the `f̂ⱼ(n)` do not vanish.
  have hsum : HasSum (fun j ↦ mFourierCoeff (f j)) fun n ↦ ∑' j, mFourierCoeff (f j) n := by
    refine Pi.hasSum.2 fun n ↦ Summable.hasSum ?_
    obtain ⟨N, hN⟩ := φ.exists_le_two_pow_mul_rIn ‖latticePoint n‖
    refine summable_of_ne_finset_zero (s := Finset.range (N + L)) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [← sum_mFourierCoeff_littlewoodPaleyBlockLp (p := p) hN (mFourierCoeff (f j))]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hL j k (.inl (by have := Finset.mem_range.1 hk; omega)), ← mFourierCoeffCLM_apply, map_zero]
  set c : (d → ℤ) → ℂ := fun n ↦ ∑' j, mFourierCoeff (f j) n
  -- Only the pieces with `k - L ≤ j < k + L` contribute to the block `Δₖ`.
  have hblock (k : ℕ) : littlewoodPaleyBlockLp φ p k c =
      ∑ j ∈ Finset.Ico (k - L) (k + L), littlewoodPaleyBlockLp φ p k (mFourierCoeff (f j)) := by
    refine (hasSum_littlewoodPaleyBlockLp hsum k).unique (hasSum_sum_of_ne_finset_zero ?_)
    intro j hj
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    exact hL j k (by omega)
  obtain ⟨A, hA, hAn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le w L
  obtain ⟨v, hv, hvn⟩ := exists_coeff_eq_and_norm_le_of_forall_rpow_mul_norm_le (φ := φ) (s := s)
    (p := p) (c := c) ((K * 2 ^ (|s| * L)) • A) fun k ↦ by
      rw [hblock, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hA]
      refine (two_rpow_mul_norm_sum_Ico_le s (fun j ↦ hKf p k (f j)) k L).trans ?_
      rw [max_eq_left hK]
      gcongr with j
      exact hw j
  refine ⟨v, hv ▸ hsum, hvn.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc K * 2 ^ (|s| * L) * ‖A‖ ≤ K * 2 ^ (|s| * L) * (2 * L * ‖w‖) := by gcongr
    _ = _ := by ring

variable (φ) in
/-- **Series with spectra in dyadic annuli.** For `s : ℝ`, `a > 0` and `b` there is `C ≥ 0`,
depending only on `φ`, `s`, `a` and `b`, with the following property for all `1 ≤ p, q ≤ ∞`. Let
`fⱼ ∈ Lᵖ(𝕋ᵈ)` have frequencies in the annulus `2^j a ≤ ‖n‖ ≤ 2^j b`, where the lower bound is not
needed for `j = 0`, and let `w ∈ ℓ^q` bound their weighted norms, `2^{js} ‖fⱼ‖_p ≤ wⱼ`. Then the
Fourier coefficients of `∑ⱼ fⱼ` converge to those of an element `v` of `B^s_{p,q}(𝕋ᵈ)` with
`‖v‖ ≤ C ‖w‖` (Bahouri, Chemin and Danchin, Lemma 2.69). -/
theorem exists_hasSum_coeff_and_norm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (f : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d))) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j n, 2 ^ j * b < ‖latticePoint n‖ → mFourierCoeff (f j) n = 0) →
      (∀ j n, 0 < j → ‖latticePoint n‖ < 2 ^ j * a → mFourierCoeff (f j) n = 0) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖f j‖ ≤ w j) →
      ∃ v : BesovSpace φ s p q, HasSum (fun j ↦ mFourierCoeff (f j)) v.coeff ∧
        ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨N₁, hN₁⟩ := exists_littlewoodPaleyBlockLp_eq_zero_of_ball φ b
  obtain ⟨N₂, hN₂⟩ := exists_littlewoodPaleyBlockLp_eq_zero_of_compl_ball φ ha
  obtain ⟨C, hC0, hC⟩ :=
    exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_eq_zero φ s (max N₁ (N₂ + 1))
  refine ⟨C, hC0, fun {p q} _ _ f w hb hlow hw ↦ hC f w (fun j k hjk ↦ ?_) hw⟩
  rcases hjk with hjk | hjk
  · exact hN₂ p (fun n ↦ hlow j n (by omega)) (by omega)
  · exact hN₁ p (hb j) (by omega)

variable (φ) in
/-- **Series with spectra in dyadic balls.** For `s > 0` and `b` there is `C ≥ 0`, depending only
on `φ`, `s` and `b`, with the following property for all `1 ≤ p, q ≤ ∞`. Let `fⱼ ∈ Lᵖ(𝕋ᵈ)` have
frequencies in the ball `‖n‖ ≤ 2^j b`, and let `w ∈ ℓ^q` bound their weighted norms,
`2^{js} ‖fⱼ‖_p ≤ wⱼ`. Then the Fourier coefficients of `∑ⱼ fⱼ` converge to those of an element `v`
of `B^s_{p,q}(𝕋ᵈ)` with `‖v‖ ≤ C ‖w‖` (Bahouri, Chemin and Danchin, Lemma 2.84). -/
theorem exists_hasSum_coeff_and_norm_le_of_ball (hs : 0 < s) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (f : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d))) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j n, 2 ^ j * b < ‖latticePoint n‖ → mFourierCoeff (f j) n = 0) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖f j‖ ≤ w j) →
      ∃ v : BesovSpace φ s p q, HasSum (fun j ↦ mFourierCoeff (f j)) v.coeff ∧
        ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨N, hN⟩ := exists_littlewoodPaleyBlockLp_eq_zero_of_ball φ b
  obtain ⟨K, hK, hKf⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  set ρ : ℝ := 2 ^ (-s)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have := sub_pos.2 hρ1
  refine ⟨K * 2 ^ (|s| * N) * (2 * N) + K * (1 - ρ)⁻¹, by positivity,
    fun {p q} _ _ f w hb hw ↦ ?_⟩
  -- Since `s > 0`, the pieces decay geometrically in `Lᵖ`: `‖fⱼ‖ ≤ ρ ^ j ‖w‖`.
  have hfn (j : ℕ) : ‖f j‖ ≤ ‖w‖ * ρ ^ j :=
    Real.le_mul_rpow_neg_pow_of_rpow_mul_le two_pos <| (hw j).trans <|
      (Real.le_norm_self _).trans <| lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' w j
  have hsum : HasSum (fun j ↦ mFourierCoeff (f j)) fun n ↦ ∑' j, mFourierCoeff (f j) n :=
    Pi.hasSum.2 fun n ↦ (Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left ‖w‖)
      fun j ↦ (norm_mFourierCoeff_le_norm (f j) n).trans (hfn j)).hasSum
  set c : (d → ℤ) → ℂ := fun n ↦ ∑' j, mFourierCoeff (f j) n
  obtain ⟨T, hT, hTn⟩ := lp.exists_forall_hasSum_pow_smul_add_and_norm_le w hρ0 hρ1
  obtain ⟨A, hA, hAn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le w N
  obtain ⟨v, hv, hvn⟩ := exists_coeff_eq_and_norm_le_of_forall_rpow_mul_norm_le (φ := φ) (s := s)
    (p := p) (c := c) ((K * 2 ^ (|s| * N)) • A + K • T) fun k ↦ by
      rw [← (hasSum_littlewoodPaleyBlockLp hsum k).tsum_eq]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA]
      exact two_rpow_mul_norm_tsum_le hK (fun j hj ↦ hN p (hb j) hj) (fun j ↦ hKf p k (f j)) hw
        (hT k)
  refine ⟨v, hv ▸ hsum, hvn.trans ?_⟩
  calc ‖(K * 2 ^ (|s| * N)) • A + K • T‖ ≤ K * 2 ^ (|s| * N) * ‖A‖ + K * ‖T‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hK]
    _ ≤ K * 2 ^ (|s| * N) * (2 * N * ‖w‖) + K * ((1 - ρ)⁻¹ * ‖w‖) := by gcongr
    _ = (K * 2 ^ (|s| * N) * (2 * N) + K * (1 - ρ)⁻¹) * ‖w‖ := by ring

end BesovSpace

end TauCeti.UnitAddTorus
