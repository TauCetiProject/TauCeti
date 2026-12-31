/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.AlmostDiagonal
import TauCeti.Analysis.Normed.Lp.DyadicWeight
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Series with dyadically localized spectra on the torus

Let `fⱼ ∈ Lᵖ(𝕋ᵈ)`, `j ∈ ℕ`, be functions on the torus `𝕋ᵈ = UnitAddTorus d` whose weighted norms
`2^{js} ‖fⱼ‖_p` are bounded by a sequence `w ∈ ℓ^q`. This file shows that `∑ⱼ fⱼ` converges, in the
sense that every Fourier coefficient of the partial sums converges, to an element of the periodic
Besov space `B^s_{p,q}(𝕋ᵈ)` of norm at most `C ‖w‖`, in two cases:

* the frequencies of `fⱼ` lie in the annulus `2^j a ≤ ‖n‖ ≤ 2^j b` with `a > 0` (only the upper
  bound is needed for `j = 0`), and `s` is any real number
  (`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_annulus`);
* the frequencies of `fⱼ` lie in the ball `‖n‖ ≤ 2^j b`, and `s > 0`
  (`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_ball`).

The constant `C` depends only on the bump function, on `s` and on the radii, not on `p` or `q`.
These are the periodic counterparts of
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus` and
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_ball`, with convergence in the tempered
distributions replaced by convergence of the Fourier coefficients.

In the first case only the `fⱼ` with `|j - k| < L` contribute to the block `Δₖ ∑ⱼ fⱼ`, so this is a
case of the reconstruction from almost diagonal pieces
(`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_le`).
In the second case all `fⱼ` with `j > k - L` contribute, and `s > 0` makes their contributions
`2^{ks} ‖fⱼ‖_p ≤ 2^{-(j - k)s} wⱼ` summable.

When the frequencies of a function are only almost localized in such an annulus, its blocks far from
the annulus do not vanish but decay
(`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_le_of_eq_add`).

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

/-- The block `Δₖ c` vanishes as soon as `c` vanishes on the frequencies `n` with
`‖n‖ < 2^k φ.rOut`. -/
theorem littlewoodPaleyBlockLp_eq_zero_of_forall_norm_lt {k : ℕ} {c : (d → ℤ) → ℂ}
    (hc : ∀ n, ‖latticePoint n‖ < 2 ^ k * φ.rOut → c n = 0) :
    littlewoodPaleyBlockLp φ p k c = 0 := by
  rw [← map_zero (littlewoodPaleyBlockLp φ p k)]
  refine littlewoodPaleyBlockLp_congr fun n ↦ ?_
  rcases lt_or_ge ‖latticePoint n‖ (2 ^ k * φ.rOut) with hn | hn
  · rw [hc n hn, Pi.zero_apply]
  · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hn, Complex.ofReal_zero, zero_mul,
      zero_mul]

variable (φ) in
/-- **Low blocks of high-frequency functions vanish.** For every `a > 0` there is `N` such that
`Δₖ c = 0` for `k + N ≤ j` whenever the frequencies of `c` satisfy `‖n‖ ≥ 2^j a`. -/
theorem exists_littlewoodPaleyBlockLp_eq_zero_of_compl_ball {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {j k : ℕ} {c : (d → ℤ) → ℂ},
      (∀ n, ‖latticePoint n‖ < 2 ^ j * a → c n = 0) → k + N ≤ j →
      littlewoodPaleyBlockLp φ p k c = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (φ.rOut / a) one_lt_two
  refine ⟨N, fun p _ j k c hc hkj ↦ ?_⟩
  refine littlewoodPaleyBlockLp_eq_zero_of_forall_norm_lt fun n hn ↦ hc n (hn.trans_le ?_)
  calc (2 : ℝ) ^ k * φ.rOut ≤ 2 ^ k * (2 ^ N * a) := by
        gcongr
        exact ((div_lt_iff₀ ha).1 hN).le
    _ = 2 ^ (k + N) * a := by ring
    _ ≤ 2 ^ j * a := by gcongr; exact one_le_two

variable (φ) in
/-- **Decay of the blocks away from an almost annular spectrum.** Let `a > 0`, `b : ℝ` and `M : ℕ`.
Suppose that `x ∈ Lᵖ(𝕋ᵈ)` has `‖x‖_p ≤ P` and frequencies in the ball `‖n‖ ≤ 2^j b`, and that, for
`0 < t ≤ 1 / 2`, these frequencies satisfy `‖n‖ ≥ 2^j a t` up to an error of norm at most
`t ^ M P`. Then `‖Δₖ x̂‖_p ≤ C 2^{-M |k - j|} P` for every `k`, with `C` depending only on `φ`, `a`,
`b` and `M`: for `k < j` take `t` comparable to `2^{k - j}`. -/
theorem exists_norm_littlewoodPaleyBlockLp_le_of_eq_add {a : ℝ} (ha : 0 < a) (b : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : Lp ℂ p (volume : Measure (UnitAddTorus d)))
      (j : ℕ) (P : ℝ), ‖x‖ ≤ P → (∀ n, 2 ^ j * b < ‖latticePoint n‖ → mFourierCoeff x n = 0) →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp ℂ p (volume : Measure (UnitAddTorus d)), x = y + z ∧
        ‖y‖ ≤ t ^ M * P ∧ ∀ n, ‖latticePoint n‖ < 2 ^ j * (a * t) → mFourierCoeff z n = 0) →
      ∀ k : ℕ, ‖littlewoodPaleyBlockLp φ p k (mFourierCoeff x)‖ ≤
        C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨K, hK, hKf⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlockLp_eq_zero_of_ball φ b
  have hrOut := φ.rOut_pos
  set B : ℝ := φ.rOut / a with hB
  have hB0 : 0 < B := by positivity
  set D : ℝ := max (2 * B) (2 ^ L)
  have hBD : 2 * B ≤ D := le_max_left _ _
  refine ⟨K * D ^ M, by positivity, fun {p} _ x j P hxP hxb hsplit k ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  -- It suffices to bound the block by `K (D e) ^ M P` with `e = 2^{-|k - j|}`.
  obtain ⟨e, he0, he, hlt, hge⟩ : ∃ e : ℝ, 0 < e ∧ (2 : ℝ) ^ (-(M * |(k : ℝ) - j|)) = e ^ M ∧
      (k < j → e = 2 ^ k / 2 ^ j) ∧ (j ≤ k → e = 2 ^ j / 2 ^ k) := by
    rcases lt_or_ge k j with hkj | hjk
    · exact ⟨2 ^ k / 2 ^ j, by positivity,
        by rw [abs_sub_comm, Real.pow_div_pow_pow_eq_rpow_of_le two_pos hkj.le], fun _ ↦ rfl,
        fun h ↦ absurd hkj h.not_gt⟩
    · exact ⟨2 ^ j / 2 ^ k, by positivity,
        by rw [Real.pow_div_pow_pow_eq_rpow_of_le two_pos hjk], fun h ↦ absurd h hjk.not_gt,
        fun _ ↦ rfl⟩
  rw [he, mul_assoc K, ← mul_pow, mul_assoc]
  rcases le_or_gt 1 (D * e) with hDe | hDe
  · refine (hKf p k x).trans ?_
    gcongr
    exact hxP.trans (le_mul_of_one_le_left hP (one_le_pow₀ hDe))
  rcases lt_or_ge k j with hkj | hjk
  · -- Below the spectrum, split at `t = B e`.
    obtain ⟨y, z, rfl, hy, hz⟩ := hsplit (B * e) (by positivity) (by nlinarith)
    have h2 : 2 ^ j * (a * (B * e)) = 2 ^ k * φ.rOut := by
      rw [hB, hlt hkj]
      field_simp
    rw [littlewoodPaleyBlockLp_mFourierCoeff_add, littlewoodPaleyBlockLp_eq_zero_of_forall_norm_lt
      (c := mFourierCoeff z) fun n hn ↦ hz n (h2 ▸ hn), add_zero]
    refine (hKf p k y).trans ?_
    gcongr
    refine hy.trans ?_
    gcongr
    linarith
  · -- Above the spectrum, `D e < 1` forces `k ≥ j + L`, and the block vanishes.
    rw [hL p hxb, norm_zero]
    · positivity
    · by_contra! hk
      refine hDe.not_ge ?_
      rw [hge hjk]
      calc (1 : ℝ) ≤ 2 ^ L * (2 ^ j / 2 ^ k) := by
            rw [← mul_div_assoc, one_le_div (by positivity), ← pow_add]
            exact pow_le_pow_right₀ one_le_two (by omega)
        _ ≤ D * (2 ^ j / 2 ^ k) := by gcongr; exact le_max_right _ _

namespace BesovSpace

variable [Fact (1 ≤ q)]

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
  obtain ⟨K, hK, hKf⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  set L := max N₁ (N₂ + 1)
  set K' := K * 2 ^ ((|s| + 1) * L)
  refine ⟨K' * ∑' d : ℤ, ((2 : ℝ) ^ (|s| - (|s| + 1))) ^ d.natAbs,
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun {p q} _ _ f w hb hlow hw ↦
    exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_le (lt_add_one |s|)
      (by positivity) _ w fun k j ↦ ?_⟩
  have hwj : 0 ≤ w j := (by positivity : (0 : ℝ) ≤ 2 ^ (s * j) * ‖f j‖).trans (hw j)
  by_cases hjk : k + L ≤ j ∨ j + L ≤ k
  · -- Only the pieces with `|j - k| < L` contribute to the block `Δₖ`.
    have h0 : littlewoodPaleyBlockLp φ p k (mFourierCoeff (f j)) = 0 := by
      rcases hjk with hj | hj
      · exact hN₂ p (fun n ↦ hlow j n (by omega)) (by omega)
      · exact hN₁ p (hb j) (by omega)
    rw [h0, norm_zero, mul_zero]
    positivity
  · -- In the window `|k - j| < L` the decay factor is bounded below.
    have hd : |(k : ℝ) - j| ≤ L := by
      rw [abs_le]
      have h₁ : (j : ℝ) ≤ k + L := by exact_mod_cast (by omega : j ≤ k + L)
      have h₂ : (k : ℝ) ≤ j + L := by exact_mod_cast (by omega : k ≤ j + L)
      constructor <;> linarith
    exact Real.two_rpow_mul_le_of_abs_sub_le (by positivity) hK (norm_nonneg _) hd (hKf p k (f j))
      (hw j)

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
