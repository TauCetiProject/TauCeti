/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Holder

/-!
# Off-diagonal decay of the terms of Bony's paraproducts

Let `φ` be a bump function and `N` a gap with `φ.rOut ≤ 2^N φ.rIn`, and let `S_{j-N} u · Δⱼ v` be a
term of the paraproduct `T_u v`. We show that, for every `M`, its blocks satisfy

`‖Δₖ (S_{j-N} u · Δⱼ v)‖_r ≤ C 2^{-M |k - j|} ‖S_j u‖_{p₁} ‖Δⱼ v‖_{p₂}`, `1/r = 1/p₁ + 1/p₂`,

with `C` depending only on `φ`, `N` and `M`
(`TauCeti.BesovSpace.exists_norm_littlewoodPaleyBlock_lowPass_smul_block_le`), and the same for the
terms `Δⱼ u · S_{j-N} v` of `T_v u`
(`TauCeti.BesovSpace.exists_norm_littlewoodPaleyBlock_block_smul_lowPass_le`).

The spectrum of `S_{j-N} u` lies in the ball of radius `2^{j-N-1} φ.rOut`, and that of `Δⱼ v` in the
annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. If `φ.rOut < 2^N φ.rIn`, then the product has its
spectrum in an annulus of size `2^j`, and its blocks with `|k - j|` large vanish. In the borderline
case `φ.rOut = 2^N φ.rIn` the ball touches the annulus, and the spectrum of the product may contain
the origin. This is the case of the customary paraproduct `∑ⱼ S_{j-1} u · Δⱼ v` built from a bump
function equal to `1` on the unit ball and supported in the ball of radius `2`. There the low
frequencies of the product only involve the frequencies of `S_{j-N} u` close to the sphere of radius
`2^{j-N-1} φ.rOut`, where the smooth symbol `φ (2^{-(j-N-1)} ·)` vanishes to infinite order. The
splitting of `S_{j-N} u` near this sphere is
`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_add_and_norm_le`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Section 2.8.1.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

/-- Decay below the diagonal. Suppose that, for `0 < t ≤ 1 / 2`, up to an error of norm at most
`t ^ M P`, the spectrum of `x ∈ Lʳ` avoids the ball of radius `2^j a t`. Then the blocks of `x` with
`k < j` satisfy `‖Δₖ x‖ ≤ C 2^{-M |k - j|} P`: take `t` comparable to `2^{k - j}`. -/
private theorem exists_norm_littlewoodPaleyBlock_le_of_lt (φ : ContDiffBump (0 : E)) {a : ℝ}
    (ha : 0 < a) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp F r (volume : Measure E), x = y + z ∧
        ‖y‖ ≤ t ^ M * P ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * (a * t)))) →
      ∀ k < j, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  have hrOut := φ.rOut_pos
  set B : ℝ := 2 * φ.rOut / a with hB
  have hB0 : 0 < B := by positivity
  set A := max C₀ 0
  refine ⟨A * (2 * B) ^ M, by positivity, fun {r} _ x j P hxP hsplit k hkj ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rw [abs_sub_comm, ← Real.pow_div_pow_pow_eq_rpow_of_le two_pos hkj.le]
  set e : ℝ := 2 ^ k / 2 ^ j with he
  -- Split at `t = B e`, unless this is large.
  rcases le_or_gt (B * e) (1 / 2) with ht | ht
  · obtain ⟨y, z, hxyz, hy, hz⟩ := hsplit (B * e) (by positivity) ht
    obtain ⟨w, hw, hwn⟩ := hC₀ k y
    have hz0 : littlewoodPaleyBlock F φ k (z : 𝓢'(E, F)) = 0 := by
      refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hz
        ((φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
          (closedBall_subset_ball ?_))
      have : 2 ^ j * (a * (B * e)) = 2 * (2 ^ k * φ.rOut) := by
        rw [hB, he]
        field_simp
      rw [this]
      linarith [show 0 < 2 ^ k * φ.rOut by positivity]
    refine ⟨w, by rw [hxyz, Lp.toTemperedDistribution_add, map_add, hz0, add_zero, hw],
      hwn.trans ?_⟩
    calc C₀ * ‖y‖ ≤ A * ((B * e) ^ M * P) :=
          mul_le_mul (le_max_left _ _) hy (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 * B * e) ^ M * P) := by gcongr; linarith
      _ = _ := by rw [mul_pow (2 * B)]; ring
  · obtain ⟨w, hw, hwn⟩ := hC₀ k x
    refine ⟨w, hw, hwn.trans ?_⟩
    calc C₀ * ‖x‖ ≤ A * (1 * P) :=
          mul_le_mul (le_max_left _ _) (by simpa using hxP) (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 * B * e) ^ M * P) := by gcongr; exact one_le_pow₀ (by linarith)
      _ = _ := by rw [mul_pow (2 * B)]; ring

/-- Decay above the diagonal. If the spectrum of `x ∈ Lʳ` lies in the closed ball of radius `2^j b`
and `‖x‖ ≤ P`, then the blocks of `x` with `j ≤ k` satisfy `‖Δₖ x‖ ≤ C 2^{-M |k - j|} P`, since only
boundedly many of them are nonzero. -/
private theorem exists_norm_littlewoodPaleyBlock_le_of_ge (φ : ContDiffBump (0 : E)) (b : ℝ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → IsVanishingOn (𝓕 (x : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ →
      ∀ k ≥ j, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨L, hL⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  set A := max C₀ 0
  refine ⟨A * (2 ^ L) ^ M, by positivity, fun {r} _ x j P hxP hxb k hjk ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rw [← Real.pow_div_pow_pow_eq_rpow_of_le two_pos hjk]
  rcases le_or_gt (j + L) k with hk | hk
  · exact ⟨0, by rw [hL j k _ hxb hk, Lp.toTemperedDistribution_zero], by
      rw [norm_zero]; positivity⟩
  · obtain ⟨w, hw, hwn⟩ := hC₀ k x
    refine ⟨w, hw, hwn.trans ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ L * (2 ^ j / 2 ^ k) := by
      rw [← mul_div_assoc, one_le_div (by positivity), ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    calc C₀ * ‖x‖ ≤ A * (1 * P) :=
          mul_le_mul (le_max_left _ _) (by simpa using hxP) (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 ^ L * (2 ^ j / 2 ^ k)) ^ M * P) := by gcongr; exact one_le_pow₀ h1
      _ = _ := by rw [mul_pow (2 ^ L)]; ring

/-- The bounds of `exists_norm_littlewoodPaleyBlock_le_of_lt` and
`exists_norm_littlewoodPaleyBlock_le_of_ge` together. -/
private theorem exists_norm_littlewoodPaleyBlock_le_of_eq_add (φ : ContDiffBump (0 : E)) {a : ℝ}
    (ha : 0 < a) (b : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → IsVanishingOn (𝓕 (x : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp F r (volume : Measure E), x = y + z ∧
        ‖y‖ ≤ t ^ M * P ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * (a * t)))) →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_littlewoodPaleyBlock_le_of_lt (F := F) φ ha M
  obtain ⟨C₂, -, h₂⟩ := exists_norm_littlewoodPaleyBlock_le_of_ge (F := F) φ b M
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun x j P hxP hxb hsplit k ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rcases lt_or_ge k j with hkj | hjk
  · obtain ⟨w, hw, hwn⟩ := h₁ x j P hxP hsplit k hkj
    exact ⟨w, hw, hwn.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨w, hw, hwn⟩ := h₂ x j P hxP hxb k hjk
    exact ⟨w, hw, hwn.trans (by gcongr; exact le_max_right _ _)⟩

variable {φ : ContDiffBump (0 : E)} {N : ℕ}

/-- The cut-off `S_{m+1} u` is bounded by `S_{m+N+1} u`, and so is its part with frequencies close
to the sphere of radius `2^m φ.rOut`, with a factor `t ^ M`. -/
private theorem exists_lowPass_eq_add_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (u : BesovSpace F φ s p q) (m : ℕ),
      ‖u.lowPass (m + 1)‖ ≤ C * ‖u.lowPass (m + N + 1)‖ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        ∃ g h : Lp F p (volume : Measure E), u.lowPass (m + 1) = g + h ∧
          ‖g‖ ≤ C * t ^ M * ‖u.lowPass (m + N + 1)‖ ∧
          IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F))
            (closedBall 0 (2 ^ m * (φ.rOut / (1 + t))))ᶜ := by
  obtain ⟨C, hC, hsplit⟩ := exists_littlewoodPaleyLowPass_succ_eq_add_and_norm_le (F := F) φ M
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨max A C, le_max_of_le_right hC, fun {s p q} _ u m ↦ ?_⟩
  have habs : littlewoodPaleyLowPass F φ (m + 1) (u.lowPass (m + N + 1) : 𝓢'(E, F)) =
      u.lowPass (m + 1) := by
    rw [coe_lowPass, coe_lowPass, littlewoodPaleyLowPass_succ_littlewoodPaleyLowPass φ hN]
  constructor
  · obtain ⟨g, hg, hgn⟩ :=
      exists_littlewoodPaleyLowPass_succ_eq_and_norm_le φ m (u.lowPass (m + N + 1))
    rw [Lp.toTemperedDistribution_injective (habs.symm.trans hg)]
    exact hgn.trans (by gcongr; exact le_max_left _ _)
  · intro t ht ht'
    obtain ⟨g, h, hgh, hg, hh⟩ := hsplit m (u.lowPass (m + N + 1)) t ht ht'
    exact ⟨g, h, Lp.toTemperedDistribution_injective (habs.symm.trans hgh),
      hg.trans (by gcongr; exact le_max_right _ _), hh⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding a ball of radius `2^m φ.rOut / (1 + t)` to the annulus carrying `Δ_{m+N+1}` avoids the
ball of radius `2^{m+N+1} (φ.rIn / 4) t`. -/
private theorem closedBall_add_annulus_subset_compl_ball (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (m : ℕ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    closedBall (0 : E) (2 ^ m * (φ.rOut / (1 + t))) +
        (closedBall 0 (2 ^ (m + N + 1) * φ.rOut) \ ball 0 (2 ^ (m + N) * φ.rIn)) ⊆
      (ball 0 (2 ^ (m + N + 1) * (φ.rIn / 4 * t)))ᶜ := by
  refine (closedBall_zero_add_diff_ball_subset _ _ _).trans fun ξ hξ ↦
    fun h ↦ hξ.2 (ball_subset_ball ?_ h)
  have hrIn := φ.rIn_pos
  have h1 : 2 ^ m * (φ.rOut / (1 + t)) ≤ 2 ^ (m + N) * φ.rIn * (1 - t / 2) := by
    calc 2 ^ m * (φ.rOut / (1 + t)) ≤ 2 ^ m * (2 ^ N * φ.rIn / (1 + t)) := by gcongr
      _ = 2 ^ (m + N) * φ.rIn * (1 / (1 + t)) := by rw [pow_add]; ring
      _ ≤ _ := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        nlinarith
  rw [pow_succ]
  linarith

/-- **Off-diagonal decay of the terms of the paraproduct `T_u v`.** Let `φ.rOut ≤ 2^N φ.rIn` and let
`M` be a natural number. There is `C ≥ 0`, depending only on `φ`, `N` and `M`, such that, for
`1/r = 1/p₁ + 1/p₂`, the block `Δₖ (S_{j-N} u · Δⱼ v)` is an `Lʳ` function of norm at most
`C 2^{-M |k - j|} ‖S_j u‖_{p₁} ‖Δⱼ v‖_{p₂}`. -/
theorem exists_norm_littlewoodPaleyBlock_lowPass_smul_block_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.lowPass j‖ * ‖v.block j‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_littlewoodPaleyBlock_le_of_eq_add (F := F) φ
    (show 0 < φ.rIn / 4 by linarith [φ.rIn_pos]) (2 * φ.rOut) M
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowPass_eq_add_and_norm_le (F := ℂ) hN M
  refine ⟨C₀ * C₁, by positivity, fun {p₁ p₂ r q q'} _ _ _ _ {α β} u v k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN], by rw [norm_zero]; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  obtain ⟨hu, hsplit⟩ := h₁ u m
  have hspec := isVanishingOn_fourier_lowPass_smul_block (r := r) N (m + N + 1) u v
  rw [show m + N + 1 - N = m + 1 by omega] at hspec ⊢
  have hsplit' (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
      ∃ y z : Lp F r (volume : Measure E), u.lowPass (m + 1) • v.block (m + N + 1) = y + z ∧
        ‖y‖ ≤ t ^ M * (C₁ * (‖u.lowPass (m + N + 1)‖ * ‖v.block (m + N + 1)‖)) ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F))
          (ball 0 (2 ^ (m + N + 1) * (φ.rIn / 4 * t))) := by
    obtain ⟨g, h, hgh, hg, hh⟩ := hsplit t ht ht'
    refine ⟨g • v.block (m + N + 1), h • v.block (m + N + 1), by rw [hgh, Lp.smul_add], ?_, ?_⟩
    · calc ‖g • v.block (m + N + 1)‖
          ≤ C₁ * t ^ M * ‖u.lowPass (m + N + 1)‖ * ‖v.block (m + N + 1)‖ :=
            (Lp.norm_smul_le _ _).trans (by gcongr)
        _ = _ := by ring
    · refine (Lp.isVanishingOn_fourier_smul (r := r) (isCompact_closedBall _ _)
        ((isCompact_closedBall _ _).diff isOpen_ball) hh (v.coe_block (m + N + 1) ▸
          isVanishingOn_fourier_littlewoodPaleyBlock_succ φ (m + N) v.toDistr)).mono ?_
      exact Set.subset_compl_comm.1 (closedBall_add_annulus_subset_compl_ball hN m ht ht')
  obtain ⟨w, hw, hwn⟩ := h₀ (u.lowPass (m + 1) • v.block (m + N + 1)) (m + N + 1)
    (C₁ * (‖u.lowPass (m + N + 1)‖ * ‖v.block (m + N + 1)‖))
    ((Lp.norm_smul_le _ _).trans (by rw [← mul_assoc]; gcongr))
    (hspec.mono (Set.compl_subset_compl.2 Set.sdiff_subset)) hsplit' k
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

/-- **Off-diagonal decay of the terms of the paraproduct `T_v u`.** Let `φ.rOut ≤ 2^N φ.rIn` and let
`M` be a natural number. There is `C ≥ 0`, depending only on `φ`, `N` and `M`, such that, for
`1/r = 1/p₁ + 1/p₂`, the block `Δₖ (Δⱼ u · S_{j-N} v)` is an `Lʳ` function of norm at most
`C 2^{-M |k - j|} ‖Δⱼ u‖_{p₁} ‖S_j v‖_{p₂}`. Here the low-frequency factor is vector-valued. -/
theorem exists_norm_littlewoodPaleyBlock_block_smul_lowPass_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.block j‖ * ‖v.lowPass j‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_littlewoodPaleyBlock_le_of_eq_add (F := F) φ
    (show 0 < φ.rIn / 4 by linarith [φ.rIn_pos]) (2 * φ.rOut) M
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowPass_eq_add_and_norm_le (F := F) hN M
  refine ⟨C₀ * C₁, by positivity, fun {p₁ p₂ r q q'} _ _ _ _ {α β} u v k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN], by rw [norm_zero]; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  obtain ⟨hv, hsplit⟩ := h₁ v m
  have hspec := isVanishingOn_fourier_block_smul_lowPass (r := r) N (m + N + 1) u v
  rw [show m + N + 1 - N = m + 1 by omega] at hspec ⊢
  have hsplit' (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
      ∃ y z : Lp F r (volume : Measure E), u.block (m + N + 1) • v.lowPass (m + 1) = y + z ∧
        ‖y‖ ≤ t ^ M * (C₁ * (‖u.block (m + N + 1)‖ * ‖v.lowPass (m + N + 1)‖)) ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F))
          (ball 0 (2 ^ (m + N + 1) * (φ.rIn / 4 * t))) := by
    obtain ⟨g, h, hgh, hg, hh⟩ := hsplit t ht ht'
    refine ⟨u.block (m + N + 1) • g, u.block (m + N + 1) • h, by rw [hgh, Lp.add_smul], ?_, ?_⟩
    · calc ‖u.block (m + N + 1) • g‖
          ≤ ‖u.block (m + N + 1)‖ * (C₁ * t ^ M * ‖v.lowPass (m + N + 1)‖) :=
            (Lp.norm_smul_le _ _).trans (by gcongr)
        _ = _ := by ring
    · refine (Lp.isVanishingOn_fourier_smul (r := r)
        ((isCompact_closedBall _ _).diff isOpen_ball) (isCompact_closedBall _ _)
          (u.coe_block (m + N + 1) ▸
            isVanishingOn_fourier_littlewoodPaleyBlock_succ φ (m + N) u.toDistr) hh).mono ?_
      exact Set.subset_compl_comm.1 ((add_comm _ _).subset.trans
        (closedBall_add_annulus_subset_compl_ball hN m ht ht'))
  obtain ⟨w, hw, hwn⟩ := h₀ (u.block (m + N + 1) • v.lowPass (m + 1)) (m + N + 1)
    (C₁ * (‖u.block (m + N + 1)‖ * ‖v.lowPass (m + N + 1)‖))
    ((Lp.norm_smul_le _ _).trans (by rw [mul_left_comm]; gcongr))
    (hspec.mono (Set.compl_subset_compl.2 Set.sdiff_subset)) hsplit' k
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

end TauCeti.BesovSpace
