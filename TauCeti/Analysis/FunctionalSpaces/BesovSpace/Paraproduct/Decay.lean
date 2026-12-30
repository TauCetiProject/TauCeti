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
import TauCeti.MeasureTheory.Function.Holder

/-!
# Off-diagonal decay of the terms of Bony's paraproducts

Let `φ` be a bump function and `N` a gap with `φ.rOut ≤ 2^N φ.rIn`, and let `S_{j-N} u · Δⱼ v` be a
term of the paraproduct `T_u v`. We show that, for every `M`, its blocks satisfy

`‖Δₖ (S_{j-N} u · Δⱼ v)‖_r ≤ C 2^{-M |k - j|} ‖S_j u‖_{p₁} ‖Δⱼ v‖_{p₂}`, `1/r = 1/p₁ + 1/p₂`,

with `C` depending only on `φ`, `N` and `M`
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le`), and the same
for the terms `Δⱼ u · S_{j-N} v` of `T_v u`
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le`).

The spectrum of `S_{j-N} u` lies in the ball of radius `2^{j-N-1} φ.rOut`, and that of `Δⱼ v` in the
annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. If `φ.rOut < 2^N φ.rIn`, then the product has its
spectrum in an annulus of size `2^j`, and its blocks with `|k - j|` large vanish. In the borderline
case `φ.rOut = 2^N φ.rIn` the ball touches the annulus, and the spectrum of the product may contain
the origin. This is the case of the customary paraproduct `∑ⱼ S_{j-1} u · Δⱼ v` built from a bump
function equal to `1` on the unit ball and supported in the ball of radius `2`. There the low
frequencies of the product only involve the frequencies of `S_{j-N} u` close to the sphere of radius
`2^{j-N-1} φ.rOut`, where the smooth symbol `φ (2^{-(j-N-1)} ·)` vanishes to infinite order. The
splitting of `S_{j-N} u` near this sphere is
`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_add_and_norm_le`, and the decay of the
blocks follows from it by
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add`.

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
theorem exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.lowPass j‖ * ‖v.block j‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add (F := F) φ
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
theorem exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q) (v : BesovSpace F φ β p₂ q')
      (k j : ℕ), ∃ w : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ k
          ((u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.block j‖ * ‖v.lowPass j‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add (F := F) φ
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
