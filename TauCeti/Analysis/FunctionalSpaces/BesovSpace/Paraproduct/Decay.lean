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

/-- The decay argument common to the two paraproducts. The product of the low-frequency factor
`S_{j-N} u` and the block `Δⱼ v` is taken by an operation `B` which is additive in the first
argument, satisfies `‖B f g‖ ≤ ‖f‖ ‖g‖`, and adds spectra. -/
private theorem exists_littlewoodPaleyBlock_apply_lowPass_block_eq_and_norm_le {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      {α β : ℝ} (B : Lp G p₁ (volume : Measure E) → Lp H p₂ (volume : Measure E) →
        Lp F r (volume : Measure E)),
      (∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g) → (∀ f g, ‖B f g‖ ≤ ‖f‖ * ‖g‖) →
      (∀ (f : Lp G p₁ (volume : Measure E)) (g : Lp H p₂ (volume : Measure E)) (K₁ K₂ : Set E),
        IsCompact K₁ → IsCompact K₂ →
        IsVanishingOn (𝓕 (f : 𝓢'(E, G)) : 𝓢'(E, G)) K₁ᶜ →
        IsVanishingOn (𝓕 (g : 𝓢'(E, H)) : 𝓢'(E, H)) K₂ᶜ →
        IsVanishingOn (𝓕 (B f g : 𝓢'(E, F)) : 𝓢'(E, F)) (K₁ + K₂)ᶜ) →
      ∀ (u : BesovSpace G φ α p₁ q) (v : BesovSpace H φ β p₂ q') (k j : ℕ),
        ∃ w : Lp F r (volume : Measure E),
          littlewoodPaleyBlock F φ k (B (u.lowPass (j - N)) (v.block j) : 𝓢'(E, F)) = w ∧
          ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * (‖u.lowPass j‖ * ‖v.block j‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add (F := F) φ
    (show 0 < φ.rIn / 4 by linarith [φ.rIn_pos]) (2 * φ.rOut) M
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowPass_eq_add_and_norm_le (F := G) hN M
  refine ⟨C₀ * C₁, by positivity,
    fun {p₁ p₂ r q q'} _ _ _ {α β} B hadd hle hspec u v k j ↦ ?_⟩
  rcases le_or_gt j N with hjN | hjN
  · have hB : B 0 (v.block j) = 0 := norm_le_zero_iff.1 (by simpa using hle 0 (v.block j))
    exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN, hB], by rw [norm_zero]; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  obtain ⟨hu, hsplit⟩ := h₁ u m
  rw [show m + N + 1 - N = m + 1 by omega]
  have hv := v.coe_block (m + N + 1) ▸
    isVanishingOn_fourier_littlewoodPaleyBlock_succ φ (m + N) v.toDistr
  have hK := (isCompact_closedBall (0 : E) (2 ^ (m + N + 1) * φ.rOut)).diff
    (isOpen_ball (x := 0) (ε := 2 ^ (m + N) * φ.rIn))
  have hR : (2 : ℝ) ^ m * φ.rOut + 2 ^ (m + N + 1) * φ.rOut ≤ 2 ^ (m + N + 1) * (2 * φ.rOut) := by
    have : (2 : ℝ) ^ m * φ.rOut ≤ 2 ^ (m + N + 1) * φ.rOut :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rOut_pos.le
    linarith
  have hball := (hspec _ _ _ _ (isCompact_closedBall _ _) hK
    (u.isVanishingOn_fourier_lowPass_succ m) hv).mono (Set.compl_subset_compl.2
      ((closedBall_zero_add_diff_ball_subset _ _ _).trans
        (Set.sdiff_subset.trans (closedBall_subset_closedBall hR))))
  have hsplit' (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
      ∃ y z : Lp F r (volume : Measure E), B (u.lowPass (m + 1)) (v.block (m + N + 1)) = y + z ∧
        ‖y‖ ≤ t ^ M * (C₁ * (‖u.lowPass (m + N + 1)‖ * ‖v.block (m + N + 1)‖)) ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F))
          (ball 0 (2 ^ (m + N + 1) * (φ.rIn / 4 * t))) := by
    obtain ⟨g, h, hgh, hg, hh⟩ := hsplit t ht ht'
    refine ⟨B g (v.block (m + N + 1)), B h (v.block (m + N + 1)), by rw [hgh, hadd], ?_, ?_⟩
    · exact ((hle _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))).trans_eq (by ring)
    · exact (hspec _ _ _ _ (isCompact_closedBall _ _) hK hh hv).mono
        (Set.subset_compl_comm.1 (closedBall_add_annulus_subset_compl_ball hN m ht ht'))
  obtain ⟨w, hw, hwn⟩ := h₀ _ (m + N + 1)
    (C₁ * (‖u.lowPass (m + N + 1)‖ * ‖v.block (m + N + 1)‖))
    ((hle _ _).trans (by rw [← mul_assoc]; gcongr)) hball hsplit' k
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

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
  obtain ⟨C, hC, h⟩ :=
    exists_littlewoodPaleyBlock_apply_lowPass_block_eq_and_norm_le (F := F) (G := ℂ) (H := F) hN M
  exact ⟨C, hC, fun u v ↦ h (fun f g ↦ f • g) Lp.smul_add Lp.norm_smul_le
    (fun _ _ _ _ hK₁ hK₂ hf hg ↦ Lp.isVanishingOn_fourier_smul hK₁ hK₂ hf hg) u v⟩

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
  obtain ⟨C, hC, h⟩ :=
    exists_littlewoodPaleyBlock_apply_lowPass_block_eq_and_norm_le (F := F) (G := F) (H := ℂ) hN M
  refine ⟨C, hC, fun u v k j ↦ ?_⟩
  rw [mul_comm ‖u.block j‖]
  exact h (fun f g ↦ g • f) (fun f₁ f₂ g ↦ Lp.add_smul g f₁ f₂)
    (fun f g ↦ (Lp.norm_smul_le g f).trans_eq (mul_comm _ _))
    (fun _ _ K₁ K₂ hK₁ hK₂ hf hg ↦
      add_comm K₂ K₁ ▸ Lp.isVanishingOn_fourier_smul hK₂ hK₁ hg hf) v u k j

end TauCeti.BesovSpace
