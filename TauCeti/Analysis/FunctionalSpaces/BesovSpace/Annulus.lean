/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal

/-!
# Reconstruction from pieces with spectra in dyadic annuli

Let `0 < a`, `b`, `s ∈ ℝ` and `1 ≤ p, q ≤ ∞`. Suppose that `uⱼ ∈ Lᵖ`, `j ≥ 0`, has Fourier
transform vanishing outside the dyadic annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b` (for `j = 0`, outside the
ball of radius `b`), and that `2^{js} ‖uⱼ‖_p ≤ wⱼ` for some `w ∈ ℓ^q`. Then the series `∑ⱼ uⱼ`
converges in the tempered distributions to an element of the inhomogeneous Besov space
`B^s_{p,q}`, with

`‖∑ⱼ uⱼ‖_{B^s_{p,q}} ≤ C ‖w‖_{ℓ^q}`,

where `C` depends only on the bump function, `a`, `b` and `s`, not on `p` or `q`
(`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus`; Bahouri–Chemin–Danchin,
Lemma 2.69).

This is how Besov regularity is recognised for a sum of pieces localised in dyadic annuli, as
the terms `S_{j-N} f · Δⱼ g` of Bony's paraproduct are when the gap `N` is large enough. Unlike
for pieces localised only in balls, no sign condition on `s` is needed: a block `Δₖ` meets only the
boundedly many pieces `uⱼ` with `|j - k|` bounded, so each block of the sum is a finite sum. For
`s ≤ 0` the series need not converge in any `Lᵖ`, which is why its sum is taken in the tempered
distributions.

## The argument

Choose `L`, depending only on the bump function, `a` and `b`, with `Δₖ uⱼ = 0` unless
`|j - k| < L` (`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`).
The rest of the argument only uses this almost disjointness of the blocks, and is stated in that
generality as
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero`; it also
gives the synthesis from the blocks of an arbitrary dyadic family.

Within the window `|j - k| < L` one has `‖Δₖ uⱼ‖_p ≤ C₀ ‖uⱼ‖_p`, where `C₀` bounds the blocks on
`Lᵖ`, and hence `2^{js} ‖Δₖ uⱼ‖_p ≤ C₀ 2^{N L} 2^{-N |j - k|} wⱼ` for every `N ≥ 0`. Outside the
window the left side vanishes. So this is a case, with `N = |s| + 1`, of the reconstruction from
almost diagonal pieces
(`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.69.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution TemperedDistribution Metric
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

variable (φ : ContDiffBump (0 : E))

/-- **Reconstruction from pieces with almost disjoint blocks.** Let `s : ℝ` and `L : ℕ`. There is
`C ≥ 0`, depending only on `φ`, `s` and `L`, with the following property. Let `1 ≤ p, q ≤ ∞` and let
`uⱼ ∈ Lᵖ` satisfy `Δₖ uⱼ = 0` whenever `|j - k| ≥ L`. If `2^{js} ‖uⱼ‖_p ≤ wⱼ` for a sequence
`w ∈ ℓ^q`, then `∑ⱼ uⱼ` converges in the tempered distributions to an element `v` of the Besov space
`B^s_{p,q}` with `‖v‖ ≤ C ‖w‖`. -/
theorem exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (s : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (u : ℕ → Lp F p (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j k : ℕ, k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k (u j : 𝓢'(E, F)) = 0) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖u j‖ ≤ w j) →
      ∃ v : BesovSpace F φ s p q,
        HasSum (fun j ↦ (u j : 𝓢'(E, F))) v.toDistr ∧ ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  set K := max C₀ 0 * 2 ^ ((|s| + 1) * L)
  refine ⟨K * ∑' d : ℤ, ((2 : ℝ) ^ (|s| - (|s| + 1))) ^ d.natAbs,
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun u w hL huw ↦ ?_⟩
  refine exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le (lt_add_one |s|)
    (by positivity) _ w fun k j ↦ ?_
  have hw : 0 ≤ w j := (by positivity : (0 : ℝ) ≤ 2 ^ (s * j) * ‖u j‖).trans (huw j)
  by_cases hjk : k + L ≤ j ∨ j + L ≤ k
  · refine ⟨0, by rw [hL j k hjk, Lp.toTemperedDistribution_zero], ?_⟩
    rw [norm_zero, mul_zero]
    positivity
  · -- In the window `|k - j| < L` the decay factor is bounded below.
    obtain ⟨x, hx, hxn⟩ := hC₀ k (u j)
    refine ⟨x, hx, ?_⟩
    have hd : |(k : ℝ) - j| ≤ L := by
      rw [abs_le]
      have h₁ : (j : ℝ) ≤ k + L := by exact_mod_cast (by omega : j ≤ k + L)
      have h₂ : (k : ℝ) ≤ j + L := by exact_mod_cast (by omega : k ≤ j + L)
      constructor <;> linarith
    calc 2 ^ (s * j) * ‖x‖ ≤ 2 ^ (s * j) * (max C₀ 0 * ‖u j‖) := by
          gcongr
          exact hxn.trans (by gcongr; exact le_max_left _ _)
      _ = max C₀ 0 * 1 * (2 ^ (s * j) * ‖u j‖) := by ring
      _ ≤ max C₀ 0 * 2 ^ ((|s| + 1) * L + -((|s| + 1) * |(k : ℝ) - j|)) * w j := by
          gcongr
          · exact Real.one_le_rpow one_le_two (by
              nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ |s| + 1)])
          · exact huw j
      _ = K * 2 ^ (-((|s| + 1) * |(k : ℝ) - j|)) * w j := by
          rw [Real.rpow_add two_pos, ← mul_assoc]

/-- **Reconstruction from pieces with spectra in dyadic annuli** (Bahouri–Chemin–Danchin,
Lemma 2.69). Let `s : ℝ`, `a > 0` and `b : ℝ`. There is `C`, depending only on `φ`, `a`, `b` and
`s`, with the following property. Let `1 ≤ p, q ≤ ∞`, and let `uⱼ ∈ Lᵖ` have Fourier transform
vanishing outside the closed ball of radius `2^j b` and, for `j > 0`, on the open ball of radius
`2^j a`. If `2^{js} ‖uⱼ‖_p ≤ wⱼ` for a sequence `w ∈ ℓ^q`, then `∑ⱼ uⱼ` converges in the tempered
distributions to an element `v` of the Besov space `B^s_{p,q}` with `‖v‖ ≤ C ‖w‖`. -/
theorem exists_hasSum_toDistr_and_norm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (u : ℕ → Lp F p (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j : ℕ, 0 < j → IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖u j‖ ≤ w j) →
      ∃ v : BesovSpace F φ s p q,
        HasSum (fun j ↦ (u j : 𝓢'(E, F))) v.toDistr ∧ ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  obtain ⟨C, -, hC⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ s L
  exact ⟨C, fun {p} _ {q} _ u w hb ha' huw ↦ hC u w (fun j k ↦ hL j k _ (hb j) (ha' j)) huw⟩

end TauCeti.BesovSpace
