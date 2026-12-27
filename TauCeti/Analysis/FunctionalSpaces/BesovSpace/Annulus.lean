/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecificLimits.DyadicSum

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
the terms `S_{j-1} f · Δⱼ g` of Bony's paraproduct are. Unlike for pieces localised only in
balls, no sign condition on `s` is needed: a block `Δₖ` meets only the boundedly many pieces
`uⱼ` with `|j - k|` bounded, so each block of the sum is a finite sum. For `s ≤ 0` the series
need not converge in any `Lᵖ`, which is why its sum is taken in the tempered distributions.

## The argument

Choose `L`, depending only on the bump function, `a` and `b`, with `Δₖ uⱼ = 0` unless
`|j - k| < L` (`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`).
The rest of the argument only uses this almost disjointness of the blocks, and is stated in that
generality as
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero`; it also
gives the synthesis from the blocks of an arbitrary dyadic family.

* *Convergence.* As `uⱼ` is the sum of its boundedly many blocks of index near `j`, the Bessel
  potential `J^{s-1}` costs a factor `2^{j(s-1)}`
  (`TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero`), so
  `‖J^{s-1} uⱼ‖_p ≤ C 2^{-j} wⱼ ≤ C 2^{-j} ‖w‖`. The series `∑ⱼ J^{s-1} uⱼ` therefore converges
  absolutely in `Lᵖ`, and applying the continuous map `J^{1-s}` shows that `∑ⱼ uⱼ` converges in
  the tempered distributions. This is the device used for the completeness of `B^s_{p,q}`.
* *The Besov bound.* Applying `Δₖ` to the series, `Δₖ u = ∑_{k - L ≤ j < k + L} Δₖ uⱼ`, so
  `2^{ks} ‖Δₖ u‖_p ≤ C₀ 2^{|s| L} ∑_{k - L ≤ j < k + L} wⱼ`, where `C₀` bounds the blocks on `Lᵖ`.
  The window sums of `w` have `ℓ^q` norm at most `2 L ‖w‖`
  (`lp.exists_eq_sum_Ico_sub_add_and_norm_le`).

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
`B^s_{p,q}` with `‖v‖ ≤ C ‖w‖`.

The series `∑ⱼ J^{s-1} uⱼ` converges absolutely in `Lᵖ`, since `‖J^{s-1} uⱼ‖_p` is at most a
constant times `2^{j(s-1)} ‖uⱼ‖_p`
(`TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero`), and
`J^{1-s}` maps its sum to that of `∑ⱼ uⱼ`. Each block `Δₖ` of the sum is the finite sum of the
`Δₖ uⱼ` with `|j - k| < L`. -/
theorem exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (s : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (u : ℕ → Lp F p (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j k : ℕ, k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k (u j : 𝓢'(E, F)) = 0) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖u j‖ ≤ w j) →
      ∃ v : BesovSpace F φ s p q,
        HasSum (fun j ↦ (u j : 𝓢'(E, F))) v.toDistr ∧ ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨K, hK, hJ⟩ :=
    exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ (s - 1) L
  set K' := max C₀ 0 * 2 ^ (|s| * L)
  have hK' : 0 ≤ K' := by positivity
  refine ⟨K' * (2 * L), by positivity, fun {p} _ {q} _ u w hL huw ↦ ?_⟩
  -- `uⱼ = J^{1-s} gⱼ`, and `J^{1-s}` is continuous from `Lᵖ` to the tempered distributions.
  choose g hg hgK using fun j ↦ hJ (p := p) j (u j) (hL j)
  obtain ⟨G, hG, -⟩ := exists_hasSum_and_norm_le_of_two_rpow_mul_le (t := fun j ↦ (j : ℝ)) hK
    (fun _ ↦ le_rfl) (fun j ↦ (huw j).trans ((Real.le_norm_self _).trans
      (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' w j))) hgK
  set T := besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p
  have hT (j : ℕ) : T (g j) = u j := by
    rw [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hg j,
      besselPotential_besselPotential_apply, show s - 1 + (1 - s) = 0 by ring,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  have hU : HasSum (fun j ↦ (u j : 𝓢'(E, F))) (T G) := by
    simpa only [Function.comp_def, hT] using hG.map T T.continuous
  -- `Δₖ U = ∑_{k - L ≤ j < k + L} Δₖ uⱼ`, and each `Δₖ uⱼ` is an `Lᵖ` function `fₖⱼ`.
  choose f hf hfC using fun k j ↦ hC₀ (p := p) k (u j)
  have hblock (k : ℕ) : littlewoodPaleyBlock F φ k (T G) =
      (∑ j ∈ Finset.Ico (k - L) (k + L), f k j : Lp F p (volume : Measure E)) := by
    rw [littlewoodPaleyBlock_eq_sum_Ico_of_hasSum φ hU hL k, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf k j
  -- The window sums of `w`, as an element of `ℓ^q`; they dominate the weighted blocks of `U`.
  obtain ⟨W, hW, hWn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le w L
  have hle (k : ℕ) :
      2 ^ (s * k) * ‖∑ j ∈ Finset.Ico (k - L) (k + L), f k j‖ ≤ (K' • W) k := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hW]
    exact (two_rpow_mul_norm_sum_Ico_le s (hfC k) k L).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ huw j) hK')
  obtain ⟨v, hv, hvn⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq _ _ hblock hle
  refine ⟨v, hv ▸ hU, hvn.trans ?_⟩
  calc ‖K' • W‖ = K' * ‖W‖ := by rw [norm_smul, Real.norm_of_nonneg hK']
    _ ≤ K' * (2 * L * ‖w‖) := by gcongr
    _ = K' * (2 * L) * ‖w‖ := by ring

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
