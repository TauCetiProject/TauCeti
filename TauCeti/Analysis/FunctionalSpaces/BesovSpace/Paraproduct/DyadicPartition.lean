/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicBlock
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Decay
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Resonant
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bony's paraproduct and resonant estimates for an arbitrary smooth cutoff function

Let `χ` be a smooth function on `ℝᵈ` equal to `1` on the ball of radius `ρ > 0` and to `0` outside
the ball of radius `R`, and let `ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` be its dyadic
partition (`TauCeti.IsDyadicTelescope`). Write `Pⱼ = ψⱼ(D)` for the blocks and `Sⱼ = ∑_{k < j} Pₖ`
for the low-frequency cut-offs. For a gap `N`, the pairs of block indices split into three classes,
and the product of `u` and `v` splits into

`T_u v = ∑ⱼ S_{j-N} u · Pⱼ v`, `T_v u = ∑ⱼ Pⱼ u · S_{j-N} v`,
`R(u, v) = ∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v`.

This file proves the estimates of Bahouri–Chemin–Danchin, Theorems 2.82 and 2.85, for these series.
Let `R ≤ 2^N ρ`, `1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`.

* `T_u v` maps `L^{p₁} × B^β_{p₂,q}` to `B^β_{r,q}` for every real `β`, and
  `B^α_{p₁,q₁} × B^β_{p₂,q₂}` to `B^{α+β}_{r,q}` for `α < 0`. The same holds for `T_v u` with the
  roles of the factors exchanged.
* `R(u, v)` maps `B^α_{p₁,q₁} × B^β_{p₂,q₂}` to `B^{α+β}_{r,q}` for `α + β > 0`. This needs no
  condition on `N` and holds for the blocks of any smooth dyadic family.

The constants depend on the cutoff function, the gap and the regularities, but not on the exponents
`p₁, p₂, r, q₁, q₂, q`. The customary choice `ρ = 1`, `R = 2`, `N = 1` is allowed. In this case the
spectra of `S_{j-1} u` and `Pⱼ v` touch, and the terms of `T_u v` are not localized in annuli; see
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Decay`.

The Besov spaces are those of a fixed bump function `φ`, which need not be related to `χ`; every
smooth dyadic partition defines the same spaces
(`TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`). For the Littlewood–Paley
partition of `φ` itself, the series are the continuous bilinear maps
`TauCeti.BesovSpace.paraproductLpCLM`, `TauCeti.BesovSpace.paraproductNegCLM` and
`TauCeti.BesovSpace.resonantCLM`.

## Main declarations

* `TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le` and
  `TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg`: the
  estimates for `T_u v` with `u ∈ L^{p₁}`, and with `u ∈ B^α_{p₁,q₁}`, `α < 0`.
* `TauCeti.IsDyadicTelescope.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le` and
  `TauCeti.IsDyadicTelescope.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_neg`: the
  estimates for `T_v u`.
* `TauCeti.IsDyadicFamily.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le`: the
  resonant estimate.
* `TauCeti.BesovSpace.tendsto_dyadicLowPass_smul_dyadicLowPass_of_hasSum`: Bony's decomposition, as
  the limit of the products `S_M u · S_M v`.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.1.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
open TauCeti.BesovSpace
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ : ℕ → E → ℝ}

namespace TauCeti

/-! ### The paraproducts -/

namespace IsDyadicTelescope

variable {χ : E → ℝ} {ρ R : ℝ} {N : ℕ}

/-- The terms `B (S (j - N)) (g j)` of a paraproduct series vanish for `j ≤ N` when `B (S 0) = 0`,
so the off-diagonal decay of the blocks of the terms of index `j = m + N + 1` holds for all `j`. -/
private theorem exists_littlewoodPaleyBlock_apply_tsub_eq_and_norm_le {X Y : Type*}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (φ : ContDiffBump (0 : E)) {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (B : X → Y → Lp F r (volume : Measure E)) (S : ℕ → X) (g : ℕ → Y) (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) (h0 : ∀ y, B (S 0) y = 0)
    (h : ∀ m k, ∃ w : Lp F r (volume : Measure E),
      littlewoodPaleyBlock F φ k (B (S (m + 1)) (g (m + N + 1)) : 𝓢'(E, F)) = w ∧
      ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - (m + N + 1 : ℕ)|)) * c (m + N + 1)) (k j : ℕ) :
    ∃ w : Lp F r (volume : Measure E),
      littlewoodPaleyBlock F φ k (B (S (j - N)) (g j) : 𝓢'(E, F)) = w ∧
      ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * c j := by
  rcases le_or_gt j N with hjN | hjN
  · exact ⟨0, by simp [Nat.sub_eq_zero_of_le hjN, h0], by rw [norm_zero]; have := hc j; positivity⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + N + 1 := ⟨j - N - 1, by omega⟩
  rw [show m + N + 1 - N = m + 1 by omega]
  exact h m k

/-- The paraproduct series `∑ⱼ S_{j-N} u · Pⱼ v` converges in `B^s_{r,q}` as soon as `S_{j-N} u` is
a truncation of functions `fⱼ` such that `2^{js} ‖fⱼ‖ ‖Pⱼ v‖` is dominated by a sequence in
`ℓ^q`. -/
private theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α β : ℝ}
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
      (f : ℕ → Lp ℂ p₁ (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ m, fourierMultiplierCLM ℂ (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ))
        (f (m + N + 1) : 𝓢'(E, ℂ)) =
          dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (m + 1) u) →
      (∀ j : ℕ, 2 ^ (s * j) *
        (‖f j‖ * ‖dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) u •
          dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq (F := F) φ
      h.toSchwartzMap h.support_toSchwartzMap_subset h.pos hN R (⌊|s|⌋₊ + 1)
  refine ⟨_, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity),
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ {α β} u v f w hf hw ↦
      exists_hasSum_toDistr_and_norm_le_of_norm_littlewoodPaleyBlock_le_mul hC s _ ?_ w hw⟩
  exact exists_littlewoodPaleyBlock_apply_tsub_eq_and_norm_le φ hC
    (fun (x : Lp ℂ p₁ (volume : Measure E)) (y : Lp F p₂ (volume : Measure E)) ↦
      (x • y : Lp F r (volume : Measure E)))
    (dyadicLowPass h.isDyadicPartition.toIsDyadicFamily · u)
    (dyadicBlock h.isDyadicPartition.toIsDyadicFamily · v)
    (fun j ↦ ‖f j‖ * ‖dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v‖)
    (fun _ ↦ by positivity) (fun _ ↦ by simp) fun m ↦
      hdecay m (by simpa only [toSchwartzMap_apply] using hf m)
        (isVanishingOn_fourier_dyadicBlock_succ h (m + N) v)

/-- The paraproduct series `∑ⱼ Pⱼ u · S_{j-N} v` converges in `B^s_{r,q}` as soon as `S_{j-N} v` is
a truncation of functions `fⱼ` such that `2^{js} ‖Pⱼ u‖ ‖fⱼ‖` is dominated by a sequence in
`ℓ^q`. -/
private theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α β : ℝ}
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
      (f : ℕ → Lp F p₂ (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ m, fourierMultiplierCLM F (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ))
        (f (m + N + 1) : 𝓢'(E, F)) =
          dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (m + 1) v) →
      (∀ j : ℕ, 2 ^ (s * j) *
        (‖dyadicBlock h.isDyadicPartition.toIsDyadicFamily j u‖ * ‖f j‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((dyadicBlock h.isDyadicPartition.toIsDyadicFamily j u •
          dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    exists_littlewoodPaleyBlock_smul_eq_and_norm_le_of_fourierMultiplierCLM_eq' (F := F) φ
      h.toSchwartzMap h.support_toSchwartzMap_subset h.pos hN R (⌊|s|⌋₊ + 1)
  refine ⟨_, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity),
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ {α β} u v f w hf hw ↦
      exists_hasSum_toDistr_and_norm_le_of_norm_littlewoodPaleyBlock_le_mul hC s _ ?_ w hw⟩
  exact exists_littlewoodPaleyBlock_apply_tsub_eq_and_norm_le φ hC
    (fun (x : Lp F p₂ (volume : Measure E)) (y : Lp ℂ p₁ (volume : Measure E)) ↦
      (y • x : Lp F r (volume : Measure E)))
    (dyadicLowPass h.isDyadicPartition.toIsDyadicFamily · v)
    (dyadicBlock h.isDyadicPartition.toIsDyadicFamily · u)
    (fun j ↦ ‖dyadicBlock h.isDyadicPartition.toIsDyadicFamily j u‖ * ‖f j‖)
    (fun _ ↦ by positivity) (fun _ ↦ by simp) fun m ↦
      hdecay m (by simpa only [toSchwartzMap_apply] using hf m)
        (isVanishingOn_fourier_dyadicBlock_succ h (m + N) u)

/-- **The paraproduct estimate for a low-frequency factor in `L^{p₁}`, with an arbitrary cutoff**
(Bahouri–Chemin–Danchin, Theorem 2.82). Let `ψ` be the dyadic partition of a smooth cutoff function
which is `1` on the ball of radius `ρ` and `0` outside the ball of radius `R`, and let `R ≤ 2^N ρ`.
There is `C ≥ 0`, depending only on `ψ`, `φ`, `N` and `β`, with the following property for all
exponents with `1/r = 1/p₁ + 1/p₂`. If the tempered distribution of `u` is a function `f ∈ L^{p₁}`
and `v ∈ B^β_{p₂,q}`, then `T_u v = ∑ⱼ S_{j-N} u · Pⱼ v` converges in the tempered distributions to
an element of `B^β_{r,q}` of norm at most `C ‖f‖ ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α : ℝ}
      (u : BesovSpace ℂ φ α p₁ q₁) {f : Lp ℂ p₁ (volume : Measure E)}, u.toDistr = f →
      ∀ v : BesovSpace F φ β p₂ q, ∃ y : BesovSpace F φ β r q,
        HasSum (fun j ↦ ((dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) u •
          dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := h.exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_le (F := F) φ hN β
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_norm_weightedDyadicBlocks_le (F := F) h.isDyadicPartition.toIsDyadicFamily φ β
  refine ⟨C₁ * C₂, by positivity, fun {p₁ p₂ r q₁ q} _ _ _ _ _ _ {α} u {f} hf v ↦ ?_⟩
  obtain ⟨y, hy, hyn⟩ := h₁ (r := r) u v (fun _ ↦ f)
    (‖f‖ • lp.toNorm (weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v))
    (fun m ↦ by rw [coe_dyadicLowPass_succ h, hf]) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
        norm_weightedDyadicBlocks_apply, mul_left_comm]
  refine ⟨y, hy, hyn.trans ?_⟩
  rw [norm_smul, norm_norm, lp.norm_toNorm]
  calc C₁ * (‖f‖ * ‖weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v‖)
      ≤ C₁ * (‖f‖ * (C₂ * ‖v‖)) := by gcongr; exact h₂ v
    _ = C₁ * C₂ * ‖f‖ * ‖v‖ := by ring

/-- **The paraproduct estimate for a low-frequency factor in `L^{p₂}`, with an arbitrary cutoff**,
for `T_v u = ∑ⱼ Pⱼ u · S_{j-N} v`, whose low-frequency factor is the vector-valued one. See
`TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le (h : IsDyadicTelescope χ ρ R ψ)
    (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (u : BesovSpace ℂ φ α p₁ q) {β : ℝ}
      (v : BesovSpace F φ β p₂ q₂) {g : Lp F p₂ (volume : Measure E)}, v.toDistr = g →
      ∃ y : BesovSpace F φ α r q,
        HasSum (fun j ↦ ((dyadicBlock h.isDyadicPartition.toIsDyadicFamily j u •
          dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := h.exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_le (F := F) φ hN α
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_norm_weightedDyadicBlocks_le (F := ℂ) h.isDyadicPartition.toIsDyadicFamily φ α
  refine ⟨C₁ * C₂, by positivity, fun {p₁ p₂ r q q₂} _ _ _ _ _ _ u {β} v {g} hg ↦ ?_⟩
  obtain ⟨y, hy, hyn⟩ := h₁ (r := r) u v (fun _ ↦ g)
    (‖g‖ • lp.toNorm (weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily u))
    (fun m ↦ by rw [coe_dyadicLowPass_succ h, hg]) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
        norm_weightedDyadicBlocks_apply, mul_comm ‖g‖, mul_assoc]
  refine ⟨y, hy, hyn.trans ?_⟩
  rw [norm_smul, norm_norm, lp.norm_toNorm]
  calc C₁ * (‖g‖ * ‖weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily u‖)
      ≤ C₁ * (‖g‖ * (C₂ * ‖u‖)) := by gcongr; exact h₂ u
    _ = C₁ * C₂ * ‖u‖ * ‖g‖ := by ring

/-- **The cut-offs for `χ` are truncations of wider cut-offs for `φ`.** If `R ≤ 2^L φ.rIn` and
`m + L ≤ n`, the symbol of `S_{n+1}` for `φ` equals `1` on the support of `χ (2^{-m} ·)`. -/
private theorem fourierMultiplierCLM_lowPass_eq_dyadicLowPass (h : IsDyadicTelescope χ ρ R ψ)
    {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {L m n : ℕ}
    (hL : R ≤ 2 ^ L * φ.rIn) (hmn : m + L ≤ n) (u : BesovSpace F φ s p q) :
    fourierMultiplierCLM F (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ))
      (u.lowPass (n + 1) : 𝓢'(E, F)) =
        dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (m + 1) u := by
  have hm : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  have hgrowth : (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by
    simpa only [SchwartzMap.coe_dilate, toSchwartzMap_apply] using
      (h.toSchwartzMap.dilate hm).hasTemperateGrowth
  rw [coe_dyadicLowPass_succ h, coe_lowPass_succ]
  refine fourierMultiplierCLM_fourierMultiplierCLM_inv_smul_of_support_subset φ (by positivity)
    hgrowth (fun ξ hξ ↦ mem_closedBall_zero_iff.2 ?_) _
  have hξ' : χ (((2 : ℝ) ^ m)⁻¹ • ξ) ≠ 0 := fun h0 ↦ hξ (by simp [h0])
  calc ‖ξ‖ ≤ 2 ^ m * R := (norm_inv_smul_le_iff (by positivity)).1
        (mem_closedBall_zero_iff.1 (h.support_subset hξ'))
    _ ≤ 2 ^ (m + L) * φ.rIn := by rw [pow_add, mul_assoc]; gcongr
    _ ≤ 2 ^ n * φ.rIn :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmn) φ.rIn_pos.le

/-- For `u ∈ B^α_{p₁,q₁}` with `α < 0` and `v ∈ B^β_{p₂,q₂}`, the low-frequency cut-offs of `u` for
the partition `ψ` are truncations of functions `fⱼ`, namely of wider cut-offs of `u` for the
partition of `φ`, such that `2^{(α+β)j} ‖fⱼ‖ ‖Pⱼ v‖` is dominated by a sequence in `ℓ^q` of norm
`O(‖u‖ ‖v‖)`. -/
private theorem exists_eq_dyadicLowPass_and_exists_lp_le {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (h : IsDyadicTelescope χ ρ R ψ) (φ : ContDiffBump (0 : E)) (N : ℕ) {α : ℝ} (hα : α < 0)
    (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)]
      [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace G φ α p₁ q₁) (v : BesovSpace H φ β p₂ q₂),
      ∃ (f : ℕ → Lp G p₁ (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
        (∀ m, fourierMultiplierCLM G (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ))
          (f (m + N + 1) : 𝓢'(E, G)) =
            dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (m + 1) u) ∧
        (∀ j : ℕ, 2 ^ ((α + β) * j) *
          (‖f j‖ * ‖dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v‖) ≤ w j) ∧
        ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, R < 2 ^ L * φ.rIn := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (R / φ.rIn) one_lt_two
    exact ⟨L, (div_lt_iff₀ φ.rIn_pos).1 hL⟩
  obtain ⟨C, hC, hCv⟩ :=
    exists_norm_weightedDyadicBlocks_le (F := H) h.isDyadicPartition.toIsDyadicFamily φ β
  have hden : 0 ≤ ((2 : ℝ) ^ (-α) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hα)).le)
  refine ⟨2 ^ (-α * L) * (2 ^ (-α) - 1)⁻¹ * C, by positivity,
    fun {p₁ p₂ q₁ q₂ q} _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := exists_lp_lowPass_sub_le_of_neg hα 0 u
  let a' : lp (fun _ : ℕ ↦ ℝ) q₁ := ⟨fun j ↦ a (j + L), (memℓp_nat_add_iff L).2 (lp.memℓp a)⟩
  have ha' : ‖a'‖ ≤ ‖a‖ := lp.norm_le_of_forall_eq_nat_add L fun _ ↦ rfl
  set b := lp.toNorm (weightedDyadicBlocks h.isDyadicPartition.toIsDyadicFamily v)
  refine ⟨fun j ↦ u.lowPass (j + L), (2 : ℝ) ^ (-α * L) • lp.mulL ℝ ℝ q a' b, fun m ↦ ?_,
    fun j ↦ ?_, ?_⟩
  · simpa only [show m + N + 1 + L = m + N + L + 1 by omega] using
      h.fourierMultiplierCLM_lowPass_eq_dyadicLowPass (n := m + N + L) hL.le (by omega) u
  · have h1 : (2 : ℝ) ^ (α * j) * ‖u.lowPass (j + L)‖ ≤ 2 ^ (-α * L) * a (j + L) := by
      have := ha (j + L)
      rw [Nat.sub_zero, Nat.cast_add, mul_add, Real.rpow_add two_pos] at this
      calc (2 : ℝ) ^ (α * j) * ‖u.lowPass (j + L)‖
          = 2 ^ (-α * L) * (2 ^ (α * j) * 2 ^ (α * L) * ‖u.lowPass (j + L)‖) := by
            rw [neg_mul, Real.rpow_neg two_pos.le]
            field_simp
        _ ≤ _ := by gcongr
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, lp.coe_toNorm,
      norm_weightedDyadicBlocks_apply, add_mul, Real.rpow_add two_pos, mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (mul_assoc _ _ _)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ (-α * L) * ‖lp.mulL ℝ ℝ q a' b‖
        ≤ 2 ^ (-α * L) * (((2 ^ (-α) - 1)⁻¹ * ‖u‖) * (C * ‖v‖)) := by
          gcongr
          refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a' b).trans ?_
          rw [lp.norm_toNorm]
          gcongr
          exacts [ha'.trans han, hCv v]
      _ = _ := by ring

/-- **The paraproduct estimate for a low-frequency factor of negative regularity, with an arbitrary
cutoff** (Bahouri–Chemin–Danchin, Theorem 2.82). Let `ψ` be the dyadic partition of a smooth cutoff
function which is `1` on the ball of radius `ρ` and `0` outside the ball of radius `R`, let
`R ≤ 2^N ρ` and `α < 0`. There is `C ≥ 0`, depending only on `ψ`, `φ`, `N`, `α` and `β`, with the
following property for all exponents with `1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`. For
`u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the series `T_u v = ∑ⱼ S_{j-N} u · Pⱼ v` converges in the
tempered distributions to an element of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg
    (h : IsDyadicTelescope χ ρ R ψ) (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) {α : ℝ}
    (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) u •
          dyadicBlock h.isDyadicPartition.toIsDyadicFamily j v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    h.exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_le (F := F) φ hN (α + β)
  obtain ⟨C₂, hC₂, h₂⟩ := h.exists_eq_dyadicLowPass_and_exists_lp_le (G := ℂ) (H := F) φ N hα β
  refine ⟨C₁ * C₂, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨f, w, hf, hw, hwn⟩ := h₂ (q := q) u v
  obtain ⟨y, hy, hyn⟩ := h₁ (r := r) u v f w hf hw
  exact ⟨y, hy, (hyn.trans (mul_le_mul_of_nonneg_left hwn hC₁)).trans_eq (by ring)⟩

/-- **The paraproduct estimate for a low-frequency factor of negative regularity, with an arbitrary
cutoff**, for `T_v u = ∑ⱼ Pⱼ u · S_{j-N} v` with `β < 0`, whose low-frequency factor is the
vector-valued one. See
`TauCeti.IsDyadicTelescope.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_neg
    (h : IsDyadicTelescope χ ρ R ψ) (φ : ContDiffBump (0 : E)) (hN : R ≤ 2 ^ N * ρ) (α : ℝ) {β : ℝ}
    (hβ : β < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock h.isDyadicPartition.toIsDyadicFamily j u •
          dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (j - N) v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    h.exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_le (F := F) φ hN (α + β)
  obtain ⟨C₂, hC₂, h₂⟩ := h.exists_eq_dyadicLowPass_and_exists_lp_le (G := F) (H := ℂ) φ N hβ α
  refine ⟨C₁ * C₂, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  have : q₂.HolderTriple q₁ q := .symm
  obtain ⟨f, w, hf, hw, hwn⟩ := h₂ (q := q) v u
  obtain ⟨y, hy, hyn⟩ := h₁ (r := r) u v f w hf fun j ↦ by
    rw [add_comm α β, mul_comm ‖dyadicBlock _ j u‖]
    exact hw j
  exact ⟨y, hy, (hyn.trans (mul_le_mul_of_nonneg_left hwn hC₁)).trans_eq (by ring)⟩

end IsDyadicTelescope

/-! ### The resonant term -/

/-- **The resonant estimate for an arbitrary smooth dyadic family** (Bahouri–Chemin–Danchin,
Theorem 2.85). Let `ψ` be a smooth dyadic family, `N` a gap and `0 < α + β`. There is `C ≥ 0`,
depending only on `ψ`, `φ`, `N`, `α` and `β`, with the following property for all exponents with
`1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`. For `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the
series `R(u, v) = ∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v` converges in the tempered distributions to an
element of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem IsDyadicFamily.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le
    (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) (N : ℕ) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_one_add_norm
  have hb' (j : ℕ) (ξ : E) (hξ : ψ j ξ ≠ 0) : ‖ξ‖ ≤ 2 ^ j * max b 0 :=
    (hb j ξ hξ).1.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_hasSum_smul_sum_Icc_and_norm_le (F := F) φ N hαβ (le_max_right b 0)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_weightedDyadicBlocks_le (F := ℂ) hψ φ α
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ φ β
  refine ⟨C₀ * C₁ * C₂, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨y, hy, hyn⟩ := h₀ (r := r) (q := q) (dyadicBlock hψ · u)
    (dyadicBlock hψ · v)
    (lp.toNorm (weightedDyadicBlocks hψ u))
    (lp.toNorm (weightedDyadicBlocks hψ v))
    (isVanishingOn_fourier_dyadicBlock _ hb' u) (isVanishingOn_fourier_dyadicBlock _ hb' v)
    (fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply])
    (fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply])
  refine ⟨y, hy, hyn.trans ?_⟩
  rw [lp.norm_toNorm, lp.norm_toNorm]
  calc C₀ * ‖weightedDyadicBlocks hψ u‖ *
        ‖weightedDyadicBlocks hψ v‖
      ≤ C₀ * (C₁ * ‖u‖) * (C₂ * ‖v‖) := by gcongr; exacts [h₁ u, h₂ v]
    _ = C₀ * C₁ * C₂ * ‖u‖ * ‖v‖ := by ring

/-! ### The decomposition -/

/-- **Bony's decomposition for an arbitrary smooth dyadic family.** Let `N` be a gap. If the
paraproducts `∑ⱼ S_{j-N} u · Pⱼ v` and `∑ⱼ Pⱼ u · S_{j-N} v` have sums `T₁` and `T₂` in the
tempered distributions, and the truncated resonant sums
`∑_{j < M} Pⱼ u · ∑_{k < M, |k - j| ≤ N} Pₖ v` converge to `T₃`, then the products
`S_M u · S_M v` of the low-frequency cut-offs converge to `T₁ + T₂ + T₃`. If `0 < α + β` and the
resonant series `∑ⱼ Pⱼ u · ∑_{|k - j| ≤ N} Pₖ v` has a sum, the truncated resonant sums converge to
it, by `TauCeti.BesovSpace.tendsto_sum_smul_sum_of_hasSum` and
`TauCeti.BesovSpace.rpow_mul_norm_dyadicBlock_le`. -/
theorem BesovSpace.tendsto_dyadicLowPass_smul_dyadicLowPass_of_hasSum (hψ : IsDyadicFamily ψ)
    {φ : ContDiffBump (0 : E)} {N : ℕ} {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)]
    [Fact (1 ≤ q₂)] {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂} {T₁ T₂ T₃ : 𝓢'(E, F)}
    (h₁ : HasSum (fun j ↦ ((dyadicLowPass hψ (j - N) u • dyadicBlock hψ j v :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) T₁)
    (h₂ : HasSum (fun j ↦ ((dyadicBlock hψ j u • dyadicLowPass hψ (j - N) v :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) T₂)
    (h₃ : Tendsto (fun M ↦ ((∑ j ∈ Finset.range M, (dyadicBlock hψ j u •
        ∑ k ∈ (Finset.range M).filter (fun k ↦ k ≤ j + N ∧ j ≤ k + N), dyadicBlock hψ k v :
          Lp F r (volume : Measure E)) : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 T₃)) :
    Tendsto (fun M ↦ ((dyadicLowPass hψ M u • dyadicLowPass hψ M v :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) atTop (𝓝 (T₁ + T₂ + T₃)) := by
  refine ((h₁.tendsto_sum_nat.add h₂.tendsto_sum_nat).add h₃).congr fun M ↦ ?_
  simp_rw [← Lp.toTemperedDistributionCLM_apply]
  rw [← map_sum, ← map_sum, ← map_add, ← map_add]
  simp only [dyadicLowPass_apply, sum_range_smul_sum_range N M]

end TauCeti
