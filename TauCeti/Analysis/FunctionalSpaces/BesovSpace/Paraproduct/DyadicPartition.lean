/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Gap
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicBlock
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Paraproduct.Decay
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Resonant
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.MeasureTheory.Function.Holder

/-!
# Paraproduct and resonant estimates for an arbitrary dyadic partition

Let `ψ` be a smooth dyadic partition (`TauCeti.IsDyadicPartition`), such as the partition of an
arbitrary smooth cutoff function, and write `S_m = ∑_{k < m} ψₖ(D)`. For a natural number `N`, the
**paraproducts** and the **resonant part** of `u` and `v` with gap `N` are the series

`T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v`, `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v` and
`R(u, v) = ∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v`.

We prove the estimates of Bahouri–Chemin–Danchin, Theorems 2.82 and 2.85, on Besov spaces, for
`1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`, with constants independent of the integrability
exponents. For the paraproducts, `ψ` is assumed to have dyadic gap `N` (`TauCeti.IsDyadicGap`). This
holds if `ψ` is the partition of a cutoff function equal to `1` on the ball of radius `ρ` and to `0`
outside the ball of radius `R`, with `R ≤ 2^N ρ` (`TauCeti.IsDyadicTelescope.isDyadicGap`). The
customary choice `ρ = 1`, `R = 2`, `N = 1` is allowed. In this case the spectra of `S_{j-1} u` and
`ψⱼ(D) v` touch, and the terms of `T_u v` are not localized in annuli. Every `ψ` has gap `N` if `N`
is large (`TauCeti.IsDyadicFamily.exists_isDyadicGap`).

* `T : L^{p₁} × B^β_{p₂,q} → B^β_{r,q}` for every `β`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_toDistr_eq`) and
  `T : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α < 0`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg`);
* the same for `T_v u`, whose low-frequency factor is vector-valued
  (`TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_toDistr_eq` and
  `TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_neg`);
* `R : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α + β > 0`, which holds more generally for
  every smooth dyadic family `ψ` (`TauCeti.IsDyadicFamily`)
  (`TauCeti.IsDyadicFamily.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le`).

For every dyadic family, `TauCeti.BesovSpace.dyadicLowPass_smul_dyadicLowPass` splits the product
`S_M u · S_{M+N} v` of two cut-offs into partial sums of the two paraproducts and of the resonant
part, and `TauCeti.BesovSpace.tendsto_dyadicLowPass_smul_dyadicLowPass_of_hasSum` is Bony's
decomposition as the limit of the products `S_M u · S_M v`.

The Besov spaces are those built from a bump function `φ`, which is unrelated to `ψ`. For the
Littlewood–Paley partition of `φ` itself, the series are the continuous bilinear maps
`TauCeti.BesovSpace.paraproductLpCLM`, `TauCeti.BesovSpace.paraproductNegCLM` and
`TauCeti.BesovSpace.resonantCLM`. The paraproduct estimates follow from the off-diagonal decay of
the blocks of `S_{j-N} u · ψⱼ(D) v` with respect to `φ`, and the resonant estimate from the one for
sequences with spectra in dyadic balls
(`TauCeti.BesovSpace.exists_hasSum_smul_sum_Icc_and_norm_le`). The cut-offs `S_{j-N} u` are compared
with cut-offs `S_{j+L} u` of `φ`, at slightly higher frequency.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Theorems 2.82 and 2.85.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
open TauCeti.BesovSpace
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ : ℕ → E → ℝ} {N : ℕ}

namespace TauCeti

/-! ### The paraproducts -/

namespace BesovSpace

section Helpers

/-- The paraproduct series `∑ⱼ S_{j-N} u · ψⱼ(D) v` converges in `B^s_{r,q}` as soon as
`2^{js} ‖S_{j+L} u‖ ‖ψⱼ(D) v‖`, with the cut-offs of the bump function `φ`, is dominated by a
sequence in `ℓ^q`. -/
private theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
      [Fact (1 ≤ r)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r]
      {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
      (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, 2 ^ (s * j) *
        (‖u.lowPass (j + L)‖ * ‖dyadicBlock hψ.toIsDyadicFamily j v‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    hψ.exists_littlewoodPaleyBlock_lowPass_smul_eq_and_norm_le (F := F) hN φ (⌊|s|⌋₊ + 1)
  obtain ⟨L, hL⟩ := exists_coe_dyadicLowPass_eq_sum (F := ℂ) hψ.toIsDyadicFamily φ
  exact ⟨L, _, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), fun u v w hw ↦
    exists_hasSum_toDistr_and_norm_le_of_norm_littlewoodPaleyBlock_le_mul hC s _
      (fun k j ↦ hdecay _ _ _ j (hL u (j - N) j (Nat.sub_le j N))
        (isVanishingOn_fourier_dyadicBlock _ v j) k) w hw⟩

/-- The paraproduct series `∑ⱼ ψⱼ(D) u · S_{j-N} v` converges in `B^s_{r,q}` as soon as
`2^{js} ‖ψⱼ(D) u‖ ‖S_{j+L} v‖`, with the cut-offs of the bump function `φ`, is dominated by a
sequence in `ℓ^q`. -/
private theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ (L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
      [Fact (1 ≤ r)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r]
      {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂)
      (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, 2 ^ (s * j) *
        (‖dyadicBlock hψ.toIsDyadicFamily j u‖ * ‖v.lowPass (j + L)‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    hψ.exists_littlewoodPaleyBlock_smul_lowPass_eq_and_norm_le (F := F) hN φ (⌊|s|⌋₊ + 1)
  obtain ⟨L, hL⟩ := exists_coe_dyadicLowPass_eq_sum (F := F) hψ.toIsDyadicFamily φ
  exact ⟨L, _, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), fun u v w hw ↦
    exists_hasSum_toDistr_and_norm_le_of_norm_littlewoodPaleyBlock_le_mul hC s _
      (fun k j ↦ hdecay _ _ _ j (hL v (j - N) j (Nat.sub_le j N))
        (isVanishingOn_fourier_dyadicBlock _ u j) k) w hw⟩

/-- If `f ∈ L^{p₁}` represents `u`, the sequence `2^{sj} ‖S_{j+L} u‖ ‖ψⱼ(D) v‖`, with the cut-offs
of the bump function `φ`, is dominated by an `ℓ^q` sequence of norm `O(‖f‖ ‖v‖)`, for
`v ∈ B^s_{p₂,q}`. -/
private theorem exists_lp_lowPass_mul_dyadicBlock_le_of_toDistr_eq {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E))
    (s : ℝ) (L : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {p₁ p₂ q q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)]
      [Fact (1 ≤ q₁)] {t : ℝ} (u : BesovSpace G φ t p₁ q₁) {f : Lp G p₁ (volume : Measure E)},
      u.toDistr = f → ∀ v : BesovSpace H φ s p₂ q, ∃ w : lp (fun _ : ℕ ↦ ℝ) q,
        (∀ j : ℕ, 2 ^ (s * j) * (‖u.lowPass (j + L)‖ * ‖dyadicBlock hψ j v‖) ≤ w j) ∧
          ‖w‖ ≤ A * ‖f‖ * ‖v‖ := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_weightedDyadicBlocks_le (F := H) hψ φ s
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨A * K, by positivity, fun {p₁ p₂ q q₁} _ _ _ _ {t} u f hf v ↦
    ⟨(A * ‖f‖) • lp.toNorm (weightedDyadicBlocks hψ v), fun j ↦ ?_, ?_⟩⟩
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
      norm_weightedDyadicBlocks_apply, mul_left_comm]
    gcongr
    exact norm_lowPass_le_of_toDistr_eq u hf _
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_toNorm]
    calc A * ‖f‖ * ‖weightedDyadicBlocks hψ v‖ ≤ A * ‖f‖ * (K * ‖v‖) := by gcongr; exact hKv v
      _ = A * K * ‖f‖ * ‖v‖ := by ring

/-- For `α < 0`, the sequence `2^{(α+β)j} ‖S_{j+L} u‖ ‖ψⱼ(D) v‖`, with the cut-offs of the bump
function `φ`, is dominated by an `ℓ^q` sequence of norm `O(‖u‖ ‖v‖)`, for `1/q = 1/q₁ + 1/q₂`. -/
private theorem exists_lp_lowPass_mul_dyadicBlock_le {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) {α : ℝ} (hα : α < 0) (β : ℝ) (L : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {p₁ p₂ q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)]
      [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q] (u : BesovSpace G φ α p₁ q₁)
      (v : BesovSpace H φ β p₂ q₂), ∃ w : lp (fun _ : ℕ ↦ ℝ) q,
        (∀ j : ℕ, 2 ^ ((α + β) * j) * (‖u.lowPass (j + L)‖ * ‖dyadicBlock hψ j v‖) ≤ w j) ∧
          ‖w‖ ≤ A * ‖u‖ * ‖v‖ := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_weightedDyadicBlocks_le (F := H) hψ φ β
  obtain ⟨A, hA, hAu⟩ := exists_lp_lowPass_add_le_of_neg (E := E) (F := G) hα L
  refine ⟨A * K, by positivity, fun {p₁ p₂ q₁ q₂ q} _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAu u
  refine ⟨lp.mulL ℝ ℝ q a (lp.toNorm (weightedDyadicBlocks hψ v)), fun j ↦ ?_, ?_⟩
  · rw [lp.mulL_apply_apply, lp.coe_toNorm, norm_weightedDyadicBlocks_apply, add_mul,
      Real.rpow_add two_pos, mul_mul_mul_comm]
    gcongr
    exact ha j
  · calc ‖lp.mulL ℝ ℝ q a (lp.toNorm (weightedDyadicBlocks hψ v))‖
        ≤ A * ‖u‖ * (K * ‖v‖) := by
          refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a _).trans ?_
          rw [lp.norm_toNorm]
          gcongr
          exact hKv v
      _ = A * K * ‖u‖ * ‖v‖ := by ring

end Helpers

/-- **The paraproduct estimate for a bounded low-frequency factor, for an arbitrary dyadic
partition** (Bahouri–Chemin–Danchin, Theorem 2.82). Let the smooth dyadic partition `ψ` have dyadic
gap `N`, and let `β ∈ ℝ`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ` and `β`, with the
following property for all `1 ≤ p₁, p₂, r, q ≤ ∞` with `1/r = 1/p₁ + 1/p₂`. If the tempered
distribution of `u` is an `L^{p₁}` function `f` and `v ∈ B^β_{p₂,q}`, then the paraproduct
`T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v`, with `S_m = ∑_{k < m} ψₖ(D)`, converges in the tempered
distributions to an element of `B^β_{r,q}` of norm at most `C ‖f‖_{p₁} ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_toDistr_eq
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [Fact (1 ≤ q₁)] [p₁.HolderTriple p₂ r] {α : ℝ} (u : BesovSpace ℂ φ α p₁ q₁)
      {f : Lp ℂ p₁ (volume : Measure E)}, u.toDistr = f → ∀ v : BesovSpace F φ β p₂ q,
      ∃ w : BesovSpace F φ β r q,
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ :=
    exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le (F := F) hψ hN φ β
  obtain ⟨A, hA, hAw⟩ := exists_lp_lowPass_mul_dyadicBlock_le_of_toDistr_eq (G := ℂ) (H := F)
    hψ.toIsDyadicFamily φ β L
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q q₁} _ _ _ _ _ _ {α} u f hf v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAw u hf v
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v a ha
  exact ⟨w, hw, (hwn.trans (mul_le_mul_of_nonneg_left han hC)).trans_eq (by ring)⟩

/-- **The paraproduct estimate for a bounded low-frequency factor, for an arbitrary dyadic
partition**, for the paraproduct `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v` whose low-frequency factor is
vector-valued (Bahouri–Chemin–Danchin, Theorem 2.82). If `u ∈ B^α_{p₁,q}` and the tempered
distribution of `v` is an `L^{p₂}` function `g`, then `T_v u` converges in the tempered
distributions to an element of `B^α_{r,q}` of norm at most `C ‖u‖ ‖g‖_{p₂}`, for
`1/r = 1/p₁ + 1/p₂`, with `C` depending only on `ψ`, `N`, `φ` and `α`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_toDistr_eq
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (u : BesovSpace ℂ φ α p₁ q) {β : ℝ}
      (v : BesovSpace F φ β p₂ q₂) {g : Lp F p₂ (volume : Measure E)}, v.toDistr = g →
      ∃ w : BesovSpace F φ α r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨L, C, hC, hCw⟩ :=
    exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le (F := F) hψ hN φ α
  obtain ⟨A, hA, hAw⟩ := exists_lp_lowPass_mul_dyadicBlock_le_of_toDistr_eq (G := F) (H := ℂ)
    hψ.toIsDyadicFamily φ α L
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q q₂} _ _ _ _ _ _ u {β} v g hg ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAw v hg u
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v a fun j ↦ by
    rw [mul_comm ‖dyadicBlock hψ.toIsDyadicFamily j u‖]
    exact ha j
  exact ⟨w, hw, (hwn.trans (mul_le_mul_of_nonneg_left han hC)).trans_eq (by ring)⟩

/-- **The paraproduct estimate at negative regularity, for an arbitrary dyadic partition**
(Bahouri–Chemin–Danchin, Theorem 2.82). Let the smooth dyadic partition `ψ` have dyadic gap `N`, and
let `α < 0` and `β ∈ ℝ`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ`, `α` and `β`, such that,
for `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the
paraproduct `T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v` converges in the tempered distributions to an element
of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) {α : ℝ}
    (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ :=
    exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le (F := F) hψ hN φ (α + β)
  obtain ⟨A, hA, hAw⟩ :=
    exists_lp_lowPass_mul_dyadicBlock_le (G := ℂ) (H := F) hψ.toIsDyadicFamily φ hα β L
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAw (q := q) u v
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v a ha
  exact ⟨w, hw, (hwn.trans (mul_le_mul_of_nonneg_left han hC)).trans_eq (by ring)⟩

/-- **The paraproduct estimate at negative regularity, for an arbitrary dyadic partition**, for the
paraproduct `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v` whose low-frequency factor is vector-valued
(Bahouri–Chemin–Danchin, Theorem 2.82). For `β < 0`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, it
converges in the tempered distributions to an element of `B^{α+β}_{r,q}` of norm at most
`C ‖u‖ ‖v‖`, for `1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`, with `C` depending only on `ψ`, `N`,
`φ`, `α` and `β`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_neg
    (hψ : IsDyadicPartition ψ) (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (α : ℝ) {β : ℝ}
    (hβ : β < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ :=
    exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le (F := F) hψ hN φ (α + β)
  obtain ⟨A, hA, hAw⟩ :=
    exists_lp_lowPass_mul_dyadicBlock_le (G := F) (H := ℂ) hψ.toIsDyadicFamily φ hβ α L
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  have : q₂.HolderTriple q₁ q := .symm
  obtain ⟨a, ha, han⟩ := hAw (q := q) v u
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v a fun j ↦ by
    rw [add_comm α β, mul_comm ‖dyadicBlock hψ.toIsDyadicFamily j u‖]
    exact ha j
  exact ⟨w, hw, (hwn.trans (mul_le_mul_of_nonneg_left han hC)).trans_eq (by ring)⟩

end BesovSpace

/-! ### The resonant term -/

/-- **The resonant estimate for an arbitrary smooth dyadic family** (Bahouri–Chemin–Danchin,
Theorem 2.85). Let `ψ` be a smooth dyadic family, `N` a gap and `0 < α + β`. There is `C ≥ 0`,
depending only on `ψ`, `φ`, `N`, `α` and `β`, with the following property for all exponents with
`1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`. For `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the
series `R(u, v) = ∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` converges in the tempered distributions to
an element of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem IsDyadicFamily.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le
    (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) (N : ℕ) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨b, hb, hts⟩ := hψ.exists_nonneg_and_tsupport_subset_closedBall
  have hball (j : ℕ) : (closedBall (0 : E) (2 ^ j * b))ᶜ ⊆ (tsupport (ψ j))ᶜ :=
    Set.compl_subset_compl.2 (hts j j le_rfl)
  obtain ⟨C₀, hC₀, h₀⟩ := exists_hasSum_smul_sum_Icc_and_norm_le (F := F) φ N hαβ hb
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_weightedDyadicBlocks_le (F := ℂ) hψ φ α
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ φ β
  refine ⟨C₀ * C₁ * C₂, by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨y, hy, hyn⟩ := h₀ (r := r) (q := q) (dyadicBlock hψ · u)
    (dyadicBlock hψ · v)
    (lp.toNorm (weightedDyadicBlocks hψ u))
    (lp.toNorm (weightedDyadicBlocks hψ v))
    (fun j ↦ (isVanishingOn_fourier_dyadicBlock _ u j).mono (hball j))
    (fun j ↦ (isVanishingOn_fourier_dyadicBlock _ v j).mono (hball j))
    (fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply])
    (fun j ↦ by rw [lp.coe_toNorm, norm_weightedDyadicBlocks_apply])
  refine ⟨y, hy, hyn.trans ?_⟩
  rw [lp.norm_toNorm, lp.norm_toNorm]
  calc C₀ * ‖weightedDyadicBlocks hψ u‖ *
        ‖weightedDyadicBlocks hψ v‖
      ≤ C₀ * (C₁ * ‖u‖) * (C₂ * ‖v‖) := by gcongr; exacts [h₁ u, h₂ v]
    _ = C₀ * C₁ * C₂ * ‖u‖ * ‖v‖ := by ring

/-! ### The decomposition -/

namespace BesovSpace

/-- **Bony's decomposition of a product of cut-offs, for an arbitrary dyadic family.** The product
`S_M u · S_{M+N} v = ∑_{j < M, k < M + N} ψⱼ(D) u · ψₖ(D) v` is the sum of the parts with
`j + N < k`, with `k + N < j` and with `|j - k| ≤ N`, which are partial sums of the paraproducts and
of the resonant part. -/
theorem dyadicLowPass_smul_dyadicLowPass {φ : ContDiffBump (0 : E)} {α β : ℝ}
    {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [p₁.HolderTriple p₂ r] (hψ : IsDyadicFamily ψ) (N M : ℕ) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) :
    (dyadicLowPass hψ M u • dyadicLowPass hψ (M + N) v : Lp F r (volume : Measure E)) =
      ∑ k ∈ Finset.range (M + N), dyadicLowPass hψ (k - N) u • dyadicBlock hψ k v +
        ∑ j ∈ Finset.range M, dyadicBlock hψ j u • dyadicLowPass hψ (j - N) v +
        ∑ j ∈ Finset.range M, dyadicBlock hψ j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v := by
  simp only [dyadicLowPass_apply, Lp.sum_smul, Lp.smul_sum]
  refine Finset.sum_comm.trans ((Finset.sum_range_sum_range_split_gap N (m := M) (n := M + N)
    (by omega) (by omega) fun j k ↦ dyadicBlock hψ j u • dyadicBlock hψ k v).trans ?_)
  -- For `j < M`, the band `|j - k| ≤ N` lies in the rectangle.
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  omega

/-- **Bony's decomposition for an arbitrary smooth dyadic family.** Let `N` be a gap. If the
paraproducts `∑ⱼ S_{j-N} u · ψⱼ(D) v` and `∑ⱼ ψⱼ(D) u · S_{j-N} v` have sums `T₁` and `T₂` in the
tempered distributions, and the truncated resonant sums
`∑_{j < M} ψⱼ(D) u · ∑_{k < M, |k - j| ≤ N} ψₖ(D) v` converge to `T₃`, then the products
`S_M u · S_M v` of the low-frequency cut-offs converge to `T₁ + T₂ + T₃`. If `0 < α + β` and the
resonant series `∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` has a sum, the truncated resonant sums
converge to it, by `TauCeti.BesovSpace.tendsto_sum_smul_sum_of_hasSum` and
`TauCeti.BesovSpace.rpow_mul_norm_dyadicBlock_le`. -/
theorem tendsto_dyadicLowPass_smul_dyadicLowPass_of_hasSum (hψ : IsDyadicFamily ψ)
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
  simp only [dyadicLowPass_apply] at h₁ h₂ ⊢
  exact tendsto_sum_range_smul_sum_range_of_hasSum h₁ h₂ h₃

end BesovSpace

end TauCeti
