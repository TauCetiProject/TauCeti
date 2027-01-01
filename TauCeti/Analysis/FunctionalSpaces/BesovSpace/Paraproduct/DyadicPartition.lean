/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Gap
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Paraproduct.Decay
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Ball
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecificLimits.DyadicSum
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
holds for `N = 1` if `ψ` is the partition of a cutoff function equal to `1` on the unit ball and to
`0` outside the ball of radius `2` (`TauCeti.isDyadicGap_telescope`), and for every `ψ` if `N` is
large (`TauCeti.IsDyadicFamily.exists_isDyadicGap`).

* `T : L^{p₁} × B^β_{p₂,q} → B^β_{r,q}` for every `β`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_toDistr_eq`) and
  `T : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α < 0`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_and_norm_le_of_neg`);
* the same for `T_v u`, whose low-frequency factor is vector-valued
  (`TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_toDistr_eq` and
  `TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_and_norm_le_of_neg`);
* `R : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α + β > 0`, which holds more generally for
  every smooth dyadic family `ψ` (`TauCeti.IsDyadicFamily`)
  (`TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le`).

For every dyadic family, `TauCeti.BesovSpace.dyadicLowPass_smul_dyadicLowPass` splits the product
`S_M u · S_{M+N} v` of two cut-offs into partial sums of the two paraproducts and of the resonant
part, and `TauCeti.BesovSpace.two_rpow_mul_norm_dyadicBlock_smul_sum_le` bounds a weighted term of
the resonant part by the weighted blocks of its factors.

The Besov spaces are those built from a bump function `φ`, which is unrelated to `ψ`. The
paraproduct estimates follow from the off-diagonal decay of the blocks of `S_{j-N} u · ψⱼ(D) v` with
respect to `φ`, and the resonant estimate from the reconstruction of a series with spectra in dyadic
balls. The cut-offs `S_{j-N} u` are compared with cut-offs `S_{j+L} u` of `φ`, at slightly higher
frequency.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Theorems 2.82 and 2.85.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ : ℕ → E → ℝ} {N : ℕ}

namespace TauCeti.BesovSpace

section Helpers

/-- A series of `Lʳ` functions `gⱼ` with `‖Δₖ gⱼ‖ ≤ C 2^{-M |k - j|} cⱼ`, where `M = ⌊|s|⌋ + 1`,
converges in `B^s_{r,q}` as soon as `2^{js} cⱼ` is dominated by a sequence in `ℓ^q`. -/
private theorem exists_hasSum_of_norm_littlewoodPaleyBlock_le {φ : ContDiffBump (0 : E)}
    {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {C : ℝ} (hC : 0 ≤ C) (s : ℝ)
    (g : ℕ → Lp F r (volume : Measure E)) {c : ℕ → ℝ}
    (hg : ∀ j k : ℕ, ∃ x : Lp F r (volume : Measure E),
      littlewoodPaleyBlock F φ k (g j : 𝓢'(E, F)) = x ∧
        ‖x‖ ≤ C * 2 ^ (-((⌊|s|⌋₊ + 1 : ℕ) * |(k : ℝ) - j|)) * c j)
    (w : lp (fun _ : ℕ ↦ ℝ) q) (hw : ∀ j : ℕ, 2 ^ (s * j) * c j ≤ w j) :
    ∃ y : BesovSpace F φ s r q, HasSum (fun j ↦ (g j : 𝓢'(E, F))) y.toDistr ∧
      ‖y‖ ≤ C * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - (⌊|s|⌋₊ + 1 : ℕ))) ^ d.natAbs) * ‖w‖ := by
  refine exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le
    (by exact_mod_cast Nat.lt_floor_add_one |s|) hC _ w fun k j ↦ ?_
  obtain ⟨x, hx, hxn⟩ := hg j k
  refine ⟨x, hx, (mul_le_mul_of_nonneg_left hxn (by positivity)).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw j) (by positivity)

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
    exists_hasSum_of_norm_littlewoodPaleyBlock_le hC s _ (fun j ↦ hdecay _ _ _ j
      (hL u (j - N) j (Nat.sub_le j N)) (isVanishingOn_fourier_dyadicBlock _ v j)) w hw⟩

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
    exists_hasSum_of_norm_littlewoodPaleyBlock_le hC s _ (fun j ↦ hdecay _ _ _ j
      (hL v (j - N) j (Nat.sub_le j N)) (isVanishingOn_fourier_dyadicBlock _ u j)) w hw⟩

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

/-- The spectrum of the `j`-th term `ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` of the resonant part lies
in a ball of radius `O(2^j)`. -/
private theorem exists_isVanishingOn_fourier_dyadicBlock_smul_sum (hψ : IsDyadicFamily ψ) (N : ℕ) :
    ∃ b : ℝ, ∀ {φ : ContDiffBump (0 : E)} {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
      [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] {α β : ℝ}
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) (j : ℕ),
      IsVanishingOn (𝓕 ((dyadicBlock hψ j u • ∑ k ∈ Finset.Icc (j - N) (j + N),
        dyadicBlock hψ k v : Lp F r (volume : Measure E)) : 𝓢'(E, F)) : 𝓢'(E, F))
        (closedBall 0 (2 ^ j * b))ᶜ := by
  obtain ⟨b', _, hts⟩ := hψ.exists_nonneg_and_tsupport_subset_closedBall
  refine ⟨(1 + 2 ^ N) * b', fun {φ p₁ p₂ r q₁ q₂} _ _ _ _ _ _ {α β} u v j ↦ ?_⟩
  have hu : IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (closedBall 0 (2 ^ j * b'))ᶜ :=
    (isVanishingOn_fourier_dyadicBlock _ u j).mono (Set.compl_subset_compl.2 (hts j j le_rfl))
  have hv : IsVanishingOn (𝓕 ((∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v :
      Lp F p₂ (volume : Measure E)) : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ (j + N) * b'))ᶜ := by
    simp only [Lp.toTemperedDistribution_sum, coe_dyadicBlock]
    exact isVanishingOn_fourier_sum_fourierMultiplierCLM_of_support_subset
      (fun k hk ↦ (subset_tsupport _).trans (hts k _ (Finset.mem_Icc.1 hk).2)) _
  have h := Lp.isVanishingOn_fourier_smul_closedBall (r := r) (by positivity) (by positivity) hu hv
  rwa [zero_add, pow_add, show (2 : ℝ) ^ j * b' + 2 ^ j * 2 ^ N * b' =
    2 ^ j * ((1 + 2 ^ N) * b') by ring] at h

end Helpers

/-- **The weighted bound on a term of the resonant part.** For a window `t ⊆ [j - N, j + N]`,
moving the dyadic weight `2^{βj}` of `ψⱼ(D) u · ∑_{k ∈ t} ψₖ(D) v` onto the indices `k` costs at
most `2^{|β| (N + 1)}`. -/
theorem two_rpow_mul_norm_dyadicBlock_smul_sum_le {φ : ContDiffBump (0 : E)} {α β : ℝ}
    {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [p₁.HolderTriple p₂ r] (hψ : IsDyadicFamily ψ) (N j : ℕ) {t : Finset ℕ}
    (ht : t ⊆ Finset.Icc (j - N) (j + N)) (u : BesovSpace ℂ φ α p₁ q₁)
    (v : BesovSpace F φ β p₂ q₂) :
    2 ^ ((α + β) * j) *
        ‖(dyadicBlock hψ j u • ∑ k ∈ t, dyadicBlock hψ k v : Lp F r (volume : Measure E))‖ ≤
      2 ^ (|β| * (N + 1 : ℕ)) * ‖weightedDyadicBlocks hψ u j‖ *
        ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), ‖weightedDyadicBlocks hψ v k‖ := by
  have hnorm : ‖(dyadicBlock hψ j u • ∑ k ∈ t, dyadicBlock hψ k v :
      Lp F r (volume : Measure E))‖ ≤
      ‖dyadicBlock hψ j u‖ * ∑ k ∈ Finset.Icc (j - N) (j + N), ‖dyadicBlock hψ k v‖ :=
    (Lp.norm_smul_le _ _).trans <| mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ norm_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans <|
    (two_rpow_mul_mul_sum_Icc_le α β N j (x := fun i ↦ ‖dyadicBlock hψ i u‖) (norm_nonneg _)
      fun _ _ ↦ norm_nonneg _).trans_eq ?_
  simp only [norm_weightedDyadicBlocks_apply]
  ring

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

/-- **The resonant estimate, for an arbitrary dyadic family** (Bahouri–Chemin–Danchin,
Theorem 2.85). Let `ψ` be a smooth dyadic family, such as a dyadic partition, let `N` be a natural
number and `0 < α + β`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ`, `α` and `β`, such that,
for `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the resonant
part
`R(u, v) = ∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` converges in the tempered distributions to an
element of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_dyadicBlock_smul_sum_dyadicBlock_and_norm_le (hψ : IsDyadicFamily ψ)
    (N : ℕ) (φ : ContDiffBump (0 : E)) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨b, hspec⟩ := exists_isVanishingOn_fourier_dyadicBlock_smul_sum (F := F) hψ N
  obtain ⟨C, hC, hball⟩ := exists_hasSum_toDistr_and_norm_le_of_ball (F := F) φ hαβ b
  obtain ⟨K₁, hK₁, hKu⟩ := exists_norm_weightedDyadicBlocks_le (F := ℂ) hψ φ α
  obtain ⟨K₂, hK₂, hKv⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ φ β
  set D : ℝ := 2 ^ (|β| * (N + 1 : ℕ))
  have hD : 0 ≤ D := by positivity
  refine ⟨C * D * (2 * (N + 1 : ℕ)) * (K₁ * K₂), by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  set a := lp.toNorm (weightedDyadicBlocks hψ u)
  set c₀ := lp.toNorm (weightedDyadicBlocks hψ v)
  obtain ⟨c, hc, hcn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le c₀ (N + 1)
  obtain ⟨w, hw, hwn⟩ := hball _ (D • lp.mulL ℝ ℝ q a c) (hspec u v) fun j ↦ by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, hc, a, c₀,
      lp.coe_toNorm, D, mul_assoc] using
      two_rpow_mul_norm_dyadicBlock_smul_sum_le (r := r) hψ N j Finset.Subset.rfl u v
  refine ⟨w, hw, hwn.trans ?_⟩
  calc C * ‖D • lp.mulL ℝ ℝ q a c‖ = C * (D * ‖lp.mulL ℝ ℝ q a c‖) := by
        rw [norm_smul, Real.norm_of_nonneg hD]
    _ ≤ C * (D * (K₁ * ‖u‖ * (2 * (N + 1 : ℕ) * (K₂ * ‖v‖)))) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a c).trans ?_
        gcongr
        · exact lp.norm_toNorm.trans_le (hKu u)
        · exact hcn.trans (by gcongr; exact lp.norm_toNorm.trans_le (hKv v))
    _ = C * D * (2 * (N + 1 : ℕ)) * (K₁ * K₂) * ‖u‖ * ‖v‖ := by ring

end TauCeti.BesovSpace
