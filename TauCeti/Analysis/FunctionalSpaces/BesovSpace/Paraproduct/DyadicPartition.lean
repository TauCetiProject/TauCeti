/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Gap
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Ball
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Decay
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecificLimits.DyadicSum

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
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_toDistr_eq`) and
  `T : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α < 0`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_neg`);
* the same for `T_v u`, whose low-frequency factor is vector-valued
  (`TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_toDistr_eq` and
  `TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_neg`);
* `R : B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α+β}_{r,q}` for `α + β > 0`
  (`TauCeti.BesovSpace.exists_hasSum_dyadicBlock_smul_sum_dyadicBlock`).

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

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the
low-frequency cut-offs are `TauCeti.BesovSpace.lowPass`. -/
@[simp]
theorem dyadicLowPass_inhomogeneousLittlewoodPaley {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily m u =
      u.lowPass m := by
  simp [dyadicLowPass_apply, lowPass_eq_sum]

section Helpers

/-- The Fourier transform of `ψⱼ(D) u` vanishes outside the closed support of `ψⱼ`. -/
private theorem isVanishingOn_fourier_dyadicBlock (hψ : IsDyadicFamily ψ)
    {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) (j : ℕ) :
    IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, F)) : 𝓢'(E, F)) (tsupport (ψ j))ᶜ := by
  rw [coe_dyadicBlock]
  exact isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ by
    rw [image_eq_zero_of_notMem_tsupport hξ, Complex.ofReal_zero]) _

/-- The cut-offs `∑_{i < m} ψᵢ(D) u`, `m ≤ j`, only depend on the cut-off `S_{j+L} u` of the bump
function `φ`. -/
private theorem exists_coe_dyadicLowPass_eq_sum (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q)
      (m j : ℕ), m ≤ j → (dyadicLowPass hψ m u : 𝓢'(E, F)) = ∑ i ∈ Finset.range m,
        fourierMultiplierCLM F (fun ξ ↦ (ψ i ξ : ℂ)) (u.lowPass (j + L) : 𝓢'(E, F)) := by
  obtain ⟨L, hL⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ
  refine ⟨L, fun u m j hmj ↦ ?_⟩
  rw [coe_dyadicLowPass, coe_lowPass, littlewoodPaleyLowPass_apply]
  simp only [littlewoodPaleyBlock_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ((hL i _ ?_ u.toDistr).1).symm
  rw [Finset.mem_range] at hi
  omega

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
private theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (s : ℝ) :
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
private theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (s : ℝ) :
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

/-- For `s < 0`, the sequence `2^{js} ‖S_{j+L} u‖_p` is dominated by an `ℓ^q` sequence of norm
`O(‖u‖)`. -/
private theorem exists_lp_lowPass_add_le_of_neg {s : ℝ} (hs : s < 0) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ : ContDiffBump (0 : E)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace F φ s p q), ∃ a : lp (fun _ : ℕ ↦ ℝ) q,
        (∀ j : ℕ, 2 ^ (s * j) * ‖u.lowPass (j + L)‖ ≤ a j) ∧ ‖a‖ ≤ C * ‖u‖ := by
  have hden : 0 ≤ ((2 : ℝ) ^ (-s) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hs)).le)
  refine ⟨2 ^ (-s * L) * (2 * (L + 1 : ℕ) * (2 ^ (-s) - 1)⁻¹), by positivity,
    fun {φ p q} _ _ u ↦ ?_⟩
  obtain ⟨a₀, ha₀, han⟩ := exists_lp_lowPass_sub_le_of_neg hs 0 u
  simp only [Nat.sub_zero] at ha₀
  obtain ⟨a, ha, han'⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le a₀ (L + 1)
  refine ⟨(2 : ℝ) ^ (-s * L) • a, fun j ↦ ?_, ?_⟩
  · have h0 (i : ℕ) : 0 ≤ a₀ i := (by positivity : (0 : ℝ) ≤ _).trans (ha₀ i)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ha]
    calc 2 ^ (s * j) * ‖u.lowPass (j + L)‖
        = 2 ^ (-s * L) * (2 ^ (s * (j + L : ℕ)) * ‖u.lowPass (j + L)‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]
          push_cast
          ring_nf
      _ ≤ 2 ^ (-s * L) * ∑ i ∈ Finset.Ico (j - (L + 1)) (j + (L + 1)), a₀ i := by
          gcongr
          exact (ha₀ _).trans (Finset.single_le_sum (fun i _ ↦ h0 i)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    gcongr
    refine han'.trans ?_
    rw [mul_assoc (2 * ((L + 1 : ℕ) : ℝ))]
    gcongr

/-- The spectrum of the `j`-th term `ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` of the resonant part lies
in a ball of radius `O(2^j)`. -/
private theorem exists_isVanishingOn_fourier_dyadicBlock_smul_sum (hψ : IsDyadicFamily ψ) (N : ℕ) :
    ∃ b : ℝ, ∀ {φ : ContDiffBump (0 : E)} {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
      [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] {α β : ℝ}
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) (j : ℕ),
      IsVanishingOn (𝓕 ((dyadicBlock hψ j u • ∑ k ∈ Finset.Icc (j - N) (j + N),
        dyadicBlock hψ k v : Lp F r (volume : Measure E)) : 𝓢'(E, F)) : 𝓢'(E, F))
        (closedBall 0 (2 ^ j * b))ᶜ := by
  obtain ⟨_, b, _, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  set b' := max b 0
  refine ⟨(1 + 2 ^ N) * b', fun {φ p₁ p₂ r q₁ q₂} _ _ _ _ _ _ {α β} u v j ↦ ?_⟩
  have hsupp (i n : ℕ) (hin : i ≤ n) (ξ : E) (hξ : ψ i ξ ≠ 0) :
      ξ ∈ closedBall (0 : E) (2 ^ n * b') := mem_closedBall_zero_iff.2 <|
    calc ‖ξ‖ ≤ 2 ^ i * b' := (hab i ξ hξ).1.trans (by gcongr; exact le_max_left _ _)
      _ ≤ 2 ^ n * b' := by gcongr; exact one_le_two
  have hu : IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (closedBall 0 (2 ^ j * b'))ᶜ :=
    (isVanishingOn_fourier_dyadicBlock _ u j).mono <| Set.compl_subset_compl.2 <|
      closure_minimal (fun ξ hξ ↦ hsupp j j le_rfl ξ hξ) isClosed_closedBall
  have hv : IsVanishingOn (𝓕 ((∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ k v :
      Lp F p₂ (volume : Measure E)) : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ (j + N) * b'))ᶜ := by
    simp only [Lp.toTemperedDistribution_sum, coe_dyadicBlock]
    refine hψ.isVanishingOn_fourier_sum_fourierMultiplierCLM (fun k hk ξ hξ ↦ ?_) _
    by_contra h0
    exact hξ (hsupp k _ (Finset.mem_Icc.1 hk).2 ξ h0)
  have h := Lp.isVanishingOn_fourier_smul_closedBall (r := r) (by positivity) (by positivity) hu hv
  rwa [zero_add, pow_add, show (2 : ℝ) ^ j * b' + 2 ^ j * 2 ^ N * b' =
    2 ^ j * ((1 + 2 ^ N) * b') by ring] at h

end Helpers

/-- **The paraproduct estimate for a bounded low-frequency factor, for an arbitrary dyadic
partition** (Bahouri–Chemin–Danchin, Theorem 2.82). Let the smooth dyadic partition `ψ` have dyadic
gap `N`, and let `β ∈ ℝ`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ` and `β`, with the
following property for all `1 ≤ p₁, p₂, r, q ≤ ∞` with `1/r = 1/p₁ + 1/p₂`. If the tempered
distribution of `u` is an `L^{p₁}` function `f` and `v ∈ B^β_{p₂,q}`, then the paraproduct
`T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v`, with `S_m = ∑_{k < m} ψₖ(D)`, converges in the tempered
distributions to an element of `B^β_{r,q}` of norm at most `C ‖f‖_{p₁} ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_toDistr_eq (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [Fact (1 ≤ q₁)] [p₁.HolderTriple p₂ r] {α : ℝ} (u : BesovSpace ℂ φ α p₁ q₁)
      {f : Lp ℂ p₁ (volume : Measure E)}, u.toDistr = f → ∀ v : BesovSpace F φ β p₂ q,
      ∃ w : BesovSpace F φ β r q,
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ := exists_hasSum_dyadicLowPass_smul_dyadicBlock (F := F) hψ hN φ β
  obtain ⟨K, hK, hKv⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hψ φ β
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨C * (A * K), by positivity, fun {p₁ p₂ r q q₁} _ _ _ _ _ _ {α} u f hf v ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v
    ((A * ‖f‖) • lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily v)) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
        norm_weightedDyadicBlocks_apply, mul_left_comm]
      gcongr
      exact norm_lowPass_le_of_toDistr_eq u hf _
  refine ⟨w, hw, hwn.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_toNorm]
  calc C * (A * ‖f‖ * ‖weightedDyadicBlocks hψ.toIsDyadicFamily v‖)
      ≤ C * (A * ‖f‖ * (K * ‖v‖)) := by gcongr; exact (hKv v).1
    _ = C * (A * K) * ‖f‖ * ‖v‖ := by ring

/-- **The paraproduct estimate for a bounded low-frequency factor, for an arbitrary dyadic
partition**, for the paraproduct `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v` whose low-frequency factor is
vector-valued (Bahouri–Chemin–Danchin, Theorem 2.82). If `u ∈ B^α_{p₁,q}` and the tempered
distribution of `v` is an `L^{p₂}` function `g`, then `T_v u` converges in the tempered
distributions to an element of `B^α_{r,q}` of norm at most `C ‖u‖ ‖g‖_{p₂}`, for
`1/r = 1/p₁ + 1/p₂`, with `C` depending only on `ψ`, `N`, `φ` and `α`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_toDistr_eq (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (u : BesovSpace ℂ φ α p₁ q) {β : ℝ}
      (v : BesovSpace F φ β p₂ q₂) {g : Lp F p₂ (volume : Measure E)}, v.toDistr = g →
      ∃ w : BesovSpace F φ α r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨L, C, hC, hCw⟩ := exists_hasSum_dyadicBlock_smul_dyadicLowPass (F := F) hψ hN φ α
  obtain ⟨K, hK, hKu⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := ℂ) hψ φ α
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨C * (A * K), by positivity, fun {p₁ p₂ r q q₂} _ _ _ _ _ _ u {β} v g hg ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v
    ((A * ‖g‖) • lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily u)) fun j ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coe_toNorm,
        norm_weightedDyadicBlocks_apply, ← mul_assoc, mul_comm (A * ‖g‖)]
      gcongr
      exact norm_lowPass_le_of_toDistr_eq v hg _
  refine ⟨w, hw, hwn.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lp.norm_toNorm]
  calc C * (A * ‖g‖ * ‖weightedDyadicBlocks hψ.toIsDyadicFamily u‖)
      ≤ C * (A * ‖g‖ * (K * ‖u‖)) := by gcongr; exact (hKu u).1
    _ = C * (A * K) * ‖u‖ * ‖g‖ := by ring

/-- **The paraproduct estimate at negative regularity, for an arbitrary dyadic partition**
(Bahouri–Chemin–Danchin, Theorem 2.82). Let the smooth dyadic partition `ψ` have dyadic gap `N`, and
let `α < 0` and `β ∈ ℝ`. There is `C ≥ 0`, depending only on `ψ`, `N`, `φ`, `α` and `β`, such that,
for `1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the
paraproduct `T_u v = ∑ⱼ S_{j-N} u · ψⱼ(D) v` converges in the tempered distributions to an element
of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_dyadicLowPass_smul_dyadicBlock_of_neg (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) {α : ℝ} (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicLowPass hψ.toIsDyadicFamily (j - N) u •
          dyadicBlock hψ.toIsDyadicFamily j v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ := exists_hasSum_dyadicLowPass_smul_dyadicBlock (F := F) hψ hN φ (α + β)
  obtain ⟨K, hK, hKv⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hψ φ β
  obtain ⟨A, hA, hAu⟩ := exists_lp_lowPass_add_le_of_neg (E := E) (F := ℂ) hα L
  refine ⟨C * (A * K), by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAu u
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v
    (lp.mulL ℝ ℝ q a (lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily v))) fun j ↦ by
      rw [lp.mulL_apply_apply, lp.coe_toNorm, norm_weightedDyadicBlocks_apply, add_mul,
        Real.rpow_add two_pos, mul_mul_mul_comm]
      gcongr
      exact ha j
  refine ⟨w, hw, hwn.trans ?_⟩
  calc C * ‖lp.mulL ℝ ℝ q a (lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily v))‖
      ≤ C * (A * ‖u‖ * (K * ‖v‖)) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a _).trans ?_
        rw [lp.norm_toNorm]
        gcongr
        exact (hKv v).1
    _ = C * (A * K) * ‖u‖ * ‖v‖ := by ring

/-- **The paraproduct estimate at negative regularity, for an arbitrary dyadic partition**, for the
paraproduct `T_v u = ∑ⱼ ψⱼ(D) u · S_{j-N} v` whose low-frequency factor is vector-valued
(Bahouri–Chemin–Danchin, Theorem 2.82). For `β < 0`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, it
converges in the tempered distributions to an element of `B^{α+β}_{r,q}` of norm at most
`C ‖u‖ ‖v‖`, for `1/r = 1/p₁ + 1/p₂` and `1/q = 1/q₁ + 1/q₂`, with `C` depending only on `ψ`, `N`,
`φ`, `α` and `β`. -/
theorem exists_hasSum_dyadicBlock_smul_dyadicLowPass_of_neg (hψ : IsDyadicPartition ψ)
    (hN : IsDyadicGap ψ N) (φ : ContDiffBump (0 : E)) (α : ℝ) {β : ℝ} (hβ : β < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          dyadicLowPass hψ.toIsDyadicFamily (j - N) v : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
          w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨L, C, hC, hCw⟩ := exists_hasSum_dyadicBlock_smul_dyadicLowPass (F := F) hψ hN φ (α + β)
  obtain ⟨K, hK, hKu⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := ℂ) hψ φ α
  obtain ⟨A, hA, hAv⟩ := exists_lp_lowPass_add_le_of_neg (E := E) (F := F) hβ L
  refine ⟨C * (K * A), by positivity, fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨a, ha, han⟩ := hAv v
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v
    (lp.mulL ℝ ℝ q (lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily u)) a) fun j ↦ by
      rw [lp.mulL_apply_apply, lp.coe_toNorm, norm_weightedDyadicBlocks_apply, add_mul,
        Real.rpow_add two_pos, mul_mul_mul_comm]
      gcongr
      exact ha j
  refine ⟨w, hw, hwn.trans ?_⟩
  calc C * ‖lp.mulL ℝ ℝ q (lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily u)) a‖
      ≤ C * (K * ‖u‖ * (A * ‖v‖)) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q _ a).trans ?_
        rw [lp.norm_toNorm]
        gcongr
        exact (hKu u).1
    _ = C * (K * A) * ‖u‖ * ‖v‖ := by ring

/-- **The resonant estimate, for an arbitrary dyadic partition** (Bahouri–Chemin–Danchin,
Theorem 2.85). Let `ψ` be a smooth dyadic partition, `N` a natural number and `0 < α + β`. There is
`C ≥ 0`, depending only on `ψ`, `N`, `φ`, `α` and `β`, such that, for `1/r = 1/p₁ + 1/p₂`,
`1/q = 1/q₁ + 1/q₂`, `u ∈ B^α_{p₁,q₁}` and `v ∈ B^β_{p₂,q₂}`, the resonant part
`R(u, v) = ∑ⱼ ψⱼ(D) u · ∑_{|k - j| ≤ N} ψₖ(D) v` converges in the tempered distributions to an
element of `B^{α+β}_{r,q}` of norm at most `C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_dyadicBlock_smul_sum_dyadicBlock (hψ : IsDyadicPartition ψ) (N : ℕ)
    (φ : ContDiffBump (0 : E)) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [p₁.HolderTriple p₂ r] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ w : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((dyadicBlock hψ.toIsDyadicFamily j u •
          ∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ.toIsDyadicFamily k v :
            Lp F r (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨b, hspec⟩ := exists_isVanishingOn_fourier_dyadicBlock_smul_sum (F := F)
    hψ.toIsDyadicFamily N
  obtain ⟨C, hC, hball⟩ := exists_hasSum_toDistr_and_norm_le_of_ball (F := F) φ hαβ b
  obtain ⟨K₁, hK₁, hKu⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := ℂ) hψ φ α
  obtain ⟨K₂, hK₂, hKv⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hψ φ β
  set D : ℝ := 2 ^ (|β| * (N + 1 : ℕ))
  have hD : 0 ≤ D := by positivity
  refine ⟨C * D * (2 * (N + 1 : ℕ)) * (K₁ * K₂), by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  set a := lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily u)
  set c₀ := lp.toNorm (weightedDyadicBlocks hψ.toIsDyadicFamily v)
  obtain ⟨c, hc, hcn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le c₀ (N + 1)
  obtain ⟨w, hw, hwn⟩ := hball _ (D • lp.mulL ℝ ℝ q a c) (hspec u v) fun j ↦ by
    have hnorm := (Lp.norm_smul_le (r := r) (dyadicBlock hψ.toIsDyadicFamily j u)
      (∑ k ∈ Finset.Icc (j - N) (j + N), dyadicBlock hψ.toIsDyadicFamily k v)).trans
        (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans <|
      (two_rpow_mul_mul_sum_Icc_le α β N j
        (x := fun i ↦ ‖dyadicBlock hψ.toIsDyadicFamily i u‖) (norm_nonneg _)
        fun _ _ ↦ norm_nonneg _).trans_eq ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.mulL_apply_apply, hc, a, c₀,
      lp.coe_toNorm, norm_weightedDyadicBlocks_apply, D]
  refine ⟨w, hw, hwn.trans ?_⟩
  calc C * ‖D • lp.mulL ℝ ℝ q a c‖ = C * (D * ‖lp.mulL ℝ ℝ q a c‖) := by
        rw [norm_smul, Real.norm_of_nonneg hD]
    _ ≤ C * (D * (K₁ * ‖u‖ * (2 * (N + 1 : ℕ) * (K₂ * ‖v‖)))) := by
        gcongr
        refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a c).trans ?_
        gcongr
        · exact lp.norm_toNorm.trans_le (hKu u).1
        · exact hcn.trans (by gcongr; exact lp.norm_toNorm.trans_le (hKv v).1)
    _ = C * D * (2 * (N + 1 : ℕ)) * (K₁ * K₂) * ‖u‖ * ‖v‖ := by ring

end TauCeti.BesovSpace
