/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Complete
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LpReconstruction
import TauCeti.Analysis.SpecificLimits.BilateralGeometric
import TauCeti.MeasureTheory.Function.Holder

/-!
# Products in homogeneous Besov spaces

Let `n` be the dimension of `E`, and let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks
of a bump function `φ`. Let `s₁, s₂ < n / 2` with `0 < s₁ + s₂`, and put `s = s₁ + s₂ - n / 2`. This
file constructs the product

`\dot B^{s₁}_{2,2} × \dot B^{s₂}_{2,2} → \dot B^s_{2,q}`, `1 ≤ q ≤ ∞`,

as a continuous bilinear map (`TauCeti.HomogeneousBesovSpace.smulL`). Neither factor needs to be a
function: one of the orders may be negative. On `ℝ⁴`, with `\dot H^σ = \dot B^σ_{2,2}`, the orders
`s₁ = 1` and `s₂ = σ + 1` give the product `\dot H^1 × \dot H^{σ+1} → \dot H^σ` for `-2 < σ < 1`,
and `s₁ = s₂ = 1`, `q = 1` gives `‖u v‖_{\dot B^0_{2,1}} ≤ C ‖u‖_{\dot H^1} ‖v‖_{\dot H^1}`.

## The product

The product is the double series `∑_{j, l} Pⱼ u · Pₗ v` of the pointwise products of blocks, which
are functions in `L¹`. The series converges absolutely in `\dot B^s_{2,1}`, hence unconditionally in
the tempered distributions, because the realisation of `\dot B^s_{2,1}` in `𝓢'` is continuous
(`TauCeti.HomogeneousBesovSpace.continuous_realization`). So it does not depend on the order of
summation, on the choice of truncations, or on a decomposition of the pairs `(j, l)` into
paraproducts and a remainder.

The estimate uses the spectra of the products. For some `N`, the block `Pₖ (Pⱼ u · Pₗ v)` vanishes
unless either `|j - l| ≤ N` and `k ≤ max j l + N`, or `|j - l| > N` and `|k - max j l| ≤ N`.
Bernstein's inequality bounds its `L²` norm by a multiple of `2^{in/2} ‖Pⱼ u‖₂ ‖Pₗ v‖₂` for each of
`i = j`, `i = l` and `i = k`. With `aⱼ = 2^{j s₁} ‖Pⱼ u‖₂` and `bₗ = 2^{l s₂} ‖Pₗ v‖₂`, choosing the
output frequency `i = k` in the first case and the lower input frequency in the second gives

`2^{ks} ‖Pₖ (Pⱼ u · Pₗ v)‖₂ ≤ C 2^{-δ|k - j|} 2^{-δ|k - l|} aⱼ bₗ`

with `δ = min (n/2 - s₁) (min (n/2 - s₂) ((s₁ + s₂)/2)) > 0`. The Cauchy–Schwarz inequality for this
kernel bounds the sum over `(j, l, k)` by `C' ‖a‖₂ ‖b‖₂ = C' ‖u‖ ‖v‖`.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.smulL`: the product as a continuous bilinear map.
  `TauCeti.HomogeneousBesovSpace.toDistr_smulL_eq_toDistr_smulL` and
  `TauCeti.HomogeneousBesovSpace.inclusion_smulL`: it does not depend on the fine index `q`.
* `TauCeti.HomogeneousBesovSpace.smulOnL`: the part of the product carried by a set of pairs
  `(j, l)`, with `TauCeti.HomogeneousBesovSpace.hasSum_smulOnL`,
  `TauCeti.HomogeneousBesovSpace.inclusion_smulOnL`, and
  `TauCeti.HomogeneousBesovSpace.exists_norm_smulOnL_le`, a bound uniform in the set.
* `TauCeti.HomogeneousBesovSpace.hasSum_smulL` and `TauCeti.HomogeneousBesovSpace.smulL_eq_iff`: the
  product is the sum of the double series, and is characterised by it.
* `TauCeti.HomogeneousBesovSpace.tendsto_sum_block_smul_sum_block`: it is the limit of the products
  of the annular Fourier truncations of the factors.
* `TauCeti.HomogeneousBesovSpace.toDistr_smulL_of_toDistr_eq`: for factors that are functions in
  `L^{p₁}` and `L^{p₂}` it is the pointwise product.
* `TauCeti.HomogeneousBesovSpace.exists_hasSum_and_norm_le_of_finrank_eq_four` and
  `exists_homogeneousBesovSpace_zero_two_one_hasSum_and_norm_le_of_finrank_eq_four`, in the same
  namespace: the two bounds in dimension four, into `\dot B^σ_{2,2}` and into `\dot B^0_{2,1}`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.6
  (the homogeneous paraproduct and remainder).
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric TemperedDistribution Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

/-! ### The kernel of the product -/

/-- The exponent for comparable inputs, estimated at the output frequency. -/
private theorem exponent_le_of_abs_sub_le {s₁ s₂ δ n x y : ℝ} (hδ : 0 ≤ δ)
    (h : 2 * δ ≤ s₁ + s₂) (hx : x ≤ 2 * n) (hxy : |x - y| ≤ n) :
    s₁ * x + s₂ * y ≤ (|s₂| + 4 * (s₁ + s₂) + δ) * n - δ * |x| - δ * |y| := by
  have hy : |y| ≤ |x| + n := by
    linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y]
  have hmain : (s₁ + s₂) * x ≤ 4 * ((s₁ + s₂) * n) - 2 * δ * |x| := by
    have h' := mul_le_mul_of_nonneg_right h (abs_nonneg x)
    have h0 : 0 ≤ s₁ + s₂ := by linarith
    rcases abs_cases x with ⟨hx', -⟩ | ⟨hx', -⟩ <;> rw [hx'] at h' ⊢ <;>
      nlinarith [mul_le_mul_of_nonneg_left hx h0, mul_nonneg h0 ((abs_nonneg _).trans hxy)]
  have h₂ : -(s₂ * (x - y)) ≤ |s₂| * n :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)))
  linarith [mul_le_mul_of_nonneg_left hy hδ]

/-- The exponent for separated inputs, estimated at the lower input frequency. -/
private theorem exponent_le_of_nonneg {a b c δ n x y : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ c - b)
    (hx : |x| ≤ n) (hy : 0 ≤ y) :
    a * x + b * y - c * y ≤ (|a| + δ) * n - δ * |x| - δ * |y| := by
  have h₁ : a * x ≤ |a| * n :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  rw [abs_of_nonneg hy]
  linarith [mul_le_mul_of_nonneg_right h hy, mul_le_mul_of_nonneg_left hx hδ]

/-- The exponent estimate behind the product: for each triple of indices `(j, l, k)` allowed by the
spectra, one of the three bounds of the block `Pₖ (Pⱼ u · Pₗ v)` decays geometrically in both
`|k - j|` and `|k - l|`. -/
private theorem exists_exponent_le {s₁ s₂ s c δ : ℝ} (hs : s₁ + s₂ = s + c) (hδ : 0 ≤ δ)
    (h₁ : δ ≤ c - s₁) (h₂ : δ ≤ c - s₂) (h₃ : 2 * δ ≤ s₁ + s₂) {N : ℕ} {j l k : ℤ}
    (hk : k ≤ max j l + N) (hk' : |j - l| ≤ N ∨ max j l ≤ k + N) :
    ∃ i, (i = j ∨ i = l ∨ i = k) ∧ s * k + c * i - s₁ * j - s₂ * l ≤
      (|s₁| + |s₂| + 4 * (s₁ + s₂) + δ) * N - δ * |(k - j : ℤ)| - δ * |(k - l : ℤ)| := by
  obtain rfl : s = s₁ + s₂ - c := by linarith
  have ha₁ : 0 ≤ |s₁| * N := by positivity
  have ha₂ : 0 ≤ |s₂| * N := by positivity
  have hσ : 0 ≤ (s₁ + s₂) * N := mul_nonneg (by linarith) N.cast_nonneg
  push_cast
  by_cases hjl : |j - l| ≤ N
  · refine ⟨k, .inr (.inr rfl), ?_⟩
    have hx : k - j ≤ 2 * N := by rw [abs_le] at hjl; omega
    have hxy : |(k - j) - (k - l)| ≤ N := by rwa [sub_sub_sub_cancel_left, abs_sub_comm]
    have := exponent_le_of_abs_sub_le (n := N) (x := k - j) (y := k - l) hδ h₃
      (by exact_mod_cast hx) (by exact_mod_cast hxy)
    linarith
  · replace hk' := hk'.resolve_left hjl
    rw [not_le, lt_abs] at hjl
    rcases hjl with hjl | hjl
    · -- `v` has the lower frequency.
      refine ⟨l, .inr (.inl rfl), ?_⟩
      have hx : |k - j| ≤ N := by rw [abs_le]; omega
      have hy : 0 ≤ k - l := by omega
      have := exponent_le_of_nonneg (a := s₁) (n := N) (x := k - j) (y := k - l) hδ h₂
        (by exact_mod_cast hx) (by exact_mod_cast hy)
      linarith
    · -- `u` has the lower frequency.
      refine ⟨j, .inl rfl, ?_⟩
      have hx : |k - l| ≤ N := by rw [abs_le]; omega
      have hy : 0 ≤ k - j := by omega
      have := exponent_le_of_nonneg (a := s₂) (n := N) (x := k - l) (y := k - j) hδ h₁
        (by exact_mod_cast hx) (by exact_mod_cast hy)
      linarith

/-! ### The blocks of a product of two blocks -/

variable {φ : ContDiffBump (0 : E)} {s₁ s₂ : ℝ} {q₁ q₂ : ℝ≥0∞}

variable (F φ) in
/-- A block of a product of two blocks, estimated at the output frequency: the product is an `L¹`
function, and Bernstein's inequality for `Pₖ` raises the integrability from `L¹` to `L²`. -/
private theorem exists_block_smul_block_eq_and_norm_le_output :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s₁ s₂ : ℝ} {q₁ q₂ : ℝ≥0∞} (u : HomogeneousBesovSpace ℂ φ s₁ 2 q₁)
      (v : HomogeneousBesovSpace F φ s₂ 2 q₂) (j l k : ℤ), ∃ h : Lp F 2 (volume : Measure E),
        homogeneousLittlewoodPaleyBlock F φ k
          ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = h ∧
        ‖h‖ ≤ C * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * k) * (‖u.block j‖ * ‖v.block l‖) := by
  obtain ⟨A, hA⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨B, hB, hBern⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ
    (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  rw [show (Module.finrank ℝ E : ℝ) * ((1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) =
    Module.finrank ℝ E / 2 by norm_num; ring] at hBern
  refine ⟨B * max A 0, by positivity, fun u v j l k ↦ ?_⟩
  obtain ⟨t, ht, htn⟩ := hA k (u.block j • v.block l : Lp F 1 (volume : Measure E))
  obtain ⟨h, hh, hhn⟩ := hBern k _ t ht
  refine ⟨h, hh, hhn.trans ?_⟩
  calc B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * k) * ‖t‖
      ≤ B * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * k) *
          (max A 0 * (‖u.block j‖ * ‖v.block l‖)) := by
        gcongr
        refine htn.trans ?_
        gcongr
        exacts [le_max_left A 0, Lp.norm_smul_le _ _]
    _ = _ := by ring

variable (F φ) in
/-- A block of a product of two blocks, estimated at either input frequency `i`: Bernstein's
inequality puts the block of index `i` in `L^∞`, and the product with the other one is in `L²`. -/
private theorem exists_block_smul_block_eq_and_norm_le_input :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s₁ s₂ : ℝ} {q₁ q₂ : ℝ≥0∞} (u : HomogeneousBesovSpace ℂ φ s₁ 2 q₁)
      (v : HomogeneousBesovSpace F φ s₂ 2 q₂) (j l k i : ℤ), i = j ∨ i = l →
        ∃ h : Lp F 2 (volume : Measure E), homogeneousLittlewoodPaleyBlock F φ k
          ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = h ∧
        ‖h‖ ≤ C * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * i) * (‖u.block j‖ * ‖v.block l‖) := by
  obtain ⟨A, hA⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨B₁, hB₁, hBern₁⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le
    (F := ℂ) φ (le_top : (2 : ℝ≥0∞) ≤ ∞)
  obtain ⟨B₂, hB₂, hBern₂⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le
    (F := F) φ (le_top : (2 : ℝ≥0∞) ≤ ∞)
  rw [show (Module.finrank ℝ E : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) =
    Module.finrank ℝ E / 2 by norm_num; ring] at hBern₁ hBern₂
  refine ⟨max A 0 * max B₁ B₂, by positivity, fun u v j l k i hi ↦ ?_⟩
  set w : ℝ := 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * i)
  -- It is enough to write the product as an `L²` function `z` with the expected bound.
  suffices hz : ∃ z : Lp F 2 (volume : Measure E),
      ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = z ∧
        ‖z‖ ≤ max B₁ B₂ * w * (‖u.block j‖ * ‖v.block l‖) by
    obtain ⟨z, hz, hzn⟩ := hz
    obtain ⟨h, hh, hhn⟩ := hA k z
    refine ⟨h, hz ▸ hh, hhn.trans ?_⟩
    rw [mul_assoc (max A 0), mul_assoc (max A 0)]
    exact mul_le_mul (le_max_left A 0) hzn (norm_nonneg _) (le_max_right A 0)
  rcases hi with rfl | rfl
  · obtain ⟨f, hf, hfn⟩ := hBern₁ i u.toDistr (u.block i) (u.coe_block i).symm
    refine ⟨f • v.block l, Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq (r := 1) (r' := 2)
      (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ((u.coe_block i).trans hf)) .rfl,
      (Lp.norm_smul_le _ _).trans ?_⟩
    rw [← mul_assoc]
    gcongr
    exact hfn.trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨g, hg, hgn⟩ := hBern₂ i v.toDistr (v.block i) (v.coe_block i).symm
    refine ⟨u.block j • g, Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq (r := 1) (r' := 2) .rfl
      (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ((v.coe_block i).trans hg)),
      (Lp.norm_smul_le _ _).trans ?_⟩
    rw [mul_left_comm]
    gcongr
    exact hgn.trans (by gcongr; exact le_max_right _ _)

variable (F φ) in
/-- **The three bounds for a block of a product.** For `u, v` with `L²` blocks, the block
`Pₖ (Pⱼ u · Pₗ v)` of the `L¹` function `Pⱼ u · Pₗ v` is an `L²` function, and its norm is at most
`C 2^{in/2} ‖Pⱼ u‖₂ ‖Pₗ v‖₂` for each of `i = j, l, k`. -/
private theorem exists_block_smul_block_eq_and_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s₁ s₂ : ℝ} {q₁ q₂ : ℝ≥0∞} (u : HomogeneousBesovSpace ℂ φ s₁ 2 q₁)
      (v : HomogeneousBesovSpace F φ s₂ 2 q₂) (j l k : ℤ), ∃ h : Lp F 2 (volume : Measure E),
        homogeneousLittlewoodPaleyBlock F φ k
          ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = h ∧
        ∀ i, i = j ∨ i = l ∨ i = k →
          ‖h‖ ≤ C * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * i) * (‖u.block j‖ * ‖v.block l‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_block_smul_block_eq_and_norm_le_output F φ
  obtain ⟨C₂, -, h₂⟩ := exists_block_smul_block_eq_and_norm_le_input F φ
  refine ⟨max C₁ C₂, by positivity, fun u v j l k ↦ ?_⟩
  obtain ⟨h, hh, hhn⟩ := h₁ u v j l k
  refine ⟨h, hh, fun i hi ↦ ?_⟩
  rcases or_assoc.2 hi with hi | rfl
  · obtain ⟨h', hh', hhn'⟩ := h₂ u v j l k i hi
    obtain rfl : h = h' := Lp.toTemperedDistribution_injective (hh.symm.trans hh')
    exact hhn'.trans (by gcongr; exact le_max_right _ _)
  · exact hhn.trans (by gcongr; exact le_max_left _ _)

variable (F φ) in
/-- **The spectrum of a product of two blocks.** There is `N`, depending only on `φ`, such that
`Pₖ (Pⱼ u · Pₗ v) = 0` unless `k ≤ max j l + N`, and unless `|j - l| ≤ N` or `max j l ≤ k + N`. -/
private theorem exists_block_smul_block_eq_zero :
    ∃ N : ℕ, ∀ {s₁ s₂ : ℝ} {q₁ q₂ : ℝ≥0∞} (u : HomogeneousBesovSpace ℂ φ s₁ 2 q₁)
      (v : HomogeneousBesovSpace F φ s₂ 2 q₂) (j l k : ℤ),
        ¬ (k ≤ max j l + N ∧ (|j - l| ≤ N ∨ max j l ≤ k + N)) →
          homogeneousLittlewoodPaleyBlock F φ k
            ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = 0 := by
  obtain ⟨N₀, hN₀⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set R := φ.rOut
  set ρ := φ.rIn
  have hR : 0 < R := φ.rOut_pos
  refine ⟨N₀ + 3, fun u v j l k h ↦ ?_⟩
  have hprod := Lp.isVanishingOn_fourier_smul (r := 1)
    ((isCompact_closedBall _ _).diff isOpen_ball) ((isCompact_closedBall _ _).diff isOpen_ball)
    (u.isVanishingOn_fourier_block j) (v.isVanishingOn_fourier_block l)
  refine homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hprod fun ξ hξ hmem ↦ h ?_
  obtain ⟨hξ₁, hξ₂⟩ := φ.tsupport_littlewoodPaley_subset k hξ
  obtain ⟨x, hx, y, hy, rfl⟩ := hmem
  simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt] at hx hy
  -- `2^{a + N₀ + 2} ρ > 4 · 2^a R`.
  have hpow {a b : ℤ} (hab : a + N₀ + 2 ≤ b) : 4 * (2 ^ a * R) < 2 ^ b * ρ := by
    calc 4 * (2 ^ a * R) < 4 * (2 ^ a * (2 ^ N₀ * ρ)) := by
          have : (0 : ℝ) < 2 ^ a := by positivity
          gcongr
      _ = 2 ^ (a + N₀ + 2) * ρ := by
          rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast]
          norm_num
          ring
      _ ≤ 2 ^ b * ρ := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hab)
          φ.rIn_pos.le
  have hmono {a b : ℤ} (hab : a ≤ b) : (2 : ℝ) ^ a * R ≤ 2 ^ b * R :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hab) hR.le
  have hpos (a : ℤ) : (0 : ℝ) < 2 ^ a * R := by positivity
  push_cast
  constructor
  · by_contra! hk
    have h₁ := hpow (a := max j l) (b := k - 1) (by omega)
    have h₂ := hmono (le_max_left j l)
    have h₃ := hmono (le_max_right j l)
    linarith [norm_add_le x y, hpos (max j l)]
  · by_contra! hk
    obtain ⟨hjl, hk⟩ := hk
    rw [lt_abs] at hjl
    rcases hjl with hjl | hjl
    · have h₁ := hpow (a := l) (b := j - 1) (by omega)
      have h₂ := hpow (a := k) (b := j - 1) (by omega)
      have h₃ : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa using norm_sub_le (x + y) y
      linarith [hpos l, hpos k]
    · have h₁ := hpow (a := j) (b := l - 1) (by omega)
      have h₂ := hpow (a := k) (b := l - 1) (by omega)
      have h₃ : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by simpa using norm_sub_le (x + y) x
      linarith [hpos j, hpos k]

/-! ### Summing the products of blocks -/

/-- **The kernel bound for the blocks of the products.** For `s₁, s₂ < n / 2`, `0 < s₁ + s₂` and
`s = s₁ + s₂ - n / 2` there are `C` and `0 ≤ r < 1` such that
`2^{ks} ‖Pₖ (Pⱼ u · Pₗ v)‖₂ ≤ C r^|k - j| r^|k - l| (2^{j s₁} ‖Pⱼ u‖₂) (2^{l s₂} ‖Pₗ v‖₂)`. -/
private theorem exists_two_rpow_mul_norm_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : s₁ + s₂ = s + (Module.finrank ℝ E : ℝ) / 2) (h₁ : s₁ < (Module.finrank ℝ E : ℝ) / 2)
    (h₂ : s₂ < (Module.finrank ℝ E : ℝ) / 2) (h₀ : 0 < s₁ + s₂) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) (j l k : ℤ),
        ∃ h : Lp F 2 (volume : Measure E), homogeneousLittlewoodPaleyBlock F φ k
          ((u.block j • v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = h ∧
          (2 : ℝ) ^ (s * k) * ‖h‖ ≤ C * (r ^ (k - j).natAbs * r ^ (k - l).natAbs *
            (‖u.weightedBlocks j‖ * ‖v.weightedBlocks l‖)) := by
  obtain ⟨C, hC, hbound⟩ := exists_block_smul_block_eq_and_norm_le F φ
  obtain ⟨N, hN⟩ := exists_block_smul_block_eq_zero F φ
  set c : ℝ := (Module.finrank ℝ E : ℝ) / 2
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (lt_min (sub_pos.2 h₁) (lt_min (sub_pos.2 h₂) (half_pos h₀)))
  rw [lt_min_iff, lt_min_iff] at hδ'
  have hrpow (m : ℤ) : ((2 : ℝ) ^ (-δ)) ^ m.natAbs = 2 ^ (-(δ * (|m| : ℤ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, neg_mul]
  set K : ℝ := (|s₁| + |s₂| + 4 * (s₁ + s₂) + δ) * N
  refine ⟨C * 2 ^ K, 2 ^ (-δ), by positivity, by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith), fun u v j l k ↦ ?_⟩
  obtain ⟨h, hh, hhn⟩ := hbound u v j l k
  refine ⟨h, hh, ?_⟩
  by_cases hx : k ≤ max j l + N ∧ (|j - l| ≤ N ∨ max j l ≤ k + N)
  · obtain ⟨i, hi, hexp⟩ := exists_exponent_le hs hδ.le hδ'.1.le hδ'.2.1.le (by linarith) hx.1 hx.2
    have hP : 0 ≤ ‖u.block j‖ * ‖v.block l‖ := by positivity
    rw [hrpow, hrpow, norm_weightedBlocks_apply, norm_weightedBlocks_apply]
    calc (2 : ℝ) ^ (s * k) * ‖h‖
        ≤ 2 ^ (s * k) * (C * 2 ^ (c * i) * (‖u.block j‖ * ‖v.block l‖)) := by
          gcongr
          exact hhn i hi
      _ = C * (2 ^ (s * k + c * i) * (‖u.block j‖ * ‖v.block l‖)) := by
          rw [Real.rpow_add two_pos]
          ring
      _ ≤ C * (2 ^ (K + -(δ * (|k - j| : ℤ)) + -(δ * (|k - l| : ℤ)) + s₁ * j + s₂ * l) *
            (‖u.block j‖ * ‖v.block l‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hP) hC
          linarith
      _ = _ := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_add two_pos]
          ring
  · have h0 : h = 0 := Lp.toTemperedDistribution_injective <| by
      dsimp only
      rw [← hh, hN u v j l k hx, Lp.toTemperedDistribution_zero]
    rw [h0, norm_zero, mul_zero]
    positivity

/-- **The products of blocks are summable in `\dot B^s_{2,1}`.** For `s₁, s₂ < n / 2`,
`0 < s₁ + s₂` and `s = s₁ + s₂ - n / 2` there is `C` such that the weighted norms
`2^{ks} ‖Pₖ (Pⱼ u · Pₗ v)‖₂` are summable over all `(j, l, k)`, with sum at most `C ‖u‖ ‖v‖`. -/
private theorem exists_summable_two_rpow_mul_norm_and_tsum_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : s₁ + s₂ = s + (Module.finrank ℝ E : ℝ) / 2) (h₁ : s₁ < (Module.finrank ℝ E : ℝ) / 2)
    (h₂ : s₂ < (Module.finrank ℝ E : ℝ) / 2) (h₀ : 0 < s₁ + s₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ∃ h : (ℤ × ℤ) × ℤ → Lp F 2 (volume : Measure E),
        (∀ x, homogeneousLittlewoodPaleyBlock F φ x.2
          ((u.block x.1.1 • v.block x.1.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) = h x) ∧
        Summable (fun x ↦ (2 : ℝ) ^ (s * x.2) * ‖h x‖) ∧
        ∑' x, (2 : ℝ) ^ (s * x.2) * ‖h x‖ ≤ C * (‖u‖ * ‖v‖) := by
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := exists_two_rpow_mul_norm_le (F := F) φ hs h₁ h₂ h₀
  refine ⟨C * (∑' m : ℤ, r ^ m.natAbs) ^ 2, by positivity, fun u v ↦ ?_⟩
  choose h hh hle using fun x : (ℤ × ℤ) × ℤ ↦ hbound u v x.1.1 x.1.2 x.2
  refine ⟨h, hh, ?_⟩
  have hsq {G : ℤ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : HasSum (fun j ↦ G j ^ (2 : ℝ)) (t ^ (2 : ℝ))) :
      Summable (fun j ↦ G j ^ 2) ∧ √(∑' j, G j ^ 2) = t := by
    simp only [Real.rpow_two] at h
    exact ⟨h.summable, by rw [h.tsum_eq, Real.sqrt_sq ht]⟩
  have hu := hsq (norm_nonneg _) (by simpa using lp.hasSum_norm (by simp) u.weightedBlocks)
  have hv := hsq (norm_nonneg _) (by simpa using lp.hasSum_norm (by simp) v.weightedBlocks)
  obtain ⟨hsum, hsumle⟩ := summable_and_tsum_pow_natAbs_mul_le hr0 hr1
    (fun j ↦ norm_nonneg (u.weightedBlocks j)) (fun j ↦ norm_nonneg (v.weightedBlocks j)) hu.1 hv.1
  rw [hu.2, hv.2] at hsumle
  have hg := (hsum.mul_left C).of_nonneg_of_le (fun x ↦ by positivity) hle
  refine ⟨hg, (hg.tsum_le_tsum hle (hsum.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_assoc C]
  gcongr

/-- **The product as an absolutely convergent series in `\dot B^s_{2,1}`.** For `s₁, s₂ < n / 2`,
`0 < s₁ + s₂` and `s = s₁ + s₂ - n / 2` there is `C` such that for every set `S` of pairs of
indices the double series `∑_{(j, l) ∈ S} Pⱼ u · Pₗ v` converges unconditionally in the tempered
distributions to an element of `\dot B^s_{2,1}` that vanishes at low frequencies, of seminorm at
most `C ‖u‖ ‖v‖`. -/
private theorem exists_hasSum_block_smul_block_and_norm_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : s₁ + s₂ = s + (Module.finrank ℝ E : ℝ) / 2) (h₁ : s₁ < (Module.finrank ℝ E : ℝ) / 2)
    (h₂ : s₂ < (Module.finrank ℝ E : ℝ) / 2) (h₀ : 0 < s₁ + s₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set (ℤ × ℤ))
      (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ∃ w : HomogeneousBesovSpace F φ s 2 1, w.toDistr ∈ vanishingAtLowFrequencies F φ ∧
        HasSum (S.indicator fun x : ℤ × ℤ ↦
          ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧
        ‖w‖ ≤ C * (‖u‖ * ‖v‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) <| by
    have : (0 : ℝ) < Module.finrank ℝ E := by linarith
    exact_mod_cast this
  obtain ⟨C, hC, hsumm⟩ := exists_summable_two_rpow_mul_norm_and_tsum_le (F := F) φ hs h₁ h₂ h₀
  refine ⟨C, hC, fun S u v ↦ ?_⟩
  obtain ⟨h, hh, hsum, hle⟩ := hsumm u v
  have hcond : RealizationCondition E s 2 1 := realizationCondition_two_of_le (by linarith) le_rfl
  have := completeSpace (F := F) (φ := φ) hcond
  -- Each product of blocks is an element of `\dot B^s_{2,1}`.
  have hT (x : ℤ × ℤ) : ∃ T : HomogeneousBesovSpace F φ s 2 1,
      T.toDistr = ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) ∧
        ‖T‖ = ∑' k : ℤ, (2 : ℝ) ^ (s * k) * ‖h (x, k)‖ :=
    exists_toDistr_eq_and_norm_eq_tsum_of_homogeneousLittlewoodPaleyBlock_eq
      (fun k ↦ hh (x, k)) (hsum.prod_factor x)
  choose T hTd hTn using hT
  have hTs : Summable fun x ↦ ‖T x‖ := by simpa only [hTn] using hsum.prod
  have hSs : Summable fun x ↦ ‖S.indicator T x‖ := by
    simpa only [norm_indicator_eq_indicator_norm] using hTs.indicator S
  obtain ⟨w₀, hw₀⟩ := hSs.of_norm
  have hw₀n : ‖w₀‖ ≤ C * (‖u‖ * ‖v‖) := by
    refine (hw₀.norm_le_of_bounded hTs.hasSum fun x ↦ norm_indicator_le_norm_self T x).trans
      (le_trans (le_of_eq ?_) hle)
    simp only [hTn]
    exact hsum.tsum_prod.symm
  -- The realisation is continuous, and is the identity on the products.
  have hreal := hw₀.map (realization hcond) (continuous_realization hcond)
  set w := (memHomogeneousBesov_realization hcond w₀).toHomogeneousBesovSpace
  have hw : w.toDistr = realization hcond w₀ :=
    (memHomogeneousBesov_realization hcond w₀).toDistr_toHomogeneousBesovSpace
  refine ⟨w, hw ▸ realization_mem hcond w₀, ?_, ?_⟩
  · rw [hw]
    refine hreal.congr_fun fun x ↦ ?_
    rw [Function.comp_apply]
    by_cases hx : x ∈ S
    swap
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    -- Each product of blocks lies in `L¹`, so it vanishes at low frequencies.
    have hvan : (T x).toDistr ∈ vanishingAtLowFrequencies F φ := by
      rw [hTd]
      exact (mem_vanishingAtLowFrequencies_iff φ).2
        (tendsto_fourierMultiplierCLM_two_zpow_atBot φ ENNReal.one_ne_top _)
    rw [realization_eq_toDistr hcond _ hvan, hTd]
  · have hins : Inseparable w w₀ := (realization_eq_realization_iff hcond w w₀).1 <| by
      rw [realization_eq_toDistr hcond w (hw ▸ realization_mem hcond w₀), hw]
    rwa [hins.norm_eq_norm]

/-! ### The product -/

variable {s : ℝ} (hs : s₁ + s₂ = s + (Module.finrank ℝ E : ℝ) / 2)
  (h₁ : s₁ < (Module.finrank ℝ E : ℝ) / 2) (h₂ : s₂ < (Module.finrank ℝ E : ℝ) / 2)
  (h₀ : 0 < s₁ + s₂)

/-- The part of the product carried by the pairs of indices in `S`, with values in
`\dot B^s_{2,1}`, used to build `TauCeti.HomogeneousBesovSpace.smulOnL`. -/
private def smulAux (S : Set (ℤ × ℤ)) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
    (v : HomogeneousBesovSpace F φ s₂ 2 2) : HomogeneousBesovSpace F φ s 2 1 :=
  ((exists_hasSum_block_smul_block_and_norm_le (F := F) φ hs h₁ h₂ h₀).choose_spec.2 S u v).choose

private theorem smulAux_spec (S : Set (ℤ × ℤ)) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
    (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulAux hs h₁ h₂ h₀ S u v).toDistr ∈ vanishingAtLowFrequencies F φ ∧
      HasSum (S.indicator fun x : ℤ × ℤ ↦
        ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
        (smulAux hs h₁ h₂ h₀ S u v).toDistr ∧
      ‖smulAux hs h₁ h₂ h₀ S u v‖ ≤
        (exists_hasSum_block_smul_block_and_norm_le (F := F) φ hs h₁ h₂ h₀).choose *
          (‖u‖ * ‖v‖) :=
  ((exists_hasSum_block_smul_block_and_norm_le (F := F) φ hs h₁ h₂ h₀).choose_spec.2
    S u v).choose_spec

private theorem smulAux_eq {S : Set (ℤ × ℤ)} {u : HomogeneousBesovSpace ℂ φ s₁ 2 2}
    {v : HomogeneousBesovSpace F φ s₂ 2 2} {w : HomogeneousBesovSpace F φ s 2 1}
    (h : HasSum (S.indicator fun x : ℤ × ℤ ↦
      ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr) :
    smulAux hs h₁ h₂ h₀ S u v = w :=
  ext ((smulAux_spec hs h₁ h₂ h₀ S u v).2.1.unique h)

/-- **The part of the product carried by a set of pairs of frequencies.** Let `n` be the dimension
of `E`, and let `s₁, s₂ < n / 2`, `0 < s₁ + s₂` and `s = s₁ + s₂ - n / 2`. For a set `S` of pairs of
indices, `u ∈ \dot B^{s₁}_{2,2}` and `v ∈ \dot B^{s₂}_{2,2}`, the series
`∑_{(j, l) ∈ S} Pⱼ u · Pₗ v` of products of homogeneous blocks converges unconditionally in the
tempered distributions (`TauCeti.HomogeneousBesovSpace.hasSum_smulOnL`). Its sum vanishes at low
frequencies and lies in `\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`, and it is a continuous bilinear
function of `(u, v)`. -/
def smulOnL (S : Set (ℤ × ℤ)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    HomogeneousBesovSpace ℂ φ s₁ 2 2 →L[ℂ] HomogeneousBesovSpace F φ s₂ 2 2 →L[ℂ]
      HomogeneousBesovSpace F φ s 2 q :=
  (ContinuousLinearMap.compL ℂ _ _ _ (inclusion F φ s 2 (Fact.out : 1 ≤ q))).comp <|
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (smulAux hs h₁ h₂ h₀ S)
      (fun u₁ u₂ v ↦ smulAux_eq hs h₁ h₂ h₀ <| by
        rw [toDistr_add]
        refine ((smulAux_spec hs h₁ h₂ h₀ S u₁ v).2.1.add
          (smulAux_spec hs h₁ h₂ h₀ S u₂ v).2.1).congr_fun fun x ↦ ?_
        simp only [block_add, Lp.smul_add, Lp.toTemperedDistribution_add, Set.indicator_add])
      (fun c u v ↦ smulAux_eq hs h₁ h₂ h₀ <| by
        rw [toDistr_smul]
        refine ((smulAux_spec hs h₁ h₂ h₀ S u v).2.1.const_smul c).congr_fun fun x ↦ ?_
        simp only [block_smul, Lp.smul_assoc, Lp.toTemperedDistribution_smul,
          Set.indicator_const_smul_apply])
      (fun u v₁ v₂ ↦ smulAux_eq hs h₁ h₂ h₀ <| by
        rw [toDistr_add]
        refine ((smulAux_spec hs h₁ h₂ h₀ S u v₁).2.1.add
          (smulAux_spec hs h₁ h₂ h₀ S u v₂).2.1).congr_fun fun x ↦ ?_
        simp only [block_add, Lp.add_smul, Lp.toTemperedDistribution_add, Set.indicator_add])
      (fun c u v ↦ smulAux_eq hs h₁ h₂ h₀ <| by
        rw [toDistr_smul]
        refine ((smulAux_spec hs h₁ h₂ h₀ S u v).2.1.const_smul c).congr_fun fun x ↦ ?_
        simp only [block_smul, ← Lp.smul_comm, Lp.toTemperedDistribution_smul,
          Set.indicator_const_smul_apply]))
    _ fun u v ↦ ((smulAux_spec hs h₁ h₂ h₀ S u v).2.2).trans_eq (mul_assoc _ _ _).symm

private theorem smulOnL_apply (S : Set (ℤ × ℤ)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    smulOnL hs h₁ h₂ h₀ S q u v = inclusion F φ s 2 Fact.out (smulAux hs h₁ h₂ h₀ S u v) :=
  -- Definitional unfolding of `compL`, `comp`, `mkContinuous₂` and `mk₂`. Rewriting with their
  -- `_apply` lemmas fails: the bound passed to `mkContinuous₂` is stated for `smulAux` itself,
  -- so the motive is not type correct once `mk₂` is unfolded.
  rfl

private theorem toDistr_smulOnL_eq (S : Set (ℤ × ℤ)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulOnL hs h₁ h₂ h₀ S q u v).toDistr = (smulAux hs h₁ h₂ h₀ S u v).toDistr := by
  rw [smulOnL_apply, toDistr_inclusion]

/-- The part of the product carried by `S` is the series `∑_{(j, l) ∈ S} Pⱼ u · Pₗ v`, which
converges unconditionally in the tempered distributions. -/
theorem hasSum_smulOnL (S : Set (ℤ × ℤ)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (S.indicator fun x : ℤ × ℤ ↦
      ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
      (smulOnL hs h₁ h₂ h₀ S q u v).toDistr := by
  rw [toDistr_smulOnL_eq]
  exact (smulAux_spec hs h₁ h₂ h₀ S u v).2.1

/-- The part of the product carried by `S` vanishes at low frequencies. -/
@[simp]
theorem toDistr_smulOnL_mem_vanishingAtLowFrequencies (S : Set (ℤ × ℤ)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulOnL hs h₁ h₂ h₀ S q u v).toDistr ∈ vanishingAtLowFrequencies F φ := by
  rw [toDistr_smulOnL_eq]
  exact (smulAux_spec hs h₁ h₂ h₀ S u v).1

/-- The part of the product carried by `S` is characterised by its series. -/
theorem smulOnL_eq_iff {S : Set (ℤ × ℤ)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : HomogeneousBesovSpace ℂ φ s₁ 2 2} {v : HomogeneousBesovSpace F φ s₂ 2 2}
    {w : HomogeneousBesovSpace F φ s 2 q} :
    smulOnL hs h₁ h₂ h₀ S q u v = w ↔ HasSum (S.indicator fun x : ℤ × ℤ ↦
      ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr :=
  ⟨fun h ↦ h ▸ hasSum_smulOnL hs h₁ h₂ h₀ S q u v,
    fun h ↦ ext ((hasSum_smulOnL hs h₁ h₂ h₀ S q u v).unique h)⟩

/-- The part of the product carried by `S` does not depend on the fine index: its distribution is
the same in `\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`. -/
theorem toDistr_smulOnL_eq_toDistr_smulOnL (S : Set (ℤ × ℤ)) (q q' : ℝ≥0∞) [Fact (1 ≤ q)]
    [Fact (1 ≤ q')] (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulOnL hs h₁ h₂ h₀ S q u v).toDistr = (smulOnL hs h₁ h₂ h₀ S q' u v).toDistr :=
  (hasSum_smulOnL hs h₁ h₂ h₀ S q u v).unique (hasSum_smulOnL hs h₁ h₂ h₀ S q' u v)

/-- The inclusion `\dot B^s_{2,q} ⊆ \dot B^s_{2,q'}`, `q ≤ q'`, maps the part of the product
carried by `S` with fine index `q` to the one with fine index `q'`. -/
@[simp]
theorem inclusion_smulOnL (S : Set (ℤ × ℤ)) {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : q ≤ q') (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    inclusion F φ s 2 hq (smulOnL hs h₁ h₂ h₀ S q u v) = smulOnL hs h₁ h₂ h₀ S q' u v :=
  ext ((toDistr_inclusion hq _).trans (toDistr_smulOnL_eq_toDistr_smulOnL hs h₁ h₂ h₀ S q q' u v))

/-- The parts of the product carried by two disjoint sets of pairs add up to the part carried by
their union. -/
theorem smulOnL_union {S T : Set (ℤ × ℤ)} (hST : Disjoint S T) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    smulOnL (F := F) (φ := φ) hs h₁ h₂ h₀ (S ∪ T) q =
      smulOnL hs h₁ h₂ h₀ S q + smulOnL hs h₁ h₂ h₀ T q := by
  ext1 u
  ext1 v
  rw [smulOnL_eq_iff, Set.indicator_union_of_disjoint hST]
  simp only [FunLike.coe_add, Pi.add_apply, toDistr_add]
  exact (hasSum_smulOnL hs h₁ h₂ h₀ S q u v).add (hasSum_smulOnL hs h₁ h₂ h₀ T q u v)

/-- **The parts of the product are bounded uniformly in the set of pairs of frequencies.** -/
theorem exists_norm_smulOnL_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C : ℝ, ∀ (S : Set (ℤ × ℤ)) (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
      (v : HomogeneousBesovSpace F φ s₂ 2 2),
      ‖smulOnL hs h₁ h₂ h₀ S q u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  refine ⟨‖inclusion F φ s 2 (Fact.out : 1 ≤ q)‖ *
    (exists_hasSum_block_smul_block_and_norm_le (F := F) φ hs h₁ h₂ h₀).choose, fun S u v ↦ ?_⟩
  rw [smulOnL_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  exact (smulAux_spec hs h₁ h₂ h₀ S u v).2.2

/-- **The product of homogeneous Besov spaces.** Let `n` be the dimension of `E`, and let
`s₁, s₂ < n / 2`, `0 < s₁ + s₂` and `s = s₁ + s₂ - n / 2`. For `u ∈ \dot B^{s₁}_{2,2}` and
`v ∈ \dot B^{s₂}_{2,2}` the double series `∑_{j, l ∈ ℤ} Pⱼ u · Pₗ v` of products of homogeneous
blocks converges unconditionally in the tempered distributions
(`TauCeti.HomogeneousBesovSpace.hasSum_smulL`). Its sum, the product `u v`, vanishes at low
frequencies and lies in `\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`, and `(u, v) ↦ u v` is a continuous
bilinear map. -/
def smulL (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    HomogeneousBesovSpace ℂ φ s₁ 2 2 →L[ℂ] HomogeneousBesovSpace F φ s₂ 2 2 →L[ℂ]
      HomogeneousBesovSpace F φ s 2 q :=
  smulOnL hs h₁ h₂ h₀ Set.univ q

/-- The part of the product carried by all pairs of frequencies is the product. -/
@[simp]
theorem smulOnL_univ (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    smulOnL (F := F) (φ := φ) hs h₁ h₂ h₀ Set.univ q = smulL hs h₁ h₂ h₀ q := (rfl)

/-- **The product is the double series `∑_{j, l} Pⱼ u · Pₗ v`**, which converges unconditionally in
the tempered distributions. So every regrouping of the pairs `(j, l)`, for instance Bony's
trichotomy `j ≤ l - 4`, `l ≤ j - 4`, `|j - l| ≤ 3`, computes the same product. -/
theorem hasSum_smulL (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : HomogeneousBesovSpace ℂ φ s₁ 2 2)
    (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    HasSum (fun x : ℤ × ℤ ↦
      ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
      (smulL hs h₁ h₂ h₀ q u v).toDistr := by
  simpa only [smulOnL_univ, Set.indicator_univ] using hasSum_smulOnL hs h₁ h₂ h₀ Set.univ q u v

/-- The product vanishes at low frequencies: it is the realisation in `𝓢'_h` of its class. -/
@[simp]
theorem toDistr_smulL_mem_vanishingAtLowFrequencies (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulL hs h₁ h₂ h₀ q u v).toDistr ∈ vanishingAtLowFrequencies F φ :=
  toDistr_smulOnL_mem_vanishingAtLowFrequencies hs h₁ h₂ h₀ Set.univ q u v

/-- The product is characterised by the series `∑_{j, l} Pⱼ u · Pₗ v`. -/
theorem smulL_eq_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : HomogeneousBesovSpace ℂ φ s₁ 2 2}
    {v : HomogeneousBesovSpace F φ s₂ 2 2} {w : HomogeneousBesovSpace F φ s 2 q} :
    smulL hs h₁ h₂ h₀ q u v = w ↔ HasSum (fun x : ℤ × ℤ ↦
      ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr :=
  ⟨fun h ↦ h ▸ hasSum_smulL hs h₁ h₂ h₀ q u v,
    fun h ↦ ext ((hasSum_smulL hs h₁ h₂ h₀ q u v).unique h)⟩

/-- The product does not depend on the fine index: its distribution is the same in
`\dot B^s_{2,q}` for every `1 ≤ q ≤ ∞`. -/
theorem toDistr_smulL_eq_toDistr_smulL (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    (smulL hs h₁ h₂ h₀ q u v).toDistr = (smulL hs h₁ h₂ h₀ q' u v).toDistr :=
  toDistr_smulOnL_eq_toDistr_smulOnL hs h₁ h₂ h₀ Set.univ q q' u v

/-- The inclusion `\dot B^s_{2,q} ⊆ \dot B^s_{2,q'}`, `q ≤ q'`, maps the product with fine index
`q` to the product with fine index `q'`. -/
@[simp]
theorem inclusion_smulL {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] (hq : q ≤ q')
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    inclusion F φ s 2 hq (smulL hs h₁ h₂ h₀ q u v) = smulL hs h₁ h₂ h₀ q' u v :=
  inclusion_smulOnL hs h₁ h₂ h₀ Set.univ hq u v

/-- **The product is the limit of the products of the annular Fourier truncations** of `u` and `v`:
`(∑_{-M < j ≤ M} Pⱼ u) (∑_{-M < l ≤ M} Pₗ v) → u v` in the tempered distributions. -/
theorem tendsto_sum_block_smul_sum_block (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : HomogeneousBesovSpace ℂ φ s₁ 2 2) (v : HomogeneousBesovSpace F φ s₂ 2 2) :
    Tendsto (fun M : ℕ ↦ (((∑ j ∈ Finset.Ioc (-(M : ℤ)) M, u.block j) •
      ∑ l ∈ Finset.Ioc (-(M : ℤ)) M, v.block l : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 (smulL hs h₁ h₂ h₀ q u v).toDistr) := by
  have hI : Tendsto (fun M : ℕ ↦ Finset.Ioc (-(M : ℤ)) M) atTop atTop :=
    Finset.tendsto_Ioc_neg
  have hbox : Tendsto (fun M : ℕ ↦ Finset.Ioc (-(M : ℤ)) M ×ˢ Finset.Ioc (-(M : ℤ)) M)
      atTop atTop :=
    tendsto_finsetProd_atTop.comp (prod_atTop_atTop_eq (α := Finset ℤ) (β := Finset ℤ) ▸
      hI.prodMk hI)
  have h := hasSum_smulL hs h₁ h₂ h₀ q u v
  rw [HasSum, SummationFilter.unconditional_filter] at h
  refine (h.comp hbox).congr fun M ↦ ?_
  rw [Function.comp_apply, Finset.sum_product, Lp.sum_smul, Lp.toTemperedDistribution_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lp.smul_sum, Lp.toTemperedDistribution_sum]

/-- **The product of functions is their pointwise product.** If the distributions of `u` and `v`
are functions `f ∈ L^{p₁}` and `g ∈ L^{p₂}` with `1 < p₁, p₂ < ∞` and `1/r = 1/p₁ + 1/p₂ ≤ 1`, then
the product `u v` is the pointwise product `f g ∈ Lʳ`. -/
theorem toDistr_smulL_of_toDistr_eq (q : ℝ≥0∞) [Fact (1 ≤ q)] {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r] (hp₁ : 1 < p₁) (hp₁' : p₁ ≠ ∞)
    (hp₂ : 1 < p₂) (hp₂' : p₂ ≠ ∞) {u : HomogeneousBesovSpace ℂ φ s₁ 2 2}
    {v : HomogeneousBesovSpace F φ s₂ 2 2} {f : Lp ℂ p₁ (volume : Measure E)}
    {g : Lp F p₂ (volume : Measure E)} (hf : u.toDistr = f) (hg : v.toDistr = g) :
    (smulL hs h₁ h₂ h₀ q u v).toDistr = ((f • g : Lp F r (volume : Measure E)) : 𝓢'(E, F)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) <| by
    have : (0 : ℝ) < Module.finrank ℝ E := by linarith
    exact_mod_cast this
  obtain ⟨_, hC⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  obtain ⟨_, hC'⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  choose a ha _ using fun j : ℤ ↦ hC j f
  choose b hb _ using fun j : ℤ ↦ hC' j g
  -- The truncations converge in `L^{p₁}` and `L^{p₂}`, so their products converge in `Lʳ`.
  have hlim : Tendsto (fun M : ℕ ↦ (((∑ j ∈ Finset.Ioc (-(M : ℤ)) M, a j) •
      ∑ l ∈ Finset.Ioc (-(M : ℤ)) M, b l : Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      atTop (𝓝 ((f • g : Lp F r (volume : Measure E)) : 𝓢'(E, F))) :=
    ((Lp.toTemperedDistributionCLM F volume r).continuous.tendsto _).comp
      (Lp.tendsto_lpSMul (r := r)
        (tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq φ hp₁ hp₁' ha)
        (tendsto_sum_Ioc_of_homogeneousLittlewoodPaleyBlock_eq φ hp₂ hp₂' hb))
  refine tendsto_nhds_unique (tendsto_sum_block_smul_sum_block hs h₁ h₂ h₀ q u v)
    (hlim.congr fun M ↦ ?_)
  have hu : ⇑(∑ j ∈ Finset.Ioc (-(M : ℤ)) M, a j) =ᵐ[volume]
      ⇑(∑ j ∈ Finset.Ioc (-(M : ℤ)) M, u.block j) := by
    rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    simp only [Lp.toTemperedDistribution_sum, coe_block, hf, ha]
  have hv : ⇑(∑ l ∈ Finset.Ioc (-(M : ℤ)) M, b l) =ᵐ[volume]
      ⇑(∑ l ∈ Finset.Ioc (-(M : ℤ)) M, v.block l) := by
    rw [← Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    simp only [Lp.toTemperedDistribution_sum, coe_block, hg, hb]
  exact Lp.toTemperedDistribution_smul_eq_smul_of_ae_eq (r := r) (r' := 1) hu hv

/-! ### Dimension four -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The orders `1` and `σ + 1` satisfy the hypotheses of `TauCeti.HomogeneousBesovSpace.smulL` in
dimension four exactly in the range `-2 < σ < 1`, with a product of order `σ`. -/
private theorem order_conditions_iff_of_finrank_eq_four (hE : Module.finrank ℝ E = 4) (σ : ℝ) :
    (1 + (σ + 1) = σ + (Module.finrank ℝ E : ℝ) / 2 ∧ (1 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 ∧
      σ + 1 < (Module.finrank ℝ E : ℝ) / 2 ∧ 0 < 1 + (σ + 1)) ↔ -2 < σ ∧ σ < 1 := by
  rw [hE]
  push_cast
  constructor
  · rintro ⟨-, -, h, h'⟩
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

variable (F) in
/-- **The product `\dot H^1 × \dot H^{σ+1} → \dot H^σ` in dimension four**, for `-2 < σ < 1`, where
`\dot H^σ = \dot B^σ_{2,2}`: the double series `∑_{j, l} Pⱼ u · Pₗ v` converges to an element `u v`
of `\dot H^σ` with `‖u v‖ ≤ C ‖u‖ ‖v‖`. -/
theorem exists_hasSum_and_norm_le_of_finrank_eq_four (hE : Module.finrank ℝ E = 4)
    (φ : ContDiffBump (0 : E)) {σ : ℝ} (hσ : -2 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, ∀ (u : HomogeneousBesovSpace ℂ φ 1 2 2) (v : HomogeneousBesovSpace F φ (σ + 1) 2 2),
      ∃ w : HomogeneousBesovSpace F φ σ 2 2, HasSum (fun x : ℤ × ℤ ↦
        ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧
          ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨hs, h₁, h₂, h₀⟩ := (order_conditions_iff_of_finrank_eq_four hE σ).2 ⟨hσ, hσ'⟩
  exact ⟨_, fun u v ↦ ⟨smulL hs h₁ h₂ h₀ 2 u v, hasSum_smulL hs h₁ h₂ h₀ 2 u v,
    (smulL hs h₁ h₂ h₀ 2).le_opNorm₂ u v⟩⟩

variable (F) in
/-- **The bound `‖u v‖_{ℓ¹L²} ≤ C ‖u‖_{\dot H^1} ‖v‖_{\dot H^1}` in dimension four**, where
`ℓ¹L² = \dot B^0_{2,1}` and `\dot H^1 = \dot B^1_{2,2}`: the double series `∑_{j, l} Pⱼ u · Pₗ v`
converges to an element `u v` of `\dot B^0_{2,1}`. -/
theorem exists_homogeneousBesovSpace_zero_two_one_hasSum_and_norm_le_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, ∀ (u : HomogeneousBesovSpace ℂ φ 1 2 2) (v : HomogeneousBesovSpace F φ 1 2 2),
      ∃ w : HomogeneousBesovSpace F φ 0 2 1, HasSum (fun x : ℤ × ℤ ↦
        ((u.block x.1 • v.block x.2 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧
          ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hs : (1 : ℝ) + 1 = 0 + (Module.finrank ℝ E : ℝ) / 2 := by rw [hE]; norm_num
  have h₁ : (1 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by rw [hE]; norm_num
  exact ⟨_, fun u v ↦ ⟨smulL hs h₁ h₁ (by norm_num) 1 u v, hasSum_smulL hs h₁ h₁ _ 1 u v,
    (smulL hs h₁ h₁ (by norm_num) 1).le_opNorm₂ u v⟩⟩

end TauCeti.HomogeneousBesovSpace
