/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Riesz derivatives of the homogeneous Littlewood–Paley blocks

Let `φ` be a bump function on a finite-dimensional real inner product space `E`, with homogeneous
Littlewood–Paley cutoffs `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`, `j ∈ ℤ`, and blocks
`Pⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)` (`TemperedDistribution.homogeneousLittlewoodPaleyBlock`). The Riesz
derivative `|D|^s = (-Δ)^{s/2}` of real order `s` is the Fourier multiplier by `(2π‖ξ‖)^s`, which
is not smooth at the origin unless `s` is an even natural number, so it does not act on all
tempered distributions. Its composition with a block does: the symbol

`(2π‖ξ‖)^s ψⱼ ξ`

is a Schwartz function: the Riesz symbol is smooth away from the origin
(`TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow`) and `ψⱼ` vanishes near it, so the product is the
Littlewood–Paley piece `ContDiffBump.littlewoodPaleyPiece` of the Riesz symbol. The resulting
operator `|D|^s Pⱼ` on `𝓢'(E, F)` is `TemperedDistribution.rieszDerivBlock F φ s j`. These
operators are how the realised homogeneous Sobolev spaces `\dot W^{s,p}` are defined
(`TauCeti.HomogeneousSobolevSpace`): a distribution `u` vanishing at low frequencies has Riesz
derivative `g` when `Pⱼ g = |D|^s Pⱼ u` for every `j`.

On the Fourier side the symbols multiply, and `(2π‖ξ‖)^t (2π‖ξ‖)^s = (2π‖ξ‖)^{s + t}` off the
origin, where the cutoffs vanish anyway. So
`|D|^t Pᵢ (|D|^s Pⱼ u) = |D|^{s + t} Pᵢ (Pⱼ u)`
(`TemperedDistribution.rieszDerivBlock_rieszDerivBlock`). In particular `|D|^{-s} Pᵢ` undoes
`|D|^s Pⱼ` up to the blocks `Pᵢ Pⱼ`, and a distribution vanishing at low frequencies is determined
by its Riesz derivative blocks of any one order
(`TemperedDistribution.eq_of_forall_rieszDerivBlock_eq`).

## Main declarations

* `TemperedDistribution.rieszDerivBlock F φ s j`: the operator `|D|^s Pⱼ` on `𝓢'(E, F)`.
* `TemperedDistribution.rieszDerivBlock_zero_left`: `|D|^0 Pⱼ = Pⱼ`.
* `TemperedDistribution.rieszDerivBlock_rieszDerivBlock`:
  `|D|^t Pᵢ (|D|^s Pⱼ u) = |D|^{s + t} Pᵢ (Pⱼ u)`.
* `TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm`: `|D|^s Pᵢ` commutes
  with the blocks `Pⱼ`.
* `TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq`:
  `|D|^s Pᵢ (Pⱼ u) = |D|^s Pⱼ (Pᵢ u)`.
* `TemperedDistribution.rieszDerivBlock_mem_vanishingAtLowFrequencies`: `|D|^s Pⱼ u ∈ 𝓢'_h`.
* `TemperedDistribution.exists_rieszDerivBlock_eq_and_norm_le`: `|D|^s Pⱼ` is bounded on every
  `Lᵖ`, `1 ≤ p ≤ ∞`, with norm at most `C 2^{js}`.
* `TemperedDistribution.hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock`:
  `|D|^s Pᵢ u = ∑ₖ |D|^s Pᵢ (Pₖ u)`.
* `TemperedDistribution.rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock`: if
  `Pⱼ g = |D|^s Pⱼ u` for every `j`, then `Pⱼ u = |D|^{-s} Pⱼ g` for every `j`.
* `TemperedDistribution.eq_of_forall_rieszDerivBlock_eq`: two distributions vanishing at low
  frequencies with the same blocks `|D|^s Pⱼ`, `j ∈ ℤ`, are equal.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (the homogeneous Littlewood–Paley decomposition).
-/

public section

open FourierTransform Distribution
open scoped SchwartzMap ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The **Riesz derivative of a homogeneous block**, `|D|^s Pⱼ u = 𝓕⁻ ((2π‖ξ‖)^s ψⱼ • 𝓕 u)`: the
Fourier multiplier by the Riesz symbol `(2π‖ξ‖)^s` of order `s ∈ ℝ` times the dyadic cutoff
`ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)`. The product is a smooth compactly supported symbol, so
`|D|^s Pⱼ` acts on every tempered distribution. -/
noncomputable def rieszDerivBlock (φ : ContDiffBump (0 : E)) (s : ℝ) (j : ℤ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F
    (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j)

variable (φ : ContDiffBump (0 : E))

/-- `TemperedDistribution.rieszDerivBlock` is the Fourier multiplier by the Littlewood–Paley piece
of the Riesz symbol `(2π‖ξ‖)^s`. -/
theorem rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece (s : ℝ) (j : ℤ) :
    rieszDerivBlock F φ s j = fourierMultiplierCLM F
      (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j) :=
  (rfl)

/-- Unfolding `TemperedDistribution.rieszDerivBlock`. -/
theorem rieszDerivBlock_eq_fourierMultiplierCLM (s : ℝ) (j : ℤ) :
    rieszDerivBlock F φ s j = fourierMultiplierCLM F
      fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, φ.coe_littlewoodPaleyPiece]
  congr 1
  funext ξ
  rw [Complex.real_smul, ← Complex.ofReal_mul, mul_comm]

/-- At order `0` the Riesz derivative of a block is the block itself: `|D|^0 Pⱼ = Pⱼ`. -/
@[simp]
theorem rieszDerivBlock_zero_left (j : ℤ) :
    rieszDerivBlock F φ 0 j = homogeneousLittlewoodPaleyBlock F φ j := by
  simp [rieszDerivBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]

/-- **Composition of Riesz derivatives of blocks.** The orders add and the blocks multiply:
`|D|^t Pᵢ (|D|^s Pⱼ u) = |D|^{s + t} Pᵢ (Pⱼ u)`. -/
theorem rieszDerivBlock_rieszDerivBlock (s t : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ t i (rieszDerivBlock F φ s j u) =
      rieszDerivBlock F φ (s + t) i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  linear_combination φ.rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley s t i j ξ

/-- **`|D|^{-s}` undoes `|D|^s` on blocks:** `|D|^{-s} Pᵢ (|D|^s Pⱼ u) = Pᵢ (Pⱼ u)`. -/
theorem rieszDerivBlock_neg_rieszDerivBlock (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ (-s) i (rieszDerivBlock F φ s j u) =
      homogeneousLittlewoodPaleyBlock F φ i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  rw [rieszDerivBlock_rieszDerivBlock, add_neg_cancel, rieszDerivBlock_zero_left]

/-- The Riesz derivatives of blocks commute with the blocks: `|D|^s Pᵢ (Pⱼ u) = Pⱼ (|D|^s Pᵢ u)`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      homogeneousLittlewoodPaleyBlock F φ j (rieszDerivBlock F φ s i u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j), mul_comm]

/-- **The block weight can be moved between the indices:**
`|D|^s Pᵢ (Pⱼ u) = |D|^s Pⱼ (Pᵢ u)`, both being the Fourier multiplier by `(2π‖ξ‖)^s ψᵢ ξ ψⱼ ξ`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      rieszDerivBlock F φ s j (homogeneousLittlewoodPaleyBlock F φ i u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley i)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul]
  ring

/-- **The Riesz derivatives of blocks vanish at low frequencies.** For every tempered distribution
`u`, `|D|^s Pⱼ u ∈ 𝓢'_h`. -/
theorem rieszDerivBlock_mem_vanishingAtLowFrequencies (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j u ∈ vanishingAtLowFrequencies F φ := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM]
  refine mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ
    (mul_pos (zpow_pos two_pos (j - 1)) φ.rIn_pos)
    (isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u)
  rw [Metric.mem_ball, dist_zero_right] at hξ
  rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ.le, mul_zero, Complex.ofReal_zero]

/-- **The Riesz derivatives of blocks only see nearby blocks.** There is `L`, depending only on
`φ`, such that `|D|^s Pᵢ (Pₖ u) = 0` for every order `s` whenever `|k - i| ≥ L`. -/
theorem exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero :
    ∃ L : ℕ, ∀ (s : ℝ) (i k : ℤ), k ∉ Finset.Ioo (i - L) (i + L) → ∀ u : 𝓢'(E, F),
      rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ k u) = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨L, fun s i k hk u ↦ ?_⟩
  have h0 (ξ : E) : φ.littlewoodPaley k ξ * φ.littlewoodPaley i ξ = 0 := by
    rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hk
    rcases hk with hk | hk
    · exact hL k i (by omega) ξ
    · rw [mul_comm]
      exact hL i k hk ξ
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley k)
      (SchwartzMap.hasTemperateGrowth _)]
  have hsymb : ((fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ)) *
      ⇑(φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) i)) =
        fun _ ↦ 0 := by
    funext ξ
    simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, h0, Complex.ofReal_zero, zero_mul]
  rw [hsymb, fourierMultiplierCLM_const, zero_smul, zero_apply]

section Lp

open MeasureTheory

variable [CompleteSpace F]

/-- **The Riesz derivatives of the blocks are bounded on `Lᵖ`.** There is `C`, depending only on
`φ` and `s`, such that for every `1 ≤ p ≤ ∞`, every `j ∈ ℤ` and every `f ∈ Lᵖ`, `|D|^s Pⱼ f` is an
`Lᵖ` function with `‖|D|^s Pⱼ f‖_p ≤ C 2^{js} ‖f‖_p`. Its kernel is `2^{js}` times the
`L¹`-normalised dilate of the kernel of `|D|^s P₀`, so one can take `C = ‖𝓕⁻ ((2π‖·‖)^s ψ₀)‖₁`. -/
theorem exists_rieszDerivBlock_eq_and_norm_le (s : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        rieszDerivBlock F φ s j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  set m : E → ℂ := fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley 0 ξ : ℝ) : ℂ)
  refine ⟨∫ x, ‖𝓕⁻ m x‖, fun {p} _ j f ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
    (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j) f
  rw [← rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece] at hg
  refine ⟨g, hg, hgf.trans_eq ?_⟩
  rw [φ.coe_littlewoodPaleyPiece]
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  -- The symbol at scale `2^j` is `(2^j)^s` times the dilate of the symbol `m` at scale `1`.
  have hsymb : (fun ξ ↦ φ.littlewoodPaley j ξ • (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) =
      ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • fun ξ ↦ m (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    funext ξ
    have h := congrArg ((↑) : ℝ → ℂ)
      (φ.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero s j ξ)
    simp only [m, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast at h ⊢
    linear_combination h
  rw [hsymb, Real.fourierInv_const_smul]
  simp only [Pi.smul_apply, norm_smul, integral_const_mul]
  rw [TauCeti.integral_norm_fourierInv_comp_smul m (inv_ne_zero h2.ne'),
    ← Real.rpow_intCast_mul zero_le_two, mul_comm (j : ℝ) s, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  ring

end Lp

/-- **A distribution in `𝓢'_h` with vanishing Riesz derivative blocks is zero.** If
`u ∈ 𝓢'_h` and `|D|^s Pⱼ u = 0` for every `j ∈ ℤ`, then `u = 0`. -/
theorem eq_zero_of_forall_rieszDerivBlock_eq_zero {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) {s : ℝ} (h : ∀ j, rieszDerivBlock F φ s j u = 0) :
    u = 0 := by
  obtain ⟨L, hL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ
  refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ hu (zero_mem _) fun i ↦ ?_
  -- Each block `Pᵢ u = ∑ⱼ Pᵢ Pⱼ u = ∑ⱼ |D|^{-s} Pᵢ (|D|^s Pⱼ u)` vanishes.
  rw [map_zero, hL i u]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← rieszDerivBlock_neg_rieszDerivBlock φ s, h j, map_zero]

/-- **A distribution in `𝓢'_h` is determined by its Riesz derivative blocks.** If `u, v ∈ 𝓢'_h`
and `|D|^s Pⱼ u = |D|^s Pⱼ v` for every `j ∈ ℤ`, then `u = v`. -/
theorem eq_of_forall_rieszDerivBlock_eq {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ) {s : ℝ}
    (h : ∀ j, rieszDerivBlock F φ s j u = rieszDerivBlock F φ s j v) : u = v :=
  sub_eq_zero.1 <| eq_zero_of_forall_rieszDerivBlock_eq_zero φ (sub_mem hu hv) fun j ↦ by
    rw [map_sub, h j, sub_self]

/-- **The Riesz derivative of a block is the sum of the Riesz derivatives of the pieces of its
argument:** `|D|^s Pᵢ u = ∑ₖ |D|^s Pᵢ (Pₖ u)`, a sum with finitely many nonzero terms. No condition
on the low frequencies of `u` is needed. -/
theorem hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock (s : ℝ) (i : ℤ) (u : 𝓢'(E, F)) :
    HasSum (fun k ↦ rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ k u))
      (rieszDerivBlock F φ s i u) := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  obtain ⟨M, hM⟩ := exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero (F := F) φ
  -- Enlarge the overlap width `L` to `L + M`, beyond which the terms vanish.
  have hsum := sum_Ioo_homogeneousLittlewoodPaleyBlock_compL_homogeneousLittlewoodPaleyBlock
    (F := F) φ (L := L + M) (fun j k hjk ↦ hL j k (by push_cast at hjk; omega)) i
  have heq : rieszDerivBlock F φ s i u =
      ∑ k ∈ Finset.Ioo (i - (L + M : ℕ)) (i + (L + M : ℕ)),
        rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ k u) := by
    refine eq_of_forall_rieszDerivBlock_eq φ (rieszDerivBlock_mem_vanishingAtLowFrequencies φ s i u)
      (sum_mem fun k _ ↦ rieszDerivBlock_mem_vanishingAtLowFrequencies φ s i _) (s := -s) fun l ↦ ?_
    simp_rw [map_sum, rieszDerivBlock_neg_rieszDerivBlock]
    rw [← map_sum]
    congr 1
    have h := congr($hsum u)
    rw [sum_apply] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ ↦ homogeneousLittlewoodPaleyBlock_comm φ φ k i u
  rw [heq]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ hM s i k (fun hk' ↦ hk ?_) u
  rw [Finset.mem_Ioo] at hk' ⊢
  push_cast
  omega

/-- **The Riesz derivative of order `-s` inverts that of order `s`.** If the blocks of `g` are
`Pⱼ g = |D|^s Pⱼ u`, then the blocks of `u` are `Pⱼ u = |D|^{-s} Pⱼ g`. -/
theorem rieszDerivBlock_neg_eq_homogeneousLittlewoodPaleyBlock {s : ℝ} {u g : 𝓢'(E, F)}
    (h : ∀ j, homogeneousLittlewoodPaleyBlock F φ j g = rieszDerivBlock F φ s j u) (j : ℤ) :
    rieszDerivBlock F φ (-s) j g = homogeneousLittlewoodPaleyBlock F φ j u := by
  refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
    (rieszDerivBlock_mem_vanishingAtLowFrequencies φ (-s) j g)
    (homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies φ j u) fun i ↦ ?_
  rw [← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm, h,
    rieszDerivBlock_neg_rieszDerivBlock, homogeneousLittlewoodPaleyBlock_comm φ φ]

/-- **The spectrum of `|D|^s Pⱼ u`** lies in the closed ball of radius `2^j φ.rOut`. -/
theorem isVanishingOn_fourier_rieszDerivBlock (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (rieszDerivBlock F φ s j u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  rw [φ.littlewoodPaley_eq_zero_of_le_norm hξ.le, mul_zero, Complex.ofReal_zero]

/-- **Raising the order by an even integer.** The Fourier multiplier by the smooth symbol
`((2π‖ξ‖)²)^N`, which acts on all tempered distributions, maps `|D|^s Pⱼ u` to
`|D|^{s + 2N} Pⱼ u`. -/
theorem fourierMultiplierCLM_sq_pow_rieszDerivBlock (s : ℝ) (N : ℕ) (j : ℤ) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fun ξ ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N)
      (rieszDerivBlock F φ s j u) = rieszDerivBlock F φ (s + 2 * N) j u := by
  have hg : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N).HasTemperateGrowth := by
    fun_prop
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _) hg,
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
    rw [Real.rpow_add hpos, Real.rpow_mul hpos.le, Real.rpow_ofNat, Real.rpow_natCast]
    push_cast
    ring

end TemperedDistribution
