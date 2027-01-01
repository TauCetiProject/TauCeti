/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.MeasureTheory.Function.Lp.Star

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

For `g ∈ Lᵖ` and `s < n / p`, where `n` is the dimension of `E` and `1/∞ = 0`, the series
`∑ⱼ |D|^{-s} Pⱼ g` converges in `𝓢'` (`TemperedDistribution.exists_hasSum_rieszDerivBlock_neg`). At
low frequencies, Bernstein's inequality gives `‖|D|^{-s} Pⱼ g‖_∞ ≤ C 2^{j(n/p - s)} ‖g‖_p`, a
geometric series as `j → -∞` because `s < n/p`. At high frequencies, `|D|^{-s} Pⱼ g` is the image of
`|D|^{-s-2N} Pⱼ g` under the Fourier multiplier `(2π‖ξ‖)^{2N}`, continuous on `𝓢'`, and
`‖|D|^{-s-2N} Pⱼ g‖_p ≤ C 2^{-j(s+2N)} ‖g‖_p`, a geometric series as `j → ∞` for `2N > -s`.

## Main declarations

* `TemperedDistribution.rieszDerivBlock F φ s j`: the operator `|D|^s Pⱼ` on `𝓢'(E, F)`.
* `TemperedDistribution.rieszDerivBlock_zero_left`: `|D|^0 Pⱼ = Pⱼ`.
* `TemperedDistribution.rieszDerivBlock_rieszDerivBlock`:
  `|D|^t Pᵢ (|D|^s Pⱼ u) = |D|^{s + t} Pᵢ (Pⱼ u)`.
* `TemperedDistribution.rieszDerivBlock_fourierMultiplierCLM_comm`: `|D|^s Pⱼ` commutes with every
  Fourier multiplier.
* `TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm`: `|D|^s Pᵢ` commutes
  with the blocks `Pⱼ`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq`: for two bump
  functions, `P'ᵢ (|D|^s Pⱼ u) = |D|^s P'ᵢ (Pⱼ u)`.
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
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_of_hasSum_rieszDerivBlock`: if
  `∑ⱼ |D|^s Pⱼ v = w` in `𝓢'`, then `Pᵢ w = |D|^s Pᵢ v` for every `i`.
* `TemperedDistribution.rieszDerivBlock_laplacian`: `|D|^t Pⱼ (Δ u) = -|D|^{t + 2} Pⱼ u`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock_laplacian`:
  `Pⱼ u = -|D|^{-2} Pⱼ (Δ u)`.
* `TemperedDistribution.exists_inner_eq_zero_of_eq_rieszDerivBlock`: for functions with values in a
  Hilbert space, the pieces `|D|^s Pⱼ u` are almost orthogonal in `L²`.
* `TemperedDistribution.inner_eq_inner_of_eq_rieszDerivBlock`: `|D|^s Pⱼ` is symmetric on `L²`.
* `TemperedDistribution.exists_hasSum_rieszDerivBlock_neg`: for `g ∈ Lᵖ` and `s < n / p`, `n` the
  dimension of `E`, the series `∑ⱼ |D|^{-s} Pⱼ g` converges in `𝓢'` to an element of `𝓢'_h`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (the homogeneous Littlewood–Paley decomposition).
-/

public section

open FourierTransform Distribution
open scoped Laplacian SchwartzMap ENNReal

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

/-- The Riesz derivatives of blocks commute with every Fourier multiplier. -/
theorem rieszDerivBlock_fourierMultiplierCLM_comm (g : E → ℂ) (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (rieszDerivBlock F φ s j u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    fourierMultiplierCLM_fourierMultiplierCLM_comm]

/-- The Riesz derivatives of blocks commute with the blocks: `|D|^s Pᵢ (Pⱼ u) = Pⱼ (|D|^s Pᵢ u)`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      homogeneousLittlewoodPaleyBlock F φ j (rieszDerivBlock F φ s i u) := by
  rw [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  exact rieszDerivBlock_fourierMultiplierCLM_comm φ _ s i u

/-- **Riesz derivatives and blocks of two bump functions.** The Riesz derivative can be moved from
the block `Pⱼ` of `φ` to the block `P'ᵢ` of `φ'`: `P'ᵢ (|D|^s Pⱼ u) = |D|^s P'ᵢ (Pⱼ u)`. -/
theorem homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq (φ' : ContDiffBump (0 : E)) (s : ℝ)
    (i j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ' i (rieszDerivBlock F φ s j u) =
      rieszDerivBlock F φ' s i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (φ'.hasTemperateGrowth_ofReal_littlewoodPaley i),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, ContDiffBump.coe_littlewoodPaleyPiece, Complex.real_smul]
  ring

/-- **The block weight can be moved between the indices:**
`|D|^s Pᵢ (Pⱼ u) = |D|^s Pⱼ (Pᵢ u)`, both being the Fourier multiplier by `(2π‖ξ‖)^s ψᵢ ξ ψⱼ ξ`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      rieszDerivBlock F φ s j (homogeneousLittlewoodPaleyBlock F φ i u) := by
  rw [← homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq φ φ,
    rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm]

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
`F` and `φ`, such that `|D|^s Pᵢ (Pₖ u) = 0` for every order `s` whenever `|k - i| ≥ L`. -/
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
`F`, `φ` and `s`, such that for every `1 ≤ p ≤ ∞`, every `j ∈ ℤ` and every `f ∈ Lᵖ`, `|D|^s Pⱼ f` is
an `Lᵖ` function with `‖|D|^s Pⱼ f‖_p ≤ C 2^{js} ‖f‖_p`. Its kernel is `2^{js}` times the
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

/-- **The blocks of a sum of Riesz derivatives of blocks.** If the series `∑ⱼ |D|^s Pⱼ v` converges
in the tempered distributions to `w`, then `Pᵢ w = |D|^s Pᵢ v` for every `i`. -/
theorem homogeneousLittlewoodPaleyBlock_eq_of_hasSum_rieszDerivBlock {s : ℝ} {v w : 𝓢'(E, F)}
    (h : HasSum (fun j ↦ rieszDerivBlock F φ s j v) w) (i : ℤ) :
    homogeneousLittlewoodPaleyBlock F φ i w = rieszDerivBlock F φ s i v := by
  -- `Pᵢ w = ∑ⱼ Pᵢ (|D|^s Pⱼ v) = ∑ⱼ |D|^s Pᵢ (Pⱼ v) = |D|^s Pᵢ v`.
  refine (h.map (homogeneousLittlewoodPaleyBlock F φ i)
    (ContinuousLinearMap.continuous _)).unique ?_
  refine (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s i v).congr_fun fun j ↦ ?_
  rw [Function.comp_apply, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
    rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq]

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

/-- The Laplacian is minus the Fourier multiplier by `(2π)²‖ξ‖²`. -/
private theorem laplacian_eq_neg_fourierMultiplierCLM (u : 𝓢'(E, F)) :
    Δ u = -fourierMultiplierCLM F (fun ξ ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ 1) u := by
  have h : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ 1) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    simp
  rw [laplacian_eq_fourierMultiplierCLM, h, fourierMultiplierCLM_smul (by fun_prop), neg_smul,
    smul_apply, Complex.coe_smul]

/-- **The Laplacian raises the order of the Riesz derivatives of blocks by two**, with a sign:
`|D|^t Pⱼ (Δ u) = -|D|^{t + 2} Pⱼ u`. -/
theorem rieszDerivBlock_laplacian (t : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ t j (Δ u) = -rieszDerivBlock F φ (t + 2) j u := by
  rw [laplacian_eq_neg_fourierMultiplierCLM, map_neg, rieszDerivBlock_fourierMultiplierCLM_comm,
    fourierMultiplierCLM_sq_pow_rieszDerivBlock, Nat.cast_one, mul_one]

/-- **The blocks of a tempered distribution are determined by its Laplacian**:
`Pⱼ u = -|D|^{-2} Pⱼ (Δ u)` for every `j`, where `-|D|^{-2} Pⱼ` is the Fourier multiplier by
`-(4π²‖ξ‖²)⁻¹ ψⱼ ξ`. -/
theorem homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock_laplacian (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j u = -rieszDerivBlock F φ (-2) j (Δ u) := by
  rw [rieszDerivBlock_laplacian, neg_add_cancel, rieszDerivBlock_zero_left, neg_neg]

/-! ### Inverting the Riesz derivative -/

section Lp

open MeasureTheory Filter

variable [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The high-frequency half of `∑ⱼ |D|^t Pⱼ g` converges in `𝓢'` for every order `t` and every
`g ∈ Lᵖ`: it is the image under the Fourier multiplier `(2π‖ξ‖)^{2N}` of a series converging
geometrically in `Lᵖ`. -/
private theorem summable_rieszDerivBlock_natCast (t : ℝ) (g : Lp F p (volume : Measure E)) :
    Summable fun k : ℕ ↦ rieszDerivBlock F φ t k (g : 𝓢'(E, F)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (t - 2 * N)
  choose h hh hhn using fun k : ℕ ↦ hC k g
  have ht : t - 2 * N < 0 := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  have hsum : Summable h := by
    refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ht)).mul_left C).mul_right ‖g‖) fun k ↦ ?_
    refine (hhn k).trans_eq ?_
    rw [Real.rpow_mul zero_le_two, Int.cast_natCast, Real.rpow_natCast]
  refine (hsum.map ((fourierMultiplierCLM F fun ξ ↦
    (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) ∘L Lp.toTemperedDistributionCLM F volume p)
      (ContinuousLinearMap.continuous _)).congr fun k ↦ ?_
  rw [Function.comp_apply, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hh,
    fourierMultiplierCLM_sq_pow_rieszDerivBlock, sub_add_cancel]

/-- The low-frequency half of `∑ⱼ |D|^{-s} Pⱼ g` converges in `𝓢'` for `g ∈ Lᵖ` and `s < n / p`: by
Bernstein's inequality it converges geometrically in `L^∞`. -/
private theorem summable_rieszDerivBlock_neg_neg_natCast {s : ℝ}
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (g : Lp F p (volume : Measure E)) :
    Summable fun k : ℕ ↦ rieszDerivBlock F φ (-s) (-(k + 1 : ℤ)) (g : 𝓢'(E, F)) := by
  set e : ℝ := Module.finrank ℝ E * p.toReal⁻¹
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (-s)
  obtain ⟨B, hB, hBern⟩ := TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier
    (E := E) (p := p) (q := ∞) le_top
  choose h hh hhn using fun k : ℕ ↦ hC (-(k + 1 : ℤ)) g
  choose w hw hwn using fun k : ℕ ↦ hBern
    (mul_pos (zpow_pos two_pos (-(k + 1 : ℤ))) φ.rOut_pos) (h k)
    (by rw [← hh]; exact isVanishingOn_fourier_rieszDerivBlock φ (-s) _ _)
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hwn
  have hr : (2 : ℝ) ^ (-(e - s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : Summable w := by
    refine Summable.of_norm_bounded (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one
      (by positivity) hr)).mul_left (B * φ.rOut ^ e * C * ‖g‖)) fun k ↦ (hwn k).trans ?_
    have h2 : (0 : ℝ) < 2 ^ (-(k + 1 : ℤ)) := zpow_pos two_pos _
    have hpow : ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ e * 2 ^ (-s * (-(k + 1 : ℤ) : ℤ)) =
        (2 ^ (-(e - s))) ^ (k + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1
      push_cast
      ring
    calc _ ≤ B * (2 ^ (-(k + 1 : ℤ)) * φ.rOut) ^ e *
          (C * 2 ^ (-s * (-(k + 1 : ℤ) : ℤ)) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (hhn k)
            (mul_nonneg hB (Real.rpow_nonneg (mul_pos h2 φ.rOut_pos).le _))
      _ = B * φ.rOut ^ e * C * ‖g‖ * (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ e *
            2 ^ (-s * (-(k + 1 : ℤ) : ℤ))) := by
          rw [Real.mul_rpow h2.le φ.rOut_pos.le]
          ring
      _ = _ := by rw [hpow]
  refine (hsum.map (Lp.toTemperedDistributionCLM F volume ∞)
    (ContinuousLinearMap.continuous _)).congr fun k ↦ ?_
  rw [Function.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hw, hh]

/-- **The Riesz potential of an `Lᵖ` function.** For `g ∈ Lᵖ` and `s < n / p`, where `n` is the
dimension of `E` and `1/∞ = 0`, the series `∑_{j ∈ ℤ} |D|^{-s} Pⱼ g` converges in the tempered
distributions, to a distribution `u ∈ 𝓢'_h` with blocks `Pⱼ u = |D|^{-s} Pⱼ g`. -/
theorem exists_hasSum_rieszDerivBlock_neg {s : ℝ} (hs : s < Module.finrank ℝ E * p.toReal⁻¹)
    (g : Lp F p (volume : Measure E)) :
    ∃ u : 𝓢'(E, F), HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j (g : 𝓢'(E, F))) u ∧
      u ∈ vanishingAtLowFrequencies F φ ∧
        ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = rieszDerivBlock F φ (-s) j g := by
  obtain ⟨a, ha⟩ := summable_rieszDerivBlock_natCast φ (-s) g
  obtain ⟨b, hb⟩ := summable_rieszDerivBlock_neg_neg_natCast φ hs g
  have hsum : HasSum (fun j : ℤ ↦ rieszDerivBlock F φ (-s) j (g : 𝓢'(E, F))) (a + b) :=
    HasSum.of_nat_of_neg_add_one ha hb
  have hblock := homogeneousLittlewoodPaleyBlock_eq_of_hasSum_rieszDerivBlock φ hsum
  refine ⟨a + b, hsum, (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).2 ?_, hblock⟩
  simp only [hblock]
  exact hsum.comp Finset.tendsto_Ioc_atBot_prod_atTop

end Lp

section L2

open MeasureTheory
open scoped InnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **The pieces `|D|^s Pⱼ u` are almost orthogonal in `L²`.** There is `N`, depending only on `G`
and `φ`, such that `⟪|D|^s Pⱼ u, |D|^s Pₖ u⟫ = 0` whenever `j + N ≤ k` and the pieces are `L²`
functions. -/
theorem exists_inner_eq_zero_of_eq_rieszDerivBlock :
    ∃ N : ℕ, ∀ (s : ℝ) (u : 𝓢'(E, G)) (f : ℤ → Lp G 2 (volume : Measure E)),
      (∀ j, (f j : 𝓢'(E, G)) = rieszDerivBlock G φ s j u) →
        ∀ j k : ℤ, j + N ≤ k → ⟪f j, f k⟫_ℂ = 0 := by
  obtain ⟨L, hL⟩ := exists_rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq_zero (F := G) φ
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨2 * L, fun s u f hf j k hjk ↦ ?_⟩
  -- The block `Pᵢ` of the piece of index `l` is `|D|^s Pₗ (Pᵢ u)`.
  have hblock (i l : ℤ) : (Lp.fourierMultiplierCLM G (m i) (f l) : 𝓢'(E, G)) =
      rieszDerivBlock G φ s l (homogeneousLittlewoodPaleyBlock G φ i u) := by
    rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm i), hf,
      rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm]
  -- So the piece of index `j` is the sum of its blocks `Pᵢ` with `|i - j| < L`.
  have hsum : f j = ∑ i ∈ Finset.Ioo (j - L) (j + L), Lp.fourierMultiplierCLM G (m i) (f j) := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [Lp.toTemperedDistribution_sum, hf]
    simp_rw [hblock]
    exact (hasSum_rieszDerivBlock_homogeneousLittlewoodPaleyBlock φ s j u).unique
      (hasSum_sum_of_ne_finset_zero fun i hi ↦ hL s j i hi u)
  rw [hsum, sum_inner]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have h0 : Lp.fourierMultiplierCLM G (m i) (f k) = 0 := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [hblock, Lp.toTemperedDistribution_zero]
    refine hL s k i (fun hi' ↦ ?_) u
    rw [Finset.mem_Ioo] at hi hi'
    push_cast at hjk
    omega
  rw [← ContinuousLinearMap.adjoint_inner_right, (Lp.isSelfAdjoint_fourierMultiplierCLM
    (Lp.star_eq_self_of_ae_eq_ofReal (hm i))).adjoint_eq, h0, inner_zero_right]

/-- **The Riesz derivative of a block is symmetric on `L²`**, since its symbol is real:
`⟪|D|^s Pⱼ f, g⟫ = ⟪f, |D|^s Pⱼ g⟫` for `f, g ∈ L²`. -/
theorem inner_eq_inner_of_eq_rieszDerivBlock {φ : ContDiffBump (0 : E)} {s : ℝ} {j : ℤ}
    {f g f' g' : Lp G 2 (volume : Measure E)}
    (hf : (f' : 𝓢'(E, G)) = rieszDerivBlock G φ s j f)
    (hg : (g' : 𝓢'(E, G)) = rieszDerivBlock G φ s j g) : ⟪f', g⟫_ℂ = ⟪f, g'⟫_ℂ := by
  set σ : 𝓢(E, ℂ) := φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j
  have hσ : MemLp σ ∞ (volume : Measure E) := σ.memLp ∞ ENNReal.top_ne_zero
  have hmul (f f' : Lp G 2 (volume : Measure E))
      (hf : (f' : 𝓢'(E, G)) = rieszDerivBlock G φ s j f) :
      f' = Lp.fourierMultiplierCLM G (hσ.toLp σ) f := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [hf, rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
      Lp.fourierMultiplierCLM_toTemperedDistribution_eq f σ.hasTemperateGrowth hσ]
  have hreal : star (hσ.toLp σ) = hσ.toLp σ := by
    refine Lp.star_eq_self_of_ae_eq_ofReal
      (u := fun ξ ↦ φ.littlewoodPaley j ξ * (2 * Real.pi * ‖ξ‖) ^ s) ?_
    filter_upwards [hσ.coeFn_toLp] with ξ hξ
    rw [hξ]
    simp [σ]
  rw [hmul f f' hf, hmul g g' hg, ← ContinuousLinearMap.adjoint_inner_right,
    (Lp.isSelfAdjoint_fourierMultiplierCLM hreal).adjoint_eq]

end L2

end TemperedDistribution
