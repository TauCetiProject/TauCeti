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
* `TemperedDistribution.rieszDerivBlock_fourierMultiplierCLM_comm`: `|D|^s Pⱼ` commutes with every
  Fourier multiplier of temperate growth.
* `TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm`: `|D|^s Pᵢ` commutes
  with the blocks `Pⱼ`.
* `TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq`:
  `|D|^s Pᵢ (Pⱼ u) = |D|^s Pⱼ (Pᵢ u)`.
* `TemperedDistribution.rieszDerivBlock_mem_vanishingAtLowFrequencies`: `|D|^s Pⱼ u ∈ 𝓢'_h`.
* `TemperedDistribution.exists_rieszDerivBlock_eq_sum_Ico`: `|D|^s Pⱼ u` is the finite sum
  `∑_{j - L ≤ k < j + L} |D|^s Pⱼ Pₖ u` over the neighbouring blocks, also for the blocks `Pₖ` of a
  second bump function.
* `TemperedDistribution.exists_rieszDerivBlock_eq_and_norm_le`: `|D|^s Pⱼ` is bounded on every
  `Lᵖ`, `1 ≤ p ≤ ∞`, with norm at most `C 2^{js}`.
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

/-- The Riesz derivatives of blocks commute with every Fourier multiplier of temperate growth. -/
theorem rieszDerivBlock_fourierMultiplierCLM_comm {g : E → ℂ} (hg : g.HasTemperateGrowth) (s : ℝ)
    (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (rieszDerivBlock F φ s j u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _) hg, mul_comm]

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

/-- **The Riesz derivative of a block only sees the neighbouring blocks.** For two bump functions
`φ` and `φ'` there is `L`, not depending on `s`, `j` or `u`, such that
`|D|^s P'ⱼ u = ∑_{j - L ≤ k < j + L} |D|^s P'ⱼ Pₖ u`, where `P` and `P'` are the homogeneous blocks
built from `φ` and `φ'`. -/
theorem exists_rieszDerivBlock_eq_sum_Ico (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)), rieszDerivBlock F φ' s j u =
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        rieszDerivBlock F φ' s j (homogeneousLittlewoodPaleyBlock F φ k u) := by
  obtain ⟨L, hL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ'
  refine ⟨L, fun s j u ↦ ?_⟩
  -- Both sides vanish at low frequencies, and their blocks agree.
  refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ'
    (rieszDerivBlock_mem_vanishingAtLowFrequencies φ' s j u)
    (sum_mem fun k _ ↦ rieszDerivBlock_mem_vanishingAtLowFrequencies φ' s j _) fun i ↦ ?_
  simp_rw [map_sum, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
    rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq φ' s j i]
  rw [← map_sum, ← hL]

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

end TemperedDistribution
