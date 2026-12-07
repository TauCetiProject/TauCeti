/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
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

is smooth and compactly supported, because `ψⱼ` vanishes near the origin
(`ContDiffBump.contDiff_rpow_mul_littlewoodPaley`). The resulting operator
`|D|^s Pⱼ` on `𝓢'(E, F)` is `TemperedDistribution.rieszDerivBlock F φ s j`. These operators are
how the realised homogeneous Sobolev spaces `\dot W^{s,p}` are defined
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

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : ContDiffBump (0 : E))

/-- **The Riesz-weighted cutoffs are smooth.** For every real `s`, the symbol
`ξ ↦ (2π‖ξ‖)^s ψⱼ ξ` is smooth: `ψⱼ` vanishes near the origin, where the power is singular. -/
theorem contDiff_rpow_mul_littlewoodPaley {n : ℕ∞} (s : ℝ) (j : ℤ) :
    ContDiff ℝ n fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1
      (φ.zero_notMem_tsupport_littlewoodPaley j)] with η hη
    simp only [hη, Pi.zero_apply, mul_zero]
  · have hpos : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
    exact ((contDiffAt_const.mul (contDiffAt_norm ℝ hξ)).rpow_const_of_ne hpos.ne').mul
      (φ.contDiff_littlewoodPaley j).contDiffAt

/-- **Products of Riesz-weighted cutoffs.** The weights multiply, including at the origin, where
the cutoffs vanish: `(2π‖ξ‖)^t ψᵢ ξ · (2π‖ξ‖)^s ψⱼ ξ = (2π‖ξ‖)^{s + t} ψᵢ ξ ψⱼ ξ`. -/
theorem rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley (s t : ℝ) (i j : ℤ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ t * φ.littlewoodPaley i ξ *
        ((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ) =
      (2 * Real.pi * ‖ξ‖) ^ (s + t) * (φ.littlewoodPaley i ξ * φ.littlewoodPaley j ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [Real.rpow_add (by positivity)]
    ring

variable [FiniteDimensional ℝ E]

/-- The Riesz-weighted cutoff `ξ ↦ (2π‖ξ‖)^s ψⱼ ξ` has compact support. -/
theorem hasCompactSupport_rpow_mul_littlewoodPaley (s : ℝ) (j : ℤ) :
    HasCompactSupport fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ :=
  (φ.hasCompactSupport_littlewoodPaley j).mul_left

/-- The Riesz-weighted cutoff `ξ ↦ (2π‖ξ‖)^s ψⱼ ξ`, as a complex-valued symbol, has temperate
growth. -/
theorem hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley (s : ℝ) (j : ℤ) :
    (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ)).HasTemperateGrowth :=
  ((φ.hasCompactSupport_rpow_mul_littlewoodPaley s j).comp_left
    Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_rpow_mul_littlewoodPaley s j))

/-- **Dyadic scaling of the Riesz-weighted cutoffs.** The weighted cutoff at scale `2^j` is the one
at scale `1`, rescaled to frequency `2^j` and multiplied by `(2^j)^s`:
`(2π‖ξ‖)^s ψⱼ ξ = (2^j)^s ((2π‖2^{-j} ξ‖)^s ψ₀ (2^{-j} ξ))`. -/
theorem rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero (s : ℝ) (j : ℤ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ =
      ((2 : ℝ) ^ j) ^ s * ((2 * Real.pi * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖) ^ s *
        φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ)) := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [← φ.littlewoodPaley_apply_eq_littlewoodPaley_zero_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h2.le),
    show 2 * Real.pi * (((2 : ℝ) ^ j)⁻¹ * ‖ξ‖) = ((2 : ℝ) ^ j)⁻¹ * (2 * Real.pi * ‖ξ‖) by ring,
    Real.mul_rpow (inv_nonneg.2 h2.le) (by positivity), Real.inv_rpow h2.le, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos h2 s).ne', one_mul]

end ContDiffBump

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
  fourierMultiplierCLM F fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ)

variable (φ : ContDiffBump (0 : E))

/-- Unfolding `TemperedDistribution.rieszDerivBlock`. -/
theorem rieszDerivBlock_eq_fourierMultiplierCLM (s : ℝ) (j : ℤ) :
    rieszDerivBlock F φ s j = fourierMultiplierCLM F
      fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ) :=
  (rfl)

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
  rw [rieszDerivBlock_eq_fourierMultiplierCLM, rieszDerivBlock_eq_fourierMultiplierCLM,
    rieszDerivBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley s j)
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley t i),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley (s + t) i)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, ← Complex.ofReal_mul]
  rw [mul_comm ((2 * Real.pi * ‖ξ‖) ^ s * _),
    φ.rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley]
  congr 1
  ring

/-- **`|D|^{-s}` undoes `|D|^s` on blocks:** `|D|^{-s} Pᵢ (|D|^s Pⱼ u) = Pᵢ (Pⱼ u)`. -/
theorem rieszDerivBlock_neg_rieszDerivBlock (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ (-s) i (rieszDerivBlock F φ s j u) =
      homogeneousLittlewoodPaleyBlock F φ i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  rw [rieszDerivBlock_rieszDerivBlock, add_neg_cancel, rieszDerivBlock_zero_left]

/-- The Riesz derivatives of blocks commute with the blocks: `|D|^s Pᵢ (Pⱼ u) = Pⱼ (|D|^s Pᵢ u)`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      homogeneousLittlewoodPaleyBlock F φ j (rieszDerivBlock F φ s i u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley s i),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley s i)
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j), mul_comm]

/-- **The block weight can be moved between the indices:**
`|D|^s Pᵢ (Pⱼ u) = |D|^s Pⱼ (Pᵢ u)`, both being the Fourier multiplier by `(2π‖ξ‖)^s ψᵢ ξ ψⱼ ξ`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      rieszDerivBlock F φ s j (homogeneousLittlewoodPaleyBlock F φ i u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM, rieszDerivBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley s i),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley i)
      (φ.hasTemperateGrowth_ofReal_rpow_mul_littlewoodPaley s j)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, ← Complex.ofReal_mul]
  congr 1
  ring

/-- **The Riesz derivatives of blocks vanish at low frequencies.** For every tempered distribution
`u`, `|D|^s Pⱼ u ∈ 𝓢'_h`. -/
theorem rieszDerivBlock_mem_vanishingAtLowFrequencies (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j u ∈ vanishingAtLowFrequencies F φ := by
  refine mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ
    (mul_pos (zpow_pos two_pos (j - 1)) φ.rIn_pos)
    (isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u)
  rw [Metric.mem_ball, dist_zero_right] at hξ
  rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ.le, mul_zero, Complex.ofReal_zero]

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
  -- The symbol `(2π‖ξ‖)^s ψⱼ ξ`, as a Schwartz function.
  set σ : 𝓢(E, ℂ) := ((φ.hasCompactSupport_rpow_mul_littlewoodPaley s j).comp_left
    Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff_rpow_mul_littlewoodPaley s j))
  have hcoe : ⇑σ = fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ) :=
    funext fun ξ ↦ HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hcoe] at hg hgf
  refine ⟨g, hg, hgf.trans_eq ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  -- The symbol at scale `2^j` is `(2^j)^s` times the dilate of the symbol `m` at scale `1`.
  have hsymb : (fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ)) =
      ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • fun ξ ↦ m (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    funext ξ
    simp only [m, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul,
      φ.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero s j ξ]
  rw [hsymb, Real.fourierInv_const_smul]
  simp only [Pi.smul_apply, norm_smul, integral_const_mul]
  rw [TauCeti.integral_norm_fourierInv_comp_smul m (inv_ne_zero h2.ne'), Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h2.le s), ← Real.rpow_intCast,
    ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) s]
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
