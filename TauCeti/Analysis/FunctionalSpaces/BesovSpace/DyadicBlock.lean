/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Partition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Blocks and low-frequency cut-offs of a smooth dyadic family on Besov spaces

Let `ψ₀, ψ₁, ψ₂, …` be a smooth dyadic family (`TauCeti.IsDyadicFamily`), for instance the dyadic
partition of an arbitrary smooth cutoff function (`TauCeti.IsDyadicTelescope`). For an element `u`
of a Besov space `B^s_{p,q}`, the block `ψⱼ(D) u = 𝓕⁻ (ψⱼ 𝓕 u)` is an `Lᵖ` function. This file
defines the blocks and their partial sums, the low-frequency cut-offs `∑_{k < m} ψₖ(D) u`, as
continuous linear maps `B^s_{p,q} → Lᵖ`.

For the Littlewood–Paley partition of the bump function that defines the Besov space these are
`TauCeti.BesovSpace.block` and `TauCeti.BesovSpace.lowPass`. For the partition of a cutoff function
`χ` the cut-off of index `m + 1` is the Fourier multiplier `χ (2^{-m} D)`.

## Main declarations

* `TauCeti.BesovSpace.dyadicBlock`: the block `ψⱼ(D) : B^s_{p,q} → Lᵖ`.
* `TauCeti.BesovSpace.dyadicLowPass`: the low-frequency cut-off `∑_{k < m} ψₖ(D) : B^s_{p,q} → Lᵖ`.
* `TauCeti.BesovSpace.coe_dyadicLowPass_succ`: for the partition of a cutoff function `χ`, the
  cut-off of index `m + 1` is `χ (2^{-m} D)`.
* `TauCeti.BesovSpace.isVanishingOn_fourier_dyadicBlock` and
  `TauCeti.BesovSpace.isVanishingOn_fourier_dyadicBlock_succ`: the spectra of the blocks lie in
  dyadic balls, and in dyadic annuli for the partition of a cutoff function.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ψ : ℕ → E → ℝ}

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **The block `ψⱼ(D) u` of a smooth dyadic family**, as a continuous linear map from `B^s_{p,q}`
to `Lᵖ`. -/
def dyadicBlock (hψ : IsDyadicFamily ψ) (j : ℕ) :
    BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ •
    (lp.evalCLM ℂ (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q j).comp (weightedDyadicBlocks hψ)

/-- The `Lᵖ` function `dyadicBlock hψ j u` is the Fourier multiplier `ψⱼ(D) u`. -/
@[simp]
theorem coe_dyadicBlock (hψ : IsDyadicFamily ψ) (j : ℕ) (u : BesovSpace F φ s p q) :
    (dyadicBlock hψ j u : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u.toDistr := by
  have h : dyadicBlock hψ j u = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • weightedDyadicBlocks hψ u j := by
    rw [dyadicBlock, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply]
  rw [h, Lp.toTemperedDistribution_smul, coe_weightedDyadicBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The weighted block of index `j` has norm `2^{js} ‖ψⱼ(D) u‖_p`. -/
theorem norm_weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q) (j : ℕ) :
    ‖weightedDyadicBlocks hψ u j‖ = 2 ^ (s * j) * ‖dyadicBlock hψ j u‖ :=
  norm_weightedDyadicBlocks_apply_of_eq hψ (coe_dyadicBlock hψ j u).symm

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the blocks
are `TauCeti.BesovSpace.block`. -/
@[simp]
theorem dyadicBlock_inhomogeneousLittlewoodPaley (j : ℕ) (u : BesovSpace F φ s p q) :
    dyadicBlock φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily j u =
      u.block j :=
  Lp.toTemperedDistribution_injective <|
    (coe_dyadicBlock _ j u).trans ((u.coe_block j).trans (littlewoodPaleyBlock_apply φ j _)).symm

/-- **The low-frequency cut-off `∑_{k < m} ψₖ(D) u` of a smooth dyadic family**, as a continuous
linear map from `B^s_{p,q}` to `Lᵖ`. -/
def dyadicLowPass (hψ : IsDyadicFamily ψ) (m : ℕ) :
    BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  ∑ k ∈ Finset.range m, dyadicBlock hψ k

/-- Unfolding `TauCeti.BesovSpace.dyadicLowPass`. -/
theorem dyadicLowPass_apply (hψ : IsDyadicFamily ψ) (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass hψ m u = ∑ k ∈ Finset.range m, dyadicBlock hψ k u := by
  simp [dyadicLowPass]

@[simp]
theorem dyadicLowPass_zero (hψ : IsDyadicFamily ψ) :
    (dyadicLowPass hψ 0 : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E)) = 0 := by
  simp [dyadicLowPass]

/-- `S_{m+1} = S_m + P_m`: the low-frequency cut-off of index `m + 1` is the cut-off of index `m`
plus the block of index `m`. -/
theorem dyadicLowPass_succ (hψ : IsDyadicFamily ψ) (m : ℕ) :
    (dyadicLowPass hψ (m + 1) : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E)) =
      dyadicLowPass hψ m + dyadicBlock hψ m :=
  Finset.sum_range_succ _ m

/-- `S_{m+1} u = S_m u + P_m u`, the applied form of
`TauCeti.BesovSpace.dyadicLowPass_succ`. -/
theorem dyadicLowPass_succ_apply (hψ : IsDyadicFamily ψ) (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass hψ (m + 1) u = dyadicLowPass hψ m u + dyadicBlock hψ m u := by
  rw [dyadicLowPass_succ, _root_.add_apply]

/-- For the Littlewood–Paley partition of the bump function that defines the Besov space, the
low-frequency cut-offs are `TauCeti.BesovSpace.lowPass`. -/
@[simp]
theorem dyadicLowPass_inhomogeneousLittlewoodPaley (m : ℕ) (u : BesovSpace F φ s p q) :
    dyadicLowPass φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily m u =
      u.lowPass m := by
  simp [dyadicLowPass_apply, lowPass_eq_sum]

/-- The weighted norm `2^{js} ‖ψⱼ(D) u‖_p` of a block is at most the norm of the sequence of
weighted blocks. -/
theorem rpow_mul_norm_dyadicBlock_le (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖dyadicBlock hψ j u‖ ≤ ‖weightedDyadicBlocks hψ u‖ :=
  (norm_weightedDyadicBlocks_apply hψ u j).symm.trans_le
    (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _ j)

/-- **The spectra of the blocks lie in dyadic balls.** If the pieces `ψⱼ` of a smooth dyadic family
are supported in the balls of radius `2^j b`, then the Fourier transform of `ψⱼ(D) u` vanishes
outside the ball of radius `2^j b`. Such a `b` exists for every smooth dyadic family, by
`TauCeti.IsDyadicFamily.exists_norm_le_and_le_one_add_norm`. -/
theorem isVanishingOn_fourier_dyadicBlock (hψ : IsDyadicFamily ψ) {b : ℝ}
    (hb : ∀ (j : ℕ) (ξ : E), ψ j ξ ≠ 0 → ‖ξ‖ ≤ 2 ^ j * b) (u : BesovSpace F φ s p q) (j : ℕ) :
    IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ := by
  rw [coe_dyadicBlock]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
  rw [Complex.ofReal_eq_zero]
  by_contra h0
  exact hξ (mem_closedBall_zero_iff.2 (hb j ξ h0))

section Telescope

variable {χ : E → ℝ} {ρ R : ℝ}

/-- **The low-frequency cut-offs of a cutoff function.** For the dyadic partition of `χ`, the
cut-off of index `m + 1` is the Fourier multiplier `χ (2^{-m} D)`. -/
theorem coe_dyadicLowPass_succ (h : IsDyadicTelescope χ ρ R ψ) (m : ℕ)
    (u : BesovSpace F φ s p q) :
    (dyadicLowPass h.isDyadicPartition.toIsDyadicFamily (m + 1) u : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (χ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) u.toDistr := by
  simp_rw [← h.sum_range_succ m, Complex.ofReal_sum]
  rw [fourierMultiplierCLM_sum F fun k _ ↦
      h.isDyadicPartition.toIsDyadicFamily.hasTemperateGrowth_ofReal k, _root_.sum_apply,
    dyadicLowPass_apply,
    Lp.toTemperedDistribution_sum]
  simp

/-- **The spectra of the blocks of a cutoff function lie in dyadic annuli.** For the dyadic
partition of a cutoff function with radii `ρ` and `R`, the Fourier transform of the block of index
`j + 1` vanishes outside the annulus `2^j ρ ≤ ‖ξ‖ ≤ 2^{j+1} R`. -/
theorem isVanishingOn_fourier_dyadicBlock_succ (h : IsDyadicTelescope χ ρ R ψ) (j : ℕ)
    (u : BesovSpace F φ s p q) :
    IsVanishingOn (𝓕 (dyadicBlock h.isDyadicPartition.toIsDyadicFamily (j + 1) u : 𝓢'(E, F)) :
      𝓢'(E, F)) (closedBall 0 (2 ^ (j + 1) * R) \ ball 0 (2 ^ j * ρ))ᶜ := by
  rw [coe_dyadicBlock]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
  rw [Complex.ofReal_eq_zero]
  exact Function.notMem_support.1 fun h' ↦ hξ (h.support_succ_subset j h')

end Telescope

end TauCeti.BesovSpace
