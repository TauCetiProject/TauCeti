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
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Lp.Shift
import TauCeti.Analysis.SpecialFunctions.Pow.Real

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

* `TauCeti.BesovSpace.dyadicBlock`: the block `ψⱼ(D) : B^s_{p,q} → Lᵖ`, with
  `TauCeti.BesovSpace.weightedDyadicBlocks_apply` relating it to the weighted blocks.
* `TauCeti.BesovSpace.dyadicLowPass`: the low-frequency cut-off `∑_{k < m} ψₖ(D) : B^s_{p,q} → Lᵖ`.
* `TauCeti.BesovSpace.coe_dyadicLowPass_succ`: for the partition of a cutoff function `χ`, the
  cut-off of index `m + 1` is `χ (2^{-m} D)`.
* `TauCeti.BesovSpace.isVanishingOn_fourier_dyadicBlock`,
  `TauCeti.BesovSpace.isVanishingOn_fourier_dyadicBlock_closedBall` and
  `TauCeti.BesovSpace.isVanishingOn_fourier_dyadicBlock_succ`: the spectra of the blocks lie in the
  closed supports of the pieces, so in dyadic balls, and in dyadic annuli for the partition of a
  cutoff function.
* `TauCeti.BesovSpace.exists_coe_dyadicLowPass_eq_sum` and
  `TauCeti.BesovSpace.eventually_lowPass_eq_dyadicLowPass`: the cut-offs of a dyadic family and
  those of the bump function `φ` absorb each other.
* `TauCeti.BesovSpace.exists_toDistr_eq_dyadicLowPass_and_norm_sub_le` and
  `TauCeti.BesovSpace.exists_toDistr_eq_dyadicLowPass_and_tendsto`: the low-frequency cut-offs
  `∑_{k < m} ψₖ(D) u` of a dyadic partition converge to `u` in every space `B^{s'}_{p,q'}` below
  the regularity of `u`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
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

/-- The `j`-th entry of `TauCeti.BesovSpace.weightedDyadicBlocks` is the block `ψⱼ(D) u` weighted
by `2^{js}`. -/
theorem weightedDyadicBlocks_apply (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q) (j : ℕ) :
    weightedDyadicBlocks hψ u j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • dyadicBlock hψ j u := by
  have h : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  simp [dyadicBlock, smul_inv_smul₀ h]

/-- Elements of two Besov spaces with the same tempered distribution have the same blocks. -/
theorem dyadicBlock_eq_of_toDistr_eq (hψ : IsDyadicFamily ψ) {φ' : ContDiffBump (0 : E)} {s' : ℝ}
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] {u : BesovSpace F φ s p q} {v : BesovSpace F φ' s' p q'}
    (h : u.toDistr = v.toDistr) (j : ℕ) : dyadicBlock hψ j u = dyadicBlock hψ j v :=
  Lp.toTemperedDistribution_injective <| (coe_dyadicBlock hψ j u).trans <|
    h ▸ (coe_dyadicBlock hψ j v).symm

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

/-- The `Lᵖ` function `TauCeti.BesovSpace.dyadicLowPass hψ m u` is `∑_{k < m} ψₖ(D) u`. -/
@[simp]
theorem coe_dyadicLowPass (hψ : IsDyadicFamily ψ) (m : ℕ) (u : BesovSpace F φ s p q) :
    (dyadicLowPass hψ m u : 𝓢'(E, F)) =
      ∑ k ∈ Finset.range m, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u.toDistr := by
  simp [dyadicLowPass_apply, Lp.toTemperedDistribution_sum]

/-- Elements of two Besov spaces with the same tempered distribution have the same low-frequency
cut-offs. -/
theorem dyadicLowPass_eq_of_toDistr_eq (hψ : IsDyadicFamily ψ) {φ' : ContDiffBump (0 : E)} {s' : ℝ}
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] {u : BesovSpace F φ s p q} {v : BesovSpace F φ' s' p q'}
    (h : u.toDistr = v.toDistr) (m : ℕ) : dyadicLowPass hψ m u = dyadicLowPass hψ m v := by
  simp only [dyadicLowPass_apply, dyadicBlock_eq_of_toDistr_eq hψ h]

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

/-- The Fourier transform of `ψⱼ(D) u` vanishes outside the closed support of `ψⱼ`. -/
theorem isVanishingOn_fourier_dyadicBlock (hψ : IsDyadicFamily ψ) (u : BesovSpace F φ s p q)
    (j : ℕ) :
    IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, F)) : 𝓢'(E, F)) (tsupport (ψ j))ᶜ := by
  rw [coe_dyadicBlock]
  exact isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ by
    rw [image_eq_zero_of_notMem_tsupport hξ, Complex.ofReal_zero]) _

/-- **The spectra of the blocks lie in dyadic balls.** If the pieces `ψⱼ` of a smooth dyadic family
are supported in the balls of radius `2^j b`, then the Fourier transform of `ψⱼ(D) u` vanishes
outside the ball of radius `2^j b`. Such a `b` exists for every smooth dyadic family, by
`TauCeti.IsDyadicFamily.exists_norm_le_and_le_one_add_norm`. -/
theorem isVanishingOn_fourier_dyadicBlock_closedBall (hψ : IsDyadicFamily ψ) {b : ℝ}
    (hb : ∀ (j : ℕ) (ξ : E), ψ j ξ ≠ 0 → ‖ξ‖ ≤ 2 ^ j * b) (u : BesovSpace F φ s p q) (j : ℕ) :
    IsVanishingOn (𝓕 (dyadicBlock hψ j u : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ :=
  (isVanishingOn_fourier_dyadicBlock hψ u j).mono <| Set.compl_subset_compl.2 <|
    closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hb j ξ hξ)) isClosed_closedBall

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

/-! ### Comparison with the cut-offs of the bump function, and convergence -/

/-- **The cut-offs of a dyadic family only see the low frequencies.** There is `L`, depending only
on `ψ` and `φ`, such that for `m ≤ j` the cut-off `∑_{i < m} ψᵢ(D) u` is unchanged if `u` is
replaced by its cut-off `S_{j+L} u` for the bump function `φ`. -/
theorem exists_coe_dyadicLowPass_eq_sum (hψ : IsDyadicFamily ψ) (φ : ContDiffBump (0 : E)) :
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

/-- **The cut-offs of the bump function absorb those of a dyadic family.** If `y` is an element of a
Besov space whose tempered distribution is the cut-off `∑_{k < m} ψₖ(D) u`, then its cut-offs
`S_n y` for the bump function `φ` are equal to that cut-off for all large `n`. -/
theorem eventually_lowPass_eq_dyadicLowPass (hψ : IsDyadicFamily ψ)
    {φ : ContDiffBump (0 : E)} {s s' : ℝ} {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) (m : ℕ) {y : BesovSpace F φ s' p q'}
    (hy : y.toDistr = (dyadicLowPass hψ m u : 𝓢'(E, F))) :
    ∀ᶠ n in atTop, y.lowPass n = dyadicLowPass hψ m u := by
  obtain ⟨L, hL⟩ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
    |>.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ
  filter_upwards [eventually_ge_atTop (m + L)] with n hn
  refine Lp.toTemperedDistribution_injective <|
    ((y.coe_lowPass n).trans ?_).trans (coe_dyadicLowPass hψ m u).symm
  rw [hy, coe_dyadicLowPass, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simpa only [littlewoodPaleyLowPass_apply, littlewoodPaleyBlock_apply] using
    (hL k n (by omega) u.toDistr).2

/-- For `s' < s`, the weighted blocks `2^{s' j} ‖ψⱼ(D) u‖` of index `j ≥ m` of `u ∈ B^s_{p,q}` are
dominated by an `ℓ^{q'}` sequence of norm at most `K (1 - ρ)⁻¹ ρ^m ‖u‖`, where `ρ = 2^{s' - s}`:
the geometric sequence `ρ^j K ‖u‖` from the index `m` on. -/
private theorem exists_lp_two_rpow_mul_norm_dyadicBlock_le (hψ : IsDyadicFamily ψ)
    (φ : ContDiffBump (0 : E)) {s s' : ℝ} (hs : s' < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
      (u : BesovSpace F φ s p q) (m : ℕ), ∃ c : lp (fun _ : ℕ ↦ ℝ) q',
        (∀ j : ℕ, 2 ^ (s' * j) * ‖if j < m then 0 else dyadicBlock hψ j u‖ ≤ c j) ∧
        ‖c‖ ≤ K * (1 - 2 ^ (s' - s))⁻¹ * (2 ^ (s' - s)) ^ m * ‖u‖ := by
  obtain ⟨K, hK, hKu⟩ := exists_norm_weightedDyadicBlocks_le (F := F) hψ φ s
  refine ⟨K, hK, fun {p q q'} _ _ _ u m ↦ ?_⟩
  set ρ : ℝ := 2 ^ (s' - s)
  have _ : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- The geometric sequence `ρ^m K ‖u‖ ρ^i`, moved `m` places to the right.
  let g : lp (fun _ : ℕ ↦ ℝ) q' := ⟨fun i ↦ ρ ^ m * (K * ‖u‖) * ρ ^ i,
    Memℓp.of_norm_le_geometric hρ1 (fun _ ↦ (Real.norm_of_nonneg (by positivity)).le)
      (zero_lt_one.trans_le Fact.out).ne'⟩
  have hg_apply (i : ℕ) : g i = ρ ^ m * (K * ‖u‖) * ρ ^ i := rfl
  refine ⟨(lp.rightShift ℝ ℝ q' ^ m) g, fun j ↦ ?_, ?_⟩
  · split_ifs with hj
    · rw [norm_zero, mul_zero, lp.rightShift_pow_apply_of_lt ℝ ℝ q' hj]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hj)
    have h1 : 2 ^ (s * (i + m : ℕ)) * ‖dyadicBlock hψ (i + m) u‖ ≤ K * ‖u‖ := by
      rw [← norm_weightedDyadicBlocks_apply]
      exact (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ _).trans (hKu u)
    rw [lp.rightShift_pow_apply_add, hg_apply]
    calc 2 ^ (s' * (i + m : ℕ)) * ‖dyadicBlock hψ (i + m) u‖
        = ρ ^ (i + m) * (2 ^ (s * (i + m : ℕ)) * ‖dyadicBlock hψ (i + m) u‖) := by
          rw [← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s (i + m), mul_assoc]
      _ ≤ ρ ^ (i + m) * (K * ‖u‖) := by gcongr
      _ = ρ ^ m * (K * ‖u‖) * ρ ^ i := by ring
  · rw [lp.norm_rightShift_pow_apply]
    exact (lp.norm_le_of_norm_le_geometric hρ1 fun i ↦ by
        rw [hg_apply]
        exact (Real.norm_of_nonneg (by positivity)).le).trans_eq (by ring)

/-- **The low-frequency cut-offs of a dyadic partition converge in the Besov scale.** Let `ψ` be a
smooth dyadic partition and `s' < s`. There is `C ≥ 0`, depending only on `ψ`, `φ`, `s` and `s'`,
such that, for `u ∈ B^s_{p,q}` and every fine index `q'`, the cut-off `∑_{k < m} ψₖ(D) u` is an
element of `B^{s'}_{p,q'}` at distance at most `C 2^{-(s - s') m} ‖u‖` from `u`. -/
theorem exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (hψ : IsDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) {s s' : ℝ} (hs : s' < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
      (u : BesovSpace F φ s p q) (m : ℕ), ∃ y : BesovSpace F φ s' p q',
        y.toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F)) ∧
        ‖y - inclusionOfLT F φ p q q' hs u‖ ≤ C * (2 ^ (s' - s)) ^ m * ‖u‖ := by
  obtain ⟨L, hL⟩ := hψ.toIsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero
    (F := F) φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily
  obtain ⟨C, hC, hsum⟩ :=
    exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ s' L
  obtain ⟨K, hK, hKc⟩ :=
    exists_lp_two_rpow_mul_norm_dyadicBlock_le (F := F) hψ.toIsDyadicFamily φ hs
  have _ : 0 ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ := inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).le)
  refine ⟨C * (K * (1 - 2 ^ (s' - s))⁻¹), by positivity, fun {p q q'} _ _ _ u m ↦ ?_⟩
  -- The blocks of index at least `m` add up to `u - ∑_{k < m} ψₖ(D) u`, and are small in `B^{s'}`.
  obtain ⟨c, hc, hcn⟩ := hKc (q' := q') u m
  obtain ⟨v, hv, hvn⟩ := hsum (q := q')
    (fun j ↦ if j < m then 0 else dyadicBlock hψ.toIsDyadicFamily j u) c (fun j k hjk ↦ by
      split_ifs with hj
      · simp
      · rw [coe_dyadicBlock, littlewoodPaleyBlock_apply]
        exact hL j k hjk _) hc
  refine ⟨inclusionOfLT F φ p q q' hs u - v, ?_, ?_⟩
  · have h1 := (hψ.hasSum_fourierMultiplierCLM u.toDistr).sub hv
    rw [toDistr_sub, toDistr_inclusionOfLT, coe_dyadicLowPass]
    rw [h1.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ ?_)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Finset.mem_range.1 hj), Lp.toTemperedDistribution_zero, sub_zero]
    · rw [ite_eq_right (fun h ↦ hj (Finset.mem_range.2 h)), coe_dyadicBlock, sub_self]
  · rw [sub_sub_cancel_left, norm_neg]
    exact hvn.trans ((mul_le_mul_of_nonneg_left hcn hC).trans_eq (by ring))

/-- **Convergence of the low-frequency cut-offs of a dyadic partition.** For `s' < s`,
`u ∈ B^s_{p,q}` and every fine index `q'`, the cut-offs `∑_{k < m} ψₖ(D) u` of a smooth dyadic
partition `ψ` are elements of `B^{s'}_{p,q'}` that converge to `u` in norm. -/
theorem exists_toDistr_eq_dyadicLowPass_and_tendsto (hψ : IsDyadicPartition ψ)
    {s s' : ℝ} (hs : s' < s) {q' : ℝ≥0∞} [Fact (1 ≤ q')] (u : BesovSpace F φ s p q) :
    ∃ y : ℕ → BesovSpace F φ s' p q',
      (∀ m, (y m).toDistr = (dyadicLowPass hψ.toIsDyadicFamily m u : 𝓢'(E, F))) ∧
      Tendsto y atTop (𝓝 (inclusionOfLT F φ p q q' hs u)) := by
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_dyadicLowPass_and_norm_sub_le (F := F) hψ φ hs
  choose y hy hyn using hC (q' := q') u
  refine ⟨y, hy, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hyn ?_⟩
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : s' - s < 0))).const_mul
      C).mul_const ‖u‖

end TauCeti.BesovSpace
