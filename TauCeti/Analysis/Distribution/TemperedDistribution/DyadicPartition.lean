/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Partition
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Symbol
import TauCeti.Analysis.Distribution.SchwartzSpace.KernelMoment
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DilatedSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Frequency blocks of a smooth dyadic partition

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`) of a
finite-dimensional real inner product space, or more generally a smooth dyadic family
(`TauCeti.IsDyadicFamily`), whose pieces need not sum to `1`. The Fourier multipliers
`ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` cut a tempered distribution into frequency blocks. This file proves the facts on
which their use in function spaces rests, for every `1 ≤ p ≤ ∞`.

* The blocks of a dyadic family are bounded on `Lᵖ`, uniformly in `j` and `p`, because the
  convolution kernels `𝓕⁻ ψⱼ` have uniformly bounded `L¹` norms. In the same way, a Fourier
  multiplier `g(D)` of order `m` satisfies `‖g(D) ψⱼ(D) f‖_p ≤ C 2^{jm} ‖f‖_p`.
* The blocks are therefore bounded operators on `Lᵖ`. On `Lᵖ ∩ L²` they agree with the `L²` Fourier
  multipliers with symbols `ψⱼ`.
* The commutator of a block with multiplication by a Lipschitz function `f` gains one derivative:
  `‖ψⱼ(D) (f h) - f ψⱼ(D) h‖_p ≤ C 2^{-j} Lip(f) ‖h‖_p`, because the first moments of the kernels
  `𝓕⁻ ψⱼ` are `O(2^{-j})`. For a multiplier `g(D)` of order `m`, the commutator of `g(D) ψⱼ(D)` is
  of order `m - 1`.
* The blocks of a dyadic partition reconstruct every tempered distribution: `u = ∑ⱼ ψⱼ(D) u`,
  unconditionally in `𝓢'`.
* The blocks of a dyadic partition `ψ` control those of a dyadic family `ψ'`:
  `ψ'ⱼ(D) u = ∑ₖ ψ'ⱼ(D) ψₖ(D) u`, where only the indices `j - L ≤ k < j + L` contribute, so that
  `2^{js} ‖ψ'ⱼ(D) u‖_p` is at most a constant times `∑_{j - L ≤ k < j + L} 2^{ks} ‖ψₖ(D) u‖_p`.

The Littlewood–Paley blocks of a bump function (`TemperedDistribution.littlewoodPaleyBlock`) are the
case of `ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`.

## Main declarations

* `TauCeti.IsDyadicFamily.exists_integral_norm_fourierInv_smul_le` and
  `TauCeti.IsDyadicFamily.exists_integral_norm_fourierInv_le`: the `L¹` kernel bounds, for `ψⱼ g`
  with `g` a symbol of order `m`, and for `ψⱼ`.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le` and
  `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`: the corresponding `Lᵖ`
  bounds.
* `TauCeti.IsDyadicFamily.exists_integral_norm_mul_norm_fourierInv_smul_le`: the first moments of
  the kernels of `ψⱼ g`, with `g` a symbol of order `m`.
* `TauCeti.IsDyadicFamily.exists_eLpNorm_fourierMultiplierCLM_fourierMultiplierCLM_smul_sub_smul_le`
  and `TauCeti.IsDyadicFamily.exists_eLpNorm_fourierMultiplierCLM_smul_sub_smul_le`: the
  commutators of `g(D) ψⱼ(D)` and of `ψⱼ(D)` with a Lipschitz function.
* `TauCeti.IsDyadicFamily.blockLp`: the blocks as bounded operators on `Lᵖ`, with
  `TauCeti.IsDyadicFamily.exists_norm_blockLp_le`, their uniform bound,
  `TauCeti.IsDyadicFamily.blockLp_toLp`, their action on Schwartz functions,
  `TauCeti.IsDyadicFamily.blockLp_mem_closure_range_toLp`, their action on the `Lᵖ` closure of the
  Schwartz functions, and `TauCeti.IsDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM`, their
  agreement with the `L²` Fourier multipliers on `Lᵖ ∩ L²`. They are the case `σ = ψⱼ` of
  `SchwartzMap.fourierMultiplierLp`.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero`: distant blocks
  of two dyadic families annihilate each other.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_add_and_norm_le`: up to an `Lᵖ` function
  of norm `O(t ^ M)`, a block with spectrum in the ball of radius `R` has its spectrum in the
  smaller ball of radius `R / (1 + t)`, uniformly in the block.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_sum_range_eq`: the partial sums of a
  dyadic partition do not change the blocks of lower index.
* `TauCeti.IsDyadicPartition.hasSum_fourierMultiplierCLM`: every tempered distribution is the sum of
  its blocks.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of a dyadic family
  as finite sums over the blocks of a dyadic partition.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le`: the weighted
  comparison of the blocks of a dyadic family with those of a dyadic partition.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.97 (the commutator estimate).
-/

public section

open Distribution FourierTransform MeasureTheory Metric Module TemperedDistribution
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ ψ' : ℕ → E → ℝ}

namespace IsDyadicFamily

/-- The `j`-th piece of a dyadic family as a Schwartz function. -/
private noncomputable def toSchwartzMap (hψ : IsDyadicFamily ψ) (j : ℕ) : 𝓢(E, ℂ) :=
  (hψ.exists_schwartzMap_coe_eq j).choose

private theorem coe_toSchwartzMap (hψ : IsDyadicFamily ψ) (j : ℕ) :
    ⇑(hψ.toSchwartzMap j) = fun ξ ↦ (ψ j ξ : ℂ) :=
  (hψ.exists_schwartzMap_coe_eq j).choose_spec

variable [MeasurableSpace E] [BorelSpace E]

/-- **Kernels of symbols cut off by a dyadic family.** For every real `m` there is a constant `C`
such that, for every smooth `g` with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ dim E + 1`, and every `j`,

`∫ ‖𝓕⁻ (ψⱼ g) x‖ dx ≤ C W 2^{jm}`. -/
theorem exists_integral_norm_fourierInv_smul_le (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, ∀ {g : E → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∫ x, ‖𝓕⁻ (fun ξ ↦ ψ j ξ • g ξ) x‖ ≤ C * W * 2 ^ (m * j) := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) m
    (N := finrank ℝ E + 1) (by omega) (b := b) ha B
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  rw [mul_comm m, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact hC g W hg hgW (2 ^ j) (ψ j) (by positivity) (hψ.contDiff j) (hab j) fun k _ ↦ hB k j

/-- **The kernels of a dyadic family are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with `C`
independent of `j`. -/
theorem exists_integral_norm_fourierInv_le (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, ∀ j : ℕ, ∫ x, ‖𝓕⁻ (fun ξ ↦ (ψ j ξ : ℂ)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_smul_le 0
  refine ⟨C, fun j ↦ ?_⟩
  -- The constant function `1` is a symbol of order `0`.
  simpa using hC contDiff_const
    (fun i _ ↦ norm_iteratedFDeriv_const_le_mul_one_add_norm_sq_rpow (1 : ℂ) i) j

/-- **First moments of kernels of symbols cut off by a dyadic family.** For every real `m` there is
a constant `C` such that, for every smooth `g` with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ dim E + 2`, and every `j`,

`∫ ‖x‖ ‖𝓕⁻ (ψⱼ g) x‖ dx ≤ C W 2^{j(m - 1)}`. -/
theorem exists_integral_norm_mul_norm_fourierInv_smul_le (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, ∀ {g : E → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ finrank ℝ E + 2, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∫ x, ‖x‖ * ‖𝓕⁻ (fun ξ ↦ ψ j ξ • g ξ) x‖ ≤ C * W * 2 ^ ((m - 1) * j) := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨C, hC⟩ := exists_integral_norm_mul_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) m
    (N := finrank ℝ E + 1) (by omega) (b := b) ha B
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  rw [mul_comm (m - 1), Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact hC g W hg hgW (2 ^ j) (ψ j) (by positivity) (hψ.contDiff j) (hab j) fun k _ ↦ hB k j

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The composition `g(D) ψⱼ(D)` is the Fourier multiplier by the Schwartz function `ψⱼ g`. -/
private theorem exists_schwartzMap_fourierMultiplierCLM_eq (hψ : IsDyadicFamily ψ) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (j : ℕ) :
    ∃ σ : 𝓢(E, ℂ), (⇑σ = fun ξ ↦ ψ j ξ • g ξ) ∧ ∀ u : 𝓢'(E, F),
      fourierMultiplierCLM F g (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) =
        fourierMultiplierCLM F σ u := by
  obtain ⟨σ, hσ⟩ : ∃ σ : 𝓢(E, ℂ), ⇑σ = fun ξ ↦ ψ j ξ • g ξ :=
    ⟨((hψ.hasCompactSupport j).smul_right (f' := g)).toSchwartzMap ((hψ.contDiff j).smul hg.1),
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)⟩
  have hmul : (fun ξ ↦ (ψ j ξ : ℂ)) * g = fun ξ ↦ ψ j ξ • g ξ :=
    funext fun ξ ↦ by rw [Pi.mul_apply, Complex.real_smul]
  refine ⟨σ, hσ, fun u ↦ ?_⟩
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j) hg, hmul, hσ]

/-- **Fourier multipliers of order `m` on the blocks of a dyadic family.** For every real `m` there
is a constant `C ≥ 0` such that, for every `g` of temperate growth with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ dim E + 1`, every
`1 ≤ p ≤ ∞`, every `j` and every `f ∈ Lᵖ`, the distribution `g(D) ψⱼ(D) f` is an `Lᵖ` function `h`
with `‖h‖_p ≤ C W 2^{jm} ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F]
    (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F))) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_smul_le m
  refine ⟨max C 0, le_max_right _ _, fun {g W} hg hgW {p} _ j f ↦ ?_⟩
  have hW : 0 ≤ W := nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgW 0 (Nat.zero_le _))
  obtain ⟨σ, hσ, hσD⟩ := hψ.exists_schwartzMap_fourierMultiplierCLM_eq (F := F) hg j
  obtain ⟨h, hh, hhf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  refine ⟨h, (hσD _).trans hh, hhf.trans ?_⟩
  rw [hσ]
  gcongr
  exact (hC hg.1 hgW j).trans (by gcongr; exact le_max_left _ _)

/-- **The blocks of a dyadic family are bounded on `Lᵖ`**, uniformly in `j` and `1 ≤ p ≤ ∞`:
for `f ∈ Lᵖ` the block `ψⱼ(D) f` is an `Lᵖ` function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F] (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le (hψ.toSchwartzMap j) f
  rw [coe_toSchwartzMap] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

/-- **The commutator of a multiplier of order `m` on the blocks of a dyadic family with a Lipschitz
function is of order `m - 1`.** For every real `m` there is a constant `C` with the following
property. Let `g` be of temperate growth with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` for `i ≤ dim E + 2`, let `f : E → ℂ` be
`K`-Lipschitz, and let `h ∈ Lᵖ` be such that `f • h` is in `Lᵠ`, represented by `fh`. If `u ∈ Lʳ`
and `w ∈ Lˢ` are the functions `g(D) ψⱼ(D) h` and `g(D) ψⱼ(D) (f • h)`, with all exponents in
`[1, ∞]`, then `‖w - f • u‖_p ≤ C W 2^{j(m - 1)} K ‖h‖_p`. -/
theorem exists_eLpNorm_fourierMultiplierCLM_fourierMultiplierCLM_smul_sub_smul_le [CompleteSpace F]
    (hψ : IsDyadicFamily ψ) (m : ℝ) :
    ∃ C : ℝ, ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 2, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p q r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)] (j : ℕ)
        {f : E → ℂ} {K : ℝ≥0}, LipschitzWith K f →
      ∀ (h : Lp F p (volume : Measure E)) (fh : Lp F q (volume : Measure E))
        (u : Lp F r (volume : Measure E)) (w : Lp F s (volume : Measure E)),
        fh =ᵐ[volume] (fun x ↦ f x • h x) →
        fourierMultiplierCLM F g
          (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (h : 𝓢'(E, F))) = u →
        fourierMultiplierCLM F g
          (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (fh : 𝓢'(E, F))) = w →
        eLpNorm (fun x ↦ w x - f x • u x) p volume ≤
          ENNReal.ofReal (C * W * 2 ^ ((m - 1) * j)) * K * eLpNorm h p volume := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_mul_norm_fourierInv_smul_le m
  refine ⟨C, fun {g W} hg hgW {p q r s} _ _ _ _ j f K hf h fh u w hfh hu hw ↦ ?_⟩
  obtain ⟨σ, hσ, hσD⟩ := hψ.exists_schwartzMap_fourierMultiplierCLM_eq (F := F) hg j
  rw [hσD] at hu hw
  refine (TemperedDistribution.eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq hf hfh hu hw).trans ?_
  rw [hσ, mul_comm (K : ℝ≥0∞)]
  gcongr
  exact hC hg.1 hgW j

/-- **The commutator of a block of a dyadic family with a Lipschitz function gains one
derivative.** There is a constant `C` with the following property. Let `f : E → ℂ` be
`K`-Lipschitz, and let `h ∈ Lᵖ` be such that `f • h` is in `Lᵠ`, represented by `fh`. If `u ∈ Lʳ`
and `w ∈ Lˢ` are the functions `ψⱼ(D) h` and `ψⱼ(D) (f • h)` (for instance with `r = p` and `s = q`,
by `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`), then

`‖ψⱼ(D) (f • h) - f • ψⱼ(D) h‖_p ≤ C 2^{-j} K ‖h‖_p`.

Only the Lipschitz constant of `f` enters, so `f` may be unbounded. -/
theorem exists_eLpNorm_fourierMultiplierCLM_smul_sub_smul_le [CompleteSpace F]
    (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ≥0, ∀ {p q r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
      (j : ℕ) {f : E → ℂ} {K : ℝ≥0}, LipschitzWith K f →
      ∀ (h : Lp F p (volume : Measure E)) (fh : Lp F q (volume : Measure E))
        (u : Lp F r (volume : Measure E)) (w : Lp F s (volume : Measure E)),
        fh =ᵐ[volume] (fun x ↦ f x • h x) →
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (h : 𝓢'(E, F)) = u →
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (fh : 𝓢'(E, F)) = w →
        eLpNorm (fun x ↦ w x - f x • u x) p volume ≤
          C * (2 ^ j)⁻¹ * K * eLpNorm h p volume := by
  obtain ⟨C, hC⟩ :=
    hψ.exists_eLpNorm_fourierMultiplierCLM_fourierMultiplierCLM_smul_sub_smul_le (F := F) 0
  refine ⟨C.toNNReal, fun j f K hf h fh u w hfh hu hw ↦ ?_⟩
  refine (hC (g := fun _ ↦ 1) (.const 1)
    (fun i _ ↦ norm_iteratedFDeriv_const_le_mul_one_add_norm_sq_rpow (1 : ℂ) i) j hf h fh u w hfh
    (by simpa using hu) (by simpa using hw)).trans_eq ?_
  have h2 : (2 : ℝ) ^ (((0 : ℝ) - 1) * j) = (2 ^ j)⁻¹ := by
    rw [zero_sub, neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [norm_one, mul_one, h2, ENNReal.ofReal_mul' (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofNNReal_toNNReal]

variable (F) in
/-- The blocks of a dyadic family on `Lᵖ`, `1 ≤ p ≤ ∞`: the bounded operator `f ↦ ψⱼ(D) f` on
`Lᵖ(E, F)`. It is `SchwartzMap.fourierMultiplierLp` for the symbol `ψⱼ`. -/
noncomputable def blockLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : ℕ) : Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  (hψ.toSchwartzMap j).fourierMultiplierLp F p

/-- The tempered distribution of `hψ.blockLp F p j f` is `ψⱼ(D) f`. -/
@[simp]
theorem toTemperedDistribution_blockLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)) :
    (hψ.blockLp F p j f : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) := by
  rw [blockLp, SchwartzMap.toTemperedDistribution_fourierMultiplierLp, coe_toSchwartzMap]

/-- The block `hψ.blockLp F p j f` is the `Lᵖ` function that represents `ψⱼ(D) f`. -/
theorem blockLp_eq_iff [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {j : ℕ}
    {f g : Lp F p (volume : Measure E)} : hψ.blockLp F p j f = g ↔
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g := by
  rw [blockLp, SchwartzMap.fourierMultiplierLp_eq_iff, coe_toSchwartzMap]

variable (F) in
/-- The blocks of a dyadic family are bounded operators on `Lᵖ`, uniformly in `j` and
`1 ≤ p ≤ ∞`. -/
theorem exists_norm_blockLp_le [CompleteSpace F] (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), ‖hψ.blockLp F p j‖ ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  have h (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) : ‖hψ.blockLp F p j‖ ≤ C :=
    (SchwartzMap.norm_fourierMultiplierLp_le F p _).trans (by rw [coe_toSchwartzMap]; exact hC j)
  exact ⟨C, (norm_nonneg _).trans (h 1 0), h⟩

/-- On Schwartz functions, the block `ψⱼ(D)` on `Lᵖ` is the Fourier multiplier with symbol `ψⱼ` on
Schwartz space. -/
@[simp]
theorem blockLp_toLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    (g : 𝓢(E, F)) : hψ.blockLp F p j (g.toLp p) =
      (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) g).toLp p := by
  rw [blockLp, SchwartzMap.fourierMultiplierLp_toLp, coe_toSchwartzMap]

/-- **The blocks of a dyadic family preserve the `Lᵖ` closure of the Schwartz functions.** -/
theorem blockLp_mem_closure_range_toLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℕ) {f : Lp F p (volume : Measure E)}
    (hf : f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p)) :
    hψ.blockLp F p j f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p) :=
  SchwartzMap.fourierMultiplierLp_mem_closure_range_toLp _ hf

/-- **The `Lᵖ` and the `L²` blocks of a dyadic family agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are almost
everywhere equal, then the block `ψⱼ(D) f` in `Lᵖ` is almost everywhere equal to the `L²` Fourier
multiplier with symbol `ψⱼ` applied to `f'`. The symbol enters as any element of `L^∞` almost
everywhere equal to `ψⱼ`. -/
theorem blockLp_ae_eq_fourierMultiplierCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ))
    {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)} (hf : f =ᵐ[volume] f') :
    hψ.blockLp H p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' :=
  SchwartzMap.fourierMultiplierLp_ae_eq_fourierMultiplierCLM
    (by rwa [coe_toSchwartzMap]) hf

/-- **Distant blocks of two dyadic families annihilate each other:** there is `L` with
`ψ'ₖ(D) ψⱼ(D) u = 0` for every tempered distribution `u` when `|j - k| ≥ L`. -/
theorem exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (hψ : IsDyadicFamily ψ)
    (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ j k : ℕ, k + L ≤ j ∨ j + L ≤ k → ∀ u : 𝓢'(E, F),
      fourierMultiplierCLM F (fun ξ ↦ (ψ' k ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) = 0 := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'
  refine ⟨L, fun j k hjk u ↦ ?_⟩
  have h0 : (fun ξ ↦ (ψ j ξ : ℂ)) * (fun ξ ↦ (ψ' k ξ : ℂ)) = fun _ ↦ 0 :=
    funext fun ξ ↦ by rw [Pi.mul_apply, ← Complex.ofReal_mul, hL j k hjk.symm, Complex.ofReal_zero]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j)
    (hψ'.hasTemperateGrowth_ofReal k), h0, fourierMultiplierCLM_const, zero_smul, zero_apply]

/-- **The blocks of a dyadic family near the edge of their spectrum.** Let `M` be a natural number.
There is `C ≥ 0`, depending only on `ψ` and `M`, with the following property. Let `1 ≤ p ≤ ∞`,
`f ∈ Lᵖ` and `0 < t ≤ 1 / 2`, and let `ψⱼ` vanish outside the closed ball of radius `R`. Then the
block `ψⱼ(D) f` is a sum `g + h` of two `Lᵖ` functions, where `‖g‖_p ≤ C t ^ M ‖f‖_p` and the
Fourier transform of `h` vanishes outside the smaller closed ball of radius `R / (1 + t)`. -/
theorem exists_fourierMultiplierCLM_eq_add_and_norm_le [CompleteSpace F] (hψ : IsDyadicFamily ψ)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {R : ℝ},
      (∀ ξ, ψ j ξ ≠ 0 → ‖ξ‖ ≤ R) → ∀ (f : Lp F p (volume : Measure E)) (t : ℝ), 0 < t →
      t ≤ 1 / 2 → ∃ g h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) =
          ((g + h : Lp F p (volume : Measure E)) : 𝓢'(E, F)) ∧
        ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
        IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (R / (1 + t)))ᶜ := by
  obtain ⟨C, s, hC, hsplit⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_dilate_eq_add_and_norm_le (E := E) (F := F) M
  obtain ⟨B, hB, hBs⟩ := hψ.exists_sup_seminorm_dilate_le s
  refine ⟨C * B, by positivity, fun {p} _ j {R} hR f t ht ht' ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2p : (0 : ℝ) < 2 ^ j := by positivity
  -- Split the rescaled piece `ψⱼ (2^j ·)`, whose Schwartz seminorms are bounded in `j`.
  obtain ⟨g, h, hgh, hg, hh⟩ := hsplit (σ.dilate h2) (R := R / 2 ^ j) (fun ξ hξ ↦ by
    rw [Function.mem_support, SchwartzMap.dilate_apply, hσ, Complex.ofReal_ne_zero] at hξ
    have := hR _ hξ
    rw [norm_smul, Real.norm_of_nonneg h2p.le] at this
    exact mem_closedBall_zero_iff.2 ((le_div_iff₀' h2p).2 this)) h2p f t ht ht'
  refine ⟨g, h, ?_, hg.trans ?_, ?_⟩
  · have hsym : (fun ξ ↦ (ψ j ξ : ℂ)) = ⇑((σ.dilate h2).dilate (inv_ne_zero h2p.ne')) := by
      ext ξ
      simp [h2, hσ]
    rw [hsym, hgh]
  · gcongr
    exact hBs j σ hσ
  · rwa [show (2 : ℝ) ^ j * (R / 2 ^ j / (1 + t)) = R / (1 + t) by field_simp] at hh

end IsDyadicFamily

namespace IsDyadicPartition

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Reconstruction from the blocks of a dyadic partition.** Every tempered distribution `u` is the
unconditional sum in `𝓢'(E, F)` of its blocks: `u = ∑ⱼ ψⱼ(D) u`. -/
theorem hasSum_fourierMultiplierCLM (hψ : IsDyadicPartition ψ) (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) u) u := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  have h := ((hψ.hasSum_smulLeftCLM (𝓕⁻ f)).map (fourierCLM ℂ 𝓢(E, ℂ))
    (fourierCLM ℂ 𝓢(E, ℂ)).continuous).map u (map_continuous u)
  rw [fourierCLM_apply, fourier_fourierInv_eq] at h
  refine h.congr fun t ↦ ?_
  simp [_root_.sum_apply, fourierMultiplierCLM_apply_apply, ← SchwartzMap.smulLeftCLM_ofReal ℂ
    (hψ.hasTemperateGrowth _)]

/-- **The partial sums of a dyadic partition absorb the blocks of low index.** Let `ψ'` be a dyadic
partition and `ψ` a dyadic family. There is `L` such that, for `k + L ≤ n`, the block `ψₖ(D) u` is
unchanged if `u` is replaced by the partial sum `∑_{i < n} ψ'ᵢ(D) u`, and is equal to its own
partial sum `∑_{i < n} ψ'ᵢ(D) ψₖ(D) u`. -/
theorem exists_fourierMultiplierCLM_sum_range_eq (hψ' : IsDyadicPartition ψ')
    (hψ : IsDyadicFamily ψ) :
    ∃ L : ℕ, ∀ k n : ℕ, k + L ≤ n → ∀ u : 𝓢'(E, F),
      fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ))
        (∑ i ∈ Finset.range n, fourierMultiplierCLM F (fun ξ ↦ (ψ' i ξ : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u ∧
      ∑ i ∈ Finset.range n, fourierMultiplierCLM F (fun ξ ↦ (ψ' i ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u := by
  obtain ⟨L, hL⟩ :=
    hψ.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero (F := F) hψ'.toIsDyadicFamily
  -- The partial sum absorbs the block `ψₖ(D) u`; the first equality follows by commuting.
  have habs (k n : ℕ) (hkn : k + L ≤ n) (u : 𝓢'(E, F)) :
      ∑ i ∈ Finset.range n, fourierMultiplierCLM F (fun ξ ↦ (ψ' i ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) =
        fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u := by
    refine (hasSum_sum_of_ne_finset_zero fun i hi ↦ hL k i ?_ u).unique
      (hψ'.hasSum_fourierMultiplierCLM _)
    rw [Finset.mem_range] at hi
    omega
  refine ⟨L, fun k n hkn u ↦ ⟨?_, habs k n hkn u⟩⟩
  rw [map_sum, ← habs k n hkn u]
  exact Finset.sum_congr rfl fun i _ ↦ fourierMultiplierCLM_fourierMultiplierCLM_comm _ _ u

/-- **The blocks of a dyadic partition and of a dyadic family interact only at nearby indices:**
there is `L` with `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every `j` and every tempered
distribution `u`. -/
theorem exists_fourierMultiplierCLM_eq_sum_Ico (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  exact ⟨L, fun j u ↦ fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul
    (fun k _ ↦ hψ.hasTemperateGrowth_ofReal k) (fun ξ ↦ by exact_mod_cast hL j ξ) u⟩

/-- **The blocks of a dyadic partition control those of a dyadic family.** If the blocks `ψₖ(D) u`
of a tempered distribution for a dyadic partition are `Lᵖ` functions `fₖ`, then the blocks
`ψ'ⱼ(D) u` for any dyadic family, such as another partition, are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{j - L ≤ k < j + L} 2^{ks} ‖fₖ‖_p`. The constants `K` and `L` do not depend
on `p` or `u`. -/
theorem exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le [CompleteSpace F]
    (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicFamily ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℕ → Lp F p (volume : Measure E)),
      (∀ k, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u = f k) →
      ∃ f' : ℕ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f' j) ∧
        ∀ j : ℕ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ k ∈ Finset.Ico (j - L) (j + L), 2 ^ (s * k) * ‖f k‖ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_eq_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := hψ'.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC (p := p) j (f k)
  refine ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), g j k, fun j ↦ ?_, fun j ↦
    two_rpow_mul_norm_sum_Ico_le s (hgC j) j L⟩
  rw [hL j u, Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hg j k]

end IsDyadicPartition

end TauCeti
