/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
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
* `TauCeti.IsDyadicFamily.blockLp`: the blocks as bounded operators on `Lᵖ`, with
  `TauCeti.IsDyadicFamily.exists_norm_blockLp_le`, their uniform bound, and
  `TauCeti.IsDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM`, their agreement with the `L²` Fourier
  multipliers on `Lᵖ ∩ L²`.
* `TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_zero`: distant blocks
  of two dyadic families annihilate each other.
* `TauCeti.IsDyadicPartition.hasSum_fourierMultiplierCLM`: every tempered distribution is the sum of
  its blocks.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of a dyadic family
  as finite sums over the blocks of a dyadic partition.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le`: the weighted
  comparison of the blocks of a dyadic family with those of a dyadic partition.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

open FourierTransform MeasureTheory Module TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ ψ' : ℕ → E → ℝ}

namespace IsDyadicFamily

/-- Each piece of a dyadic family is a Schwartz function. -/
private theorem exists_schwartzMap_coe_eq (hψ : IsDyadicFamily ψ) (j : ℕ) :
    ∃ σ : 𝓢(E, ℂ), ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) :=
  ⟨((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j)),
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)⟩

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
  have h1 (i : ℕ) (ξ : E) :
      ‖iteratedFDeriv ℝ i (fun _ : E ↦ (1 : ℂ)) ξ‖ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_succ_const]
      simpa using by positivity
  simpa using hC contDiff_const (fun i _ ↦ h1 i) j

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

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
  -- The composition is the Fourier multiplier by the Schwartz function `ψⱼ g`.
  set σ : 𝓢(E, ℂ) := ((hψ.hasCompactSupport j).smul_right (f' := g)).toSchwartzMap
    ((hψ.contDiff j).smul hg.1)
  have hσ : ⇑σ = fun ξ ↦ ψ j ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨h, hh, hhf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  have hmul : (fun ξ ↦ (ψ j ξ : ℂ)) * g = fun ξ ↦ ψ j ξ • g ξ :=
    funext fun ξ ↦ by rw [Pi.mul_apply, Complex.real_smul]
  refine ⟨h, ?_, hhf.trans ?_⟩
  · rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hψ.hasTemperateGrowth_ofReal j) hg, hmul,
      ← hh, hσ]
  · rw [hσ]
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
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  obtain ⟨g, hg, hgf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

variable (F) in
/-- The blocks of a dyadic family on `Lᵖ`, `1 ≤ p ≤ ∞`: the bounded operator `f ↦ ψⱼ(D) f` on
`Lᵖ(E, F)`. -/
noncomputable def blockLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : ℕ) : Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  let hC := (hψ.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)).choose_spec
  let i : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap
  let B : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (fourierMultiplierCLM F fun ξ ↦ (ψ j ξ : ℂ)).toLinearMap ∘ₗ i
  have hmem : ∀ u, B u ∈ LinearMap.range i :=
    fun u ↦ let ⟨g, hg, _⟩ := hC j u; ⟨g, hg.symm⟩
  let T₀ := LinearMap.codRestrictOfInjective B i Lp.toTemperedDistribution_injective hmem
  T₀.mkContinuous (hψ.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)).choose fun u ↦ by
    obtain ⟨g, hg, hgn⟩ := hC j u
    have hT₀ : (T₀ u : 𝓢'(E, F)) = fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (u : 𝓢'(E, F)) :=
      LinearMap.codRestrictOfInjective_comp_apply B i Lp.toTemperedDistribution_injective hmem u
    have hug : T₀ u = g := Lp.toTemperedDistribution_injective (hT₀.trans hg)
    simpa only [hug] using hgn

/-- The tempered distribution of `hψ.blockLp F p j f` is `ψⱼ(D) f`. -/
@[simp]
theorem toTemperedDistribution_blockLp [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)) :
    (hψ.blockLp F p j f : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) := by
  dsimp only [blockLp]
  exact LinearMap.codRestrictOfInjective_comp_apply _
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap Lp.toTemperedDistribution_injective _ f

/-- The block `hψ.blockLp F p j f` is the `Lᵖ` function that represents `ψⱼ(D) f`. -/
theorem blockLp_eq_iff [CompleteSpace F] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {j : ℕ}
    {f g : Lp F p (volume : Measure E)} : hψ.blockLp F p j f = g ↔
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g := by
  rw [← toTemperedDistribution_blockLp, Lp.toTemperedDistribution_injective.eq_iff]

variable (F) in
/-- The blocks of a dyadic family are bounded operators on `Lᵖ`, uniformly in `j` and
`1 ≤ p ≤ ∞`. -/
theorem exists_norm_blockLp_le [CompleteSpace F] (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), ‖hψ.blockLp F p j‖ ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0, le_max_right _ _, fun p _ j ↦
    ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun f ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := hC j f
  rw [hψ.blockLp_eq_iff.2 hg]
  exact hgf.trans (by gcongr; exact le_max_left _ _)

/-- **The `Lᵖ` and the `L²` blocks of a dyadic family agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are almost
everywhere equal, then the block `ψⱼ(D) f` in `Lᵖ` is almost everywhere equal to the `L²` Fourier
multiplier with symbol `ψⱼ` applied to `f'`. The symbol enters as any element of `L^∞` almost
everywhere equal to `ψⱼ`. -/
theorem blockLp_ae_eq_fourierMultiplierCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hψ : IsDyadicFamily ψ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ))
    {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)} (hf : f =ᵐ[volume] f') :
    hψ.blockLp H p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' := by
  have hψj : MemLp (fun ξ ↦ (ψ j ξ : ℂ)) ∞ volume := (memLp_congr_ae hm).1 (Lp.memLp m)
  have hm' : m = hψj.toLp _ := Lp.ext (hm.trans hψj.coeFn_toLp.symm)
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
  rw [toTemperedDistribution_blockLp, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f' (hψ.hasTemperateGrowth_ofReal j) hψj,
    ← hm']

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

/-- **The blocks of a dyadic partition and of a dyadic family interact only at nearby indices:**
there is `L` with `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every `j` and every tempered
distribution `u`. -/
theorem exists_fourierMultiplierCLM_eq_sum_Ico (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  refine ⟨L, fun j u ↦ ?_⟩
  have hsymb : (fun ξ ↦ (ψ' j ξ : ℂ)) = fun ξ ↦ ∑ k ∈ Finset.Ico (j - L) (j + L),
      ((fun ξ ↦ (ψ k ξ : ℂ)) * fun ξ ↦ (ψ' j ξ : ℂ)) ξ := by
    funext ξ
    conv_lhs => rw [hL j ξ]
    simp [mul_comm]
  conv_lhs => rw [hsymb, fourierMultiplierCLM_sum F fun k _ ↦
    (hψ.hasTemperateGrowth_ofReal k).mul (hψ'.hasTemperateGrowth_ofReal j)]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hψ.hasTemperateGrowth_ofReal k) (hψ'.hasTemperateGrowth_ofReal j) u).symm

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
