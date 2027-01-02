/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Frequency blocks of a smooth homogeneous dyadic partition

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space, or more
generally a smooth homogeneous dyadic family (`TauCeti.IsHomogeneousDyadicFamily`), whose pieces
need not sum to `1`. The Fourier multipliers `ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` cut a tempered distribution into
frequency blocks. This file proves the two facts on which their use in homogeneous function spaces
rests.

* The blocks of a homogeneous dyadic family are bounded on `Lᵖ`, uniformly in `j ∈ ℤ` and
  `1 ≤ p ≤ ∞`, because the convolution kernels `𝓕⁻ ψⱼ` have uniformly bounded `L¹` norms: the
  dilates `ψⱼ (2^j ·)` are supported in one ball and have derivatives bounded uniformly in `j`, and
  dilation does not change the `L¹` norm of the kernel. So they are bounded operators on `Lᵖ`.
* The blocks of a homogeneous dyadic partition `ψ` determine those of a homogeneous dyadic family
  `ψ'` through nearby indices: `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every tempered
  distribution `u`. The identity is exact, not only modulo distributions with spectrum at the
  origin, because `ψ'ⱼ` vanishes near the origin.

Together they show that the weighted norms `2^{js} ‖ψ'ⱼ(D) u‖_p` of the blocks for `ψ'` are at most
a constant times window sums of those for `ψ`.

The homogeneous Littlewood–Paley blocks of a bump function
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock`) are the case of
`ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth_ofReal`: the pieces are Fourier multipliers.
* `TauCeti.IsHomogeneousDyadicFamily.exists_integral_norm_fourierInv_le`: the `L¹` kernel bound.
* `TauCeti.IsHomogeneousDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`: the `Lᵖ` bound.
* `TauCeti.IsHomogeneousDyadicFamily.blockLp`: the blocks as bounded operators on `Lᵖ`.
* `TauCeti.IsHomogeneousDyadicFamily.exists_norm_blockLp_le`: their uniform operator-norm bound.
* `TauCeti.IsHomogeneousDyadicFamily.blockLp_ae_eq_fourierMultiplierCLM`: the blocks on `Lᵖ` agree
  with the `L²` Fourier multipliers.
* `TauCeti.IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of a
  homogeneous dyadic family as finite sums over the blocks of a homogeneous dyadic partition.
* `TauCeti.IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le`:
  the weighted comparison of the blocks of a homogeneous dyadic family with those of a homogeneous
  dyadic partition.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.2
  and 2.3.
-/

public section

open FourierTransform MeasureTheory Module TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E]

namespace IsHomogeneousDyadicFamily

/-- The pieces of a homogeneous dyadic family, as complex-valued functions, have temperate growth,
so they are Fourier multipliers. -/
theorem hasTemperateGrowth_ofReal [NormedSpace ℝ E] {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) : (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp <| .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ψ : ℤ → E → ℝ}

/-- **The kernels of a homogeneous dyadic family are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with
`C` independent of `j ∈ ℤ`. -/
theorem exists_integral_norm_fourierInv_le (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, ∀ j : ℤ, ∫ x, ‖𝓕⁻ (fun ξ ↦ (ψ j ξ : ℂ)) x‖ ≤ C := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) 0
    (N := finrank ℝ E + 1) (by omega) (b := 1 + b ^ 2) one_pos B
  refine ⟨C, fun j ↦ ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  -- The dilate `ψⱼ (2^j ·)` lives at scale `1`, and its kernel has the same `L¹` norm.
  rw [← integral_norm_fourierInv_comp_smul (fun ξ ↦ (ψ j ξ : ℂ)) h2.ne']
  have hsupp : tsupport (fun ξ ↦ ψ j ((2 : ℝ) ^ j • ξ)) ⊆ Metric.closedBall 0 b := by
    refine closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 ?_) Metric.isClosed_closedBall
    have h := (hab j _ hξ).1
    rw [norm_smul, Real.norm_of_nonneg h2.le] at h
    exact le_of_mul_le_mul_left h h2
  -- The constant function `1` is a symbol of order `0`.
  simpa using hC (fun _ ↦ 1) ‖(1 : ℂ)‖ contDiff_const
    (fun i _ ↦ norm_iteratedFDeriv_const_le_mul_one_add_norm_sq_rpow (1 : ℂ) i) 1
    (fun ξ ↦ ψ j ((2 : ℝ) ^ j • ξ))
    one_pos ((hψ.contDiff j).comp (contDiff_const_smul _))
    (fun ξ hξ ↦ by
      have := mem_closedBall_zero_iff.1 (hsupp hξ)
      constructor <;> nlinarith [norm_nonneg ξ])
    fun k _ ξ ↦ by
      rw [norm_iteratedFDeriv_comp_const_smul, norm_zpow, Real.norm_two, one_pow, div_one,
        ← le_div_iff₀' (by positivity)]
      exact hB k j _

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The blocks of a homogeneous dyadic family are bounded on `Lᵖ`**, uniformly in `j ∈ ℤ` and
`1 ≤ p ≤ ∞`: for `f ∈ Lᵖ` the block `ψⱼ(D) f` is an `Lᵖ` function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F]
    (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  -- The multiplier `ψⱼ` is a Schwartz function.
  set σ : 𝓢(E, ℂ) := ((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j))
  have hσ : ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨g, hg, hgf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

/-! ### The blocks as operators on `Lᵖ` -/

/-- The `j`-th piece of a homogeneous dyadic family as a Schwartz function. -/
private noncomputable def toSchwartzMap (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) : 𝓢(E, ℂ) :=
  ((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_toSchwartzMap (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    ⇑(hψ.toSchwartzMap j) = fun ξ ↦ (ψ j ξ : ℂ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

variable (F) in
/-- The block `f ↦ ψⱼ(D) f` of a homogeneous dyadic family as a bounded operator on `Lᵖ`, for
`1 ≤ p ≤ ∞`. It is `SchwartzMap.fourierMultiplierLp` for the symbol `ψⱼ`. -/
noncomputable def blockLp [CompleteSpace F] (hψ : IsHomogeneousDyadicFamily ψ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (j : ℤ) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  (hψ.toSchwartzMap j).fourierMultiplierLp F p

/-- The tempered distribution of `hψ.blockLp F p j f` is `ψⱼ(D) f`. -/
@[simp]
theorem toTemperedDistribution_blockLp [CompleteSpace F] (hψ : IsHomogeneousDyadicFamily ψ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)) :
    (hψ.blockLp F p j f : 𝓢'(E, F)) =
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) := by
  rw [blockLp, SchwartzMap.toTemperedDistribution_fourierMultiplierLp, coe_toSchwartzMap]

/-- The block `hψ.blockLp F p j f` is the only `Lᵖ` function which represents the tempered
distribution `ψⱼ(D) f`. -/
theorem blockLp_eq_iff [CompleteSpace F] (hψ : IsHomogeneousDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {j : ℤ} {f g : Lp F p (volume : Measure E)} :
    hψ.blockLp F p j f = g ↔
      fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g := by
  rw [blockLp, SchwartzMap.fourierMultiplierLp_eq_iff, coe_toSchwartzMap]

variable (F) in
/-- The blocks of a homogeneous dyadic family are bounded operators on `Lᵖ`, uniformly in `j ∈ ℤ`
and `1 ≤ p ≤ ∞`. -/
theorem exists_norm_blockLp_le [CompleteSpace F] (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ), ‖hψ.blockLp F p j‖ ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  have h (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ) : ‖hψ.blockLp F p j‖ ≤ C :=
    (SchwartzMap.norm_fourierMultiplierLp_le F p _).trans (by rw [coe_toSchwartzMap]; exact hC j)
  exact ⟨C, (norm_nonneg _).trans (h 1 0), h⟩

/-- On Schwartz functions, the block `ψⱼ(D)` on `Lᵖ` is the Fourier multiplier with symbol `ψⱼ` on
Schwartz space. -/
@[simp]
theorem blockLp_toLp [CompleteSpace F] (hψ : IsHomogeneousDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℤ) (g : 𝓢(E, F)) : hψ.blockLp F p j (g.toLp p) =
      (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) g).toLp p := by
  rw [blockLp, SchwartzMap.fourierMultiplierLp_toLp, coe_toSchwartzMap]

/-- **The `Lᵖ` and the `L²` blocks agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are almost everywhere equal,
then the block `ψⱼ(D) f` in `Lᵖ` is almost everywhere equal to the `L²` Fourier multiplier with
symbol `ψⱼ` applied to `f'`. The symbol enters as any element of `L^∞` almost everywhere equal to
`ψⱼ`. -/
theorem blockLp_ae_eq_fourierMultiplierCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hψ : IsHomogeneousDyadicFamily ψ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℤ) {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) {f : Lp H p (volume : Measure E)}
    {f' : Lp H 2 (volume : Measure E)} (hf : f =ᵐ[volume] f') :
    hψ.blockLp H p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' :=
  SchwartzMap.fourierMultiplierLp_ae_eq_fourierMultiplierCLM (by rwa [coe_toSchwartzMap]) hf

end IsHomogeneousDyadicFamily

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ ψ' : ℤ → E → ℝ}

/-- **The blocks of a homogeneous dyadic partition and of a homogeneous dyadic family interact only
at nearby indices:** there is `L` with `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every
`j ∈ ℤ` and every tempered distribution `u`. -/
theorem IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j : ℤ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  exact ⟨L, fun j u ↦ fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul
    (fun k _ ↦ hψ.hasTemperateGrowth_ofReal k) (fun ξ ↦ by exact_mod_cast hL j ξ) u⟩

/-- **The blocks of a homogeneous dyadic partition control those of a homogeneous dyadic family.**
If the blocks `ψₖ(D) u` of a tempered distribution for a homogeneous dyadic partition are `Lᵖ`
functions `fₖ`, then the blocks `ψ'ⱼ(D) u` for any homogeneous dyadic family, such as another
partition, are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. The constants `K` and `L` do not
depend on `p` or `u`. -/
theorem IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le
    [CompleteSpace F]
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℤ → Lp F p (volume : Measure E)),
      (∀ k, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u = f k) →
      ∃ f' : ℤ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f' j) ∧
        ∀ j : ℤ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_eq_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := hψ'.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p _ u} f hf ↦ ?_⟩
  simpa only [sub_zero] using exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico s (t := 0)
    (T := fun j ↦ fourierMultiplierCLM F fun ξ ↦ (ψ' j ξ : ℂ))
    (fun j f ↦ by simpa only [zero_mul, Real.rpow_zero, mul_one] using hC j f) f
    fun j ↦ by simpa only [hf] using hL j u

end TauCeti
