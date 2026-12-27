/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fourier.Multiplier.Extension
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm

/-!
# Fourier multiplier bounds act on tempered distributions

Let `X` be a complex Banach space, `1 ≤ p < ∞`, and let `m : V → ℂ` be a scalar symbol. When
`m` has temperate growth, the Fourier multiplier `T_m = 𝓕⁻ (m 𝓕 ·)` acts on the tempered
distributions `𝓢'(V, X)` (`TemperedDistribution.fourierMultiplierCLM`); otherwise this operator is
`0`. Suppose `m` satisfies a Fourier multiplier bound `‖𝓕⁻ (m a)‖_p ≤ C ‖𝓕⁻ a‖_p` on the inverse
Fourier core of integrable frequency data (`TauCeti.FourierMultiplierBound`), as the regularized
Riesz symbols do whenever the line Hilbert transform is bounded on `Lᵖ(ℝ; X)`
(`TauCeti.FourierMultiplierBound.regularizedRiesz_of_hilbert`). Then `T_m` maps the tempered
distribution of every `f ∈ Lᵖ(V; X)` to the tempered distribution of some `g ∈ Lᵖ(V; X)` with
`‖g‖_p ≤ C ‖f‖_p`
(`TauCeti.FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le`).

The symbols of singular integral operators are discontinuous at the origin, and the distributional
multiplier does not apply to them. Such a symbol `m` still acts on `Lᵖ(V; X)` by a bounded operator
`T`, the extension of `𝓕⁻ a ↦ 𝓕⁻ (m a)` from the core. It is described by distributional multipliers
after a frequency localization: `𝓕⁻ (σ • 𝓕 (T f)) = 𝓕⁻ (σ m • 𝓕 f)` whenever `σ` and `σ m` have
temperate growth (`ContinuousLinearMap.fourierMultiplierCLM_apply_eq_of_fourier`). If `m` is smooth
away from the origin and `V ≠ 0`, this for all test functions `σ` supported away from the origin
determines `T f` in `Lᵖ(V; X)`
(`ContinuousLinearMap.apply_eq_iff_forall_fourierMultiplierCLM_eq`): the difference of two solutions
has spectrum at the origin, and `0` is the only such element of `Lᵖ`, `p < ∞`. So a symbol `m`
smooth away from the origin with multiplier bound `C` gives, for each `f ∈ Lᵖ(V; X)`, exactly one
`g ∈ Lᵖ(V; X)` with `𝓕 g = m • 𝓕 f` on `V \ {0}`, and `‖g‖_p ≤ C ‖f‖_p`
(`TauCeti.FourierMultiplierBound.exists_forall_fourierMultiplierCLM_eq_iff`).

Since `T_m` commutes with the Bessel potentials, it then maps every Bessel-potential space
`H^{s,p}(V, X)` into itself
(`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_fourierMultiplierBound`). For Hilbert
targets and symbols satisfying Mihlin's condition this is
`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_norm_iteratedFDeriv_le`; here no geometric
assumption on `X` is made beyond the multiplier bound itself.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §5.3 and §5.6.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → ℂ} {C : ℝ≥0}

/-- **An `Lᵖ` multiplier, localized in frequency.** Let `T` be a bounded operator on `Lᵖ(V; X)`,
`1 ≤ p < ∞`, with symbol `m`: it acts by `T (𝓕⁻ a) = 𝓕⁻ (m a)` on inverse Fourier transforms of
integrable functions. If `σ` and `σ m` have temperate growth, then
`𝓕⁻ (σ • 𝓕 (T f)) = 𝓕⁻ (σ m • 𝓕 f)` as tempered distributions, for every `f ∈ Lᵖ(V; X)`. The symbol
`m` itself need not have temperate growth: it may be singular where `σ` vanishes. -/
theorem _root_.ContinuousLinearMap.fourierMultiplierCLM_apply_eq_of_fourier (hp : p ≠ ∞)
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X)
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      T (hap.toLp (𝓕⁻ a)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ))
    {σ : V → ℂ} (hσ : σ.HasTemperateGrowth) (hσm : (fun ξ ↦ σ ξ * m ξ).HasTemperateGrowth)
    (f : Lp X p (volume : Measure V)) :
    fourierMultiplierCLM X σ (T f : 𝓢'(V, X)) =
      fourierMultiplierCLM X (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, X)) := by
  -- Both sides are continuous in `f`, so it suffices to compare them on the inverse Fourier core.
  refine congrFun ((fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).equalizer
    (g := fun f ↦ fourierMultiplierCLM X σ (T f : 𝓢'(V, X)))
    (h := fun f : Lp X p (volume : Measure V) ↦
      fourierMultiplierCLM X (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, X)))
    ((fourierMultiplierCLM X σ ∘L Lp.toTemperedDistributionCLM X volume p ∘L T).continuous)
    ((fourierMultiplierCLM X _ ∘L Lp.toTemperedDistributionCLM X volume p).continuous)
    (funext fun a ↦ ?_)) f
  have ha := fourierInvLpDomain.integrable a
  have hTa := hT a ha (fourierInvLpDomain.memLp a)
  rw [← fourierInvLpDomain.toLp_def] at hTa
  ext φ
  simp only [Function.comp_apply]
  rw [Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv (hm.integrable_apply ha) hTa hσ,
    Lp.fourierMultiplierCLM_apply_of_ae_eq_fourierInv ha (fourierInvLpDomain.toLp_ae a) hσm]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  ring_nf

open scoped ContDiff in
/-- **An `Lᵖ` multiplier with a symbol singular at the origin, through tempered distributions.**
Let `T` be a bounded operator on `Lᵖ(V; X)`, `1 ≤ p < ∞`, `V ≠ 0`, with symbol `m`, as in
`ContinuousLinearMap.fourierMultiplierCLM_apply_eq_of_fourier`, and let `m` be smooth away from the
origin. Then `T f` is the only `g ∈ Lᵖ(V; X)` with `𝓕 g = m • 𝓕 f` on `V \ {0}`, in the sense that
`𝓕⁻ (σ • 𝓕 g) = 𝓕⁻ (σ m • 𝓕 f)` for every test function `σ` supported away from the origin. -/
theorem _root_.ContinuousLinearMap.apply_eq_iff_forall_fourierMultiplierCLM_eq [Nontrivial V]
    (hp : p ≠ (∞ : ℝ≥0∞)) (T : Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X)
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      T (hap.toLp (𝓕⁻ a)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ))
    (hsmooth : ContDiffOn ℝ ∞ m {0}ᶜ) {f g : Lp X p (volume : Measure V)} :
    T f = g ↔ ∀ σ : V → ℂ, ContDiff ℝ ∞ σ → HasCompactSupport σ → 0 ∉ tsupport σ →
      fourierMultiplierCLM X σ (g : 𝓢'(V, X)) =
        fourierMultiplierCLM X (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, X)) := by
  have key (σ : V → ℂ) (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ) (hσ0 : 0 ∉ tsupport σ) :
      fourierMultiplierCLM X σ (T f : 𝓢'(V, X)) =
        fourierMultiplierCLM X (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, X)) :=
    T.fourierMultiplierCLM_apply_eq_of_fourier hp hm hT (hσc.hasTemperateGrowth hσ)
      (hσc.mul_right.hasTemperateGrowth <|
        (ContinuousLinearMap.mul ℝ ℂ).flip.contDiff_of_tsupport_subset_right hsmooth
          hσ.contDiffOn isOpen_compl_singleton (Set.subset_compl_singleton_iff.2 hσ0)) f
  refine ⟨fun h ↦ h ▸ key, fun h ↦ Lp.toTemperedDistribution_injective ?_⟩
  -- Both functions vanish at low frequencies, so they are determined off the origin.
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ (u : Lp X p (volume : Measure V)) : (u : 𝓢'(V, X)) ∈ vanishingAtLowFrequencies X φ := by
    rw [← mem_vanishingAtLowFrequenciesLp, vanishingAtLowFrequenciesLp_eq_top φ hp]
    exact Submodule.mem_top
  exact eq_of_forall_fourierMultiplierCLM_eq φ (hφ _) (hφ _) fun σ hσ hσc hσ0 ↦
    (key σ hσ hσc hσ0).trans (h σ hσ hσc hσ0).symm

/-- **A Fourier multiplier bound acts on `Lᵖ` as tempered distributions.** For `1 ≤ p < ∞` and a
scalar symbol `m` with Fourier multiplier bound `C` on `X`-valued functions, the distributional
Fourier multiplier `T_m` maps the tempered distribution of every `f ∈ Lᵖ(V; X)` to that of some
`g ∈ Lᵖ(V; X)` with `‖g‖_p ≤ C ‖f‖_p`.

Temperate growth of `m` is not assumed: without it `T_m` is the junk value `0`
(`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), and `g = 0`. -/
theorem FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le (hp : p ≠ ∞)
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C)
    (f : Lp X p (volume : Measure V)) :
    ∃ g : Lp X p (volume : Measure V),
      fourierMultiplierCLM X m (f : 𝓢'(V, X)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  by_cases hm : m.HasTemperateGrowth
  swap
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hm, zero_apply]
    exact (map_zero (Lp.toTemperedDistributionCLM X volume p)).symm
  obtain ⟨T, hTC, hT, -⟩ := h.exists_continuousLinearMap hp
  refine ⟨T f, ?_, T.le_of_opNorm_le hTC f⟩
  -- Localize to the symbol `σ = 1`.
  simpa only [fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply, one_mul] using
    (T.fourierMultiplierCLM_apply_eq_of_fourier hp h.isFourierSymbol hT
      (σ := fun _ ↦ 1) (.const 1) (by simpa only [one_mul] using hm) f).symm

open scoped ContDiff in
/-- **A multiplier bound with a symbol singular at the origin, through tempered distributions.**
Let `1 ≤ p < ∞`, `V ≠ 0`, and let the scalar symbol `m` be smooth away from the origin and have
Fourier multiplier bound `C` on `X`-valued functions; no condition is imposed at the origin. Then
for every `f ∈ Lᵖ(V; X)` there is a `g ∈ Lᵖ(V; X)` with `‖g‖_p ≤ C ‖f‖_p` which is the unique
solution in `Lᵖ(V; X)` of `𝓕 g = m • 𝓕 f` on `V \ {0}`: an element `g'` of `Lᵖ(V; X)` satisfies
`𝓕⁻ (σ • 𝓕 g') = 𝓕⁻ (σ m • 𝓕 f)` for every test function `σ` supported away from the origin if
and only if `g' = g`. -/
theorem FourierMultiplierBound.exists_forall_fourierMultiplierCLM_eq_iff [Nontrivial V]
    (hp : p ≠ (∞ : ℝ≥0∞))
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C)
    (hsmooth : ContDiffOn ℝ ∞ m {0}ᶜ) (f : Lp X p (volume : Measure V)) :
    ∃ g : Lp X p (volume : Measure V), ‖g‖ ≤ C * ‖f‖ ∧ ∀ g' : Lp X p (volume : Measure V),
      (∀ σ : V → ℂ, ContDiff ℝ ∞ σ → HasCompactSupport σ → 0 ∉ tsupport σ →
        fourierMultiplierCLM X σ (g' : 𝓢'(V, X)) =
          fourierMultiplierCLM X (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, X))) ↔ g' = g := by
  obtain ⟨T, hTC, hT, -⟩ := h.exists_continuousLinearMap hp
  refine ⟨T f, T.le_of_opNorm_le hTC f, fun g' ↦ ?_⟩
  rw [eq_comm (a := g')]
  exact (T.apply_eq_iff_forall_fourierMultiplierCLM_eq hp h.isFourierSymbol hT hsmooth).symm

end TauCeti

namespace TemperedDistribution

open TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → ℂ} {C : ℝ≥0}

/-- **Fourier multiplier bounds act on `H^{s,p}`.** For `1 ≤ p < ∞`, a scalar symbol `m` with a
Fourier multiplier bound on `X`-valued functions maps the Bessel-potential space `H^{s,p}(V, X)`
into itself, for every real order `s`. As in
`TauCeti.FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le`, temperate growth of
`m` is not assumed; without it `T_m` is `0`. -/
theorem MemSobolev.fourierMultiplierCLM_of_fourierMultiplierBound (hp : p ≠ ∞)
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C) {s : ℝ}
    {f : 𝓢'(V, X)} (hf : MemSobolev s p f) : MemSobolev s p (fourierMultiplierCLM X m f) := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g, hg, -⟩ := h.exists_fourierMultiplierCLM_eq_and_norm_le hp f'
  exact ⟨g, by rw [besselPotential_fourierMultiplierCLM, hf', hg]⟩

end TemperedDistribution
