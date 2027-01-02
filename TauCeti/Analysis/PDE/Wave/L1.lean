/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.HomogeneousFamily
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.Analysis.PDE.Wave.Dispersive

/-!
# The frequency-localized half-wave propagators from `L¹` to `L^∞`

On a finite-dimensional real inner product space `E` of dimension `n`, let `ψⱼ`, `j ∈ ℤ`, be a
smooth homogeneous dyadic family (`TauCeti.IsHomogeneousDyadicFamily`), so that `ψⱼ` is supported
in an annulus `‖ξ‖ ≈ 2^j`, and let `W₊(t) = exp(itD)`, `D = √(-Δ)`, be the half-wave propagator,
the Fourier multiplier with symbol `exp(2πit‖ξ‖)`. The localized propagator `W₊(t) Pⱼ` is the
multiplier with symbol `exp(2πit‖ξ‖) ψⱼ(ξ)`, a Schwartz function, so it is convolution with a
Schwartz kernel. The dispersive estimate

`‖W₊(t) Pⱼ f‖_∞ ≤ C 2^{jn} (1 + 2^j |t|)^(-(n - 1)/2) ‖f‖₁`

is proved in `TauCeti.Analysis.PDE.Wave.Dispersive` for the `L²` functions which are also
integrable, the data on which the `L²` propagators act. This file extends it to all of `L¹`, as a
family of bounded operators

`TauCeti.IsHomogeneousDyadicFamily.halfWavePropagatorL1 hψ F j t : L¹(E, F) →L[ℂ] L^∞(E, F)`

(`SchwartzMap.fourierMultiplierL1` for the localized symbol) whose norms satisfy the dispersive
bound with `C` independent of `j` and `t`
(`TauCeti.IsHomogeneousDyadicFamily.exists_norm_halfWavePropagatorL1_le`). This operator is
`W₊(t) Pⱼ` on `L¹`:

* on functions in `L¹ ∩ L²` it agrees almost everywhere with `W₊(t)` applied to the `L²`
  multiplier `Pⱼ`
  (`TauCeti.IsHomogeneousDyadicFamily.halfWavePropagatorL1_ae_eq_halfWavePropagator`);
* on every `f ∈ L¹`, the tempered distribution obtained by applying the multiplier with symbol
  `exp(2πit‖ξ‖) ψⱼ(ξ)` to `f` (`TemperedDistribution.fourierMultiplierCLM`) is this essentially
  bounded function
  (`TauCeti.IsHomogeneousDyadicFamily.toTemperedDistribution_halfWavePropagatorL1`).

Since `W₋(t) = W₊(-t)`, the operators at `-t` are the backward localized propagators `W₋(t) Pⱼ`,
with the same bound. The unlocalized propagator has no such extension: it is not bounded from `L¹`
to `L^∞` (`TauCeti.not_exists_eLpNorm_halfWavePropagator_le`).

## The argument

The operator is the `L¹ → L^∞` multiplier with the Schwartz symbol
`ψⱼ • exp(2πit‖·‖)` (`TauCeti.IsHomogeneousDyadicFamily.piece`), whose norm is at most any bound on
the kernel `𝓕⁻ (exp(2πit‖·‖) ψⱼ)` (`SchwartzMap.norm_fourierMultiplierL1_le`). The kernel bound
`C 2^{jn} (1 + 2^j |t|)^(-(n - 1)/2)` is proved in `TauCeti.Analysis.PDE.Wave.Dispersive`.
Agreement with the `L²` propagators holds because `W₊(t) Pⱼ` is the `L²` multiplier with the
product symbol (`TauCeti.phasePropagator_fourierMultiplierCLM_apply_of_ae_eq`).

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2, estimate (2.19).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform ContDiff SchwartzMap

namespace TauCeti.IsHomogeneousDyadicFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ψ : ℤ → E → ℂ} (hψ : IsHomogeneousDyadicFamily ψ)

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The **frequency-localized half-wave propagator `W₊(t) Pⱼ` from `L¹` to `L^∞`**: the multiplier
with the Schwartz symbol `exp(2πit‖ξ‖) ψⱼ(ξ)`, that is convolution with its kernel
`𝓕⁻ (exp(2πit‖·‖) ψⱼ)`. For complete `F` it is `W₊(t) Pⱼ` on integrable functions
(`TauCeti.IsHomogeneousDyadicFamily.halfWavePropagatorL1_ae_eq_halfWavePropagator`,
`TauCeti.IsHomogeneousDyadicFamily.toTemperedDistribution_halfWavePropagatorL1`), and it obeys the
dispersive estimate (`TauCeti.IsHomogeneousDyadicFamily.exists_norm_halfWavePropagatorL1_le`). -/
def halfWavePropagatorL1 (j : ℤ) (t : ℝ) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  (hψ.piece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol t) j).fourierMultiplierL1 F

theorem halfWavePropagatorL1_def (j : ℤ) (t : ℝ) :
    hψ.halfWavePropagatorL1 F j t =
      (hψ.piece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol t) j).fourierMultiplierL1 F :=
  (rfl)

/-- `W₊(t) Pⱼ f` is the convolution of `f` with the kernel `𝓕⁻ (exp(2πit‖·‖) ψⱼ)` almost
everywhere. -/
theorem coeFn_halfWavePropagatorL1 (j : ℤ) (t : ℝ)
    (f : Lp F 1 (volume : Measure E)) :
    hψ.halfWavePropagatorL1 F j t f =ᵐ[volume] fun x ↦
      ∫ y, 𝓕⁻ (fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * ψ j ξ)
        (x - y) • f y := by
  rw [halfWavePropagatorL1_def, ← coe_piece_phaseSymbol_sqrtNegLaplacianSymbol,
    ← SchwartzMap.fourierInv_coe]
  exact SchwartzMap.coeFn_fourierMultiplierL1 _ f

/-- **The dispersive estimate for `W₊(t) Pⱼ` on `L¹`.** Let `E` have dimension `n`. There is
`C ≥ 0` such that for every `j ∈ ℤ` and every time `t`, the operator `W₊(t) Pⱼ` from `L¹` to `L^∞`
has norm at most `C 2^{jn} (1 + 2^j |t|)^(-(n - 1)/2)`, that is

`‖W₊(t) Pⱼ f‖_∞ ≤ C 2^{jn} (1 + 2^j |t|)^(-(n - 1)/2) ‖f‖₁` for every `f ∈ L¹`. -/
theorem exists_norm_halfWavePropagatorL1_le :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℤ) (t : ℝ), ‖hψ.halfWavePropagatorL1 F j t‖ ≤
      C * ((2 : ℝ) ^ j) ^ Module.finrank ℝ E *
        (1 + 2 ^ j * |t|) ^ (-((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    hψ.exists_norm_fourierInv_phaseSymbol_sqrtNegLaplacianSymbol_mul_le
  refine ⟨C, hC0, fun j t ↦ SchwartzMap.norm_fourierMultiplierL1_le _ fun x ↦ ?_⟩
  rw [SchwartzMap.fourierInv_coe, coe_piece_phaseSymbol_sqrtNegLaplacianSymbol]
  exact hC j t x

end NormedSpace

/-! ### Agreement with the propagators on `L²` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Agreement with the `L²` propagators.** Let `Pⱼ` be the `L²` Fourier multiplier with symbol
`ψⱼ`. On a function lying both in `L¹` and in `L²`, the operator `W₊(t) Pⱼ` from `L¹` to `L^∞`
agrees almost everywhere with the composite of the `L²` operators `W₊(t)` and `Pⱼ`. -/
theorem halfWavePropagatorL1_ae_eq_halfWavePropagator (j : ℤ) (t : ℝ)
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ ψ j ξ)
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    hψ.halfWavePropagatorL1 F j t f =ᵐ[volume]
      halfWavePropagator F t (Lp.fourierMultiplierCLM F m g) := by
  set σ := hψ.piece (contDiffOn_phaseSymbol_sqrtNegLaplacianSymbol (E := E) t) j
  -- `W₊(t) Pⱼ` is the `L²` multiplier with the Schwartz symbol `σ`.
  have hσ : σ.toLp ∞ =ᵐ[volume] fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * m ξ := by
    filter_upwards [hm, σ.coeFn_toLp ENNReal.top_ne_zero] with ξ h₁ h₂
    rw [h₂, h₁, coe_piece_phaseSymbol_sqrtNegLaplacianSymbol]
  rw [halfWavePropagator_def, phasePropagator_fourierMultiplierCLM_apply_of_ae_eq _ t hσ]
  exact σ.fourierMultiplierL1_ae_eq_fourierMultiplierCLM hfg

/-- **`W₊(t) Pⱼ` on integrable functions.** For `f ∈ L¹(E, F)`, the tempered distribution obtained
by applying the multiplier with symbol `exp(2πit‖ξ‖) ψⱼ(ξ)` to `f` is the essentially bounded
function `TauCeti.IsHomogeneousDyadicFamily.halfWavePropagatorL1 hψ F j t f`. -/
theorem toTemperedDistribution_halfWavePropagatorL1 (j : ℤ) (t : ℝ)
    (f : Lp F 1 (volume : Measure E)) :
    (hψ.halfWavePropagatorL1 F j t f : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ * ψ j ξ)
        (f : 𝓢'(E, F)) := by
  rw [halfWavePropagatorL1_def,
    SchwartzMap.toTemperedDistribution_fourierMultiplierL1,
    coe_piece_phaseSymbol_sqrtNegLaplacianSymbol]

end InnerProductSpace

end TauCeti.IsHomogeneousDyadicFamily
