/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Frequency multipliers in the Kohn–Nirenberg calculus

A coefficient `b(ξ)` that depends only on the frequency quantizes to a Fourier multiplier
`b(D)`: with the left quantization `Op(a) u (x) = ∫ exp(2πi ⟪x, ζ⟫) a(x, 2πζ) (𝓕 u ζ) dζ` of
`TauCeti.quantizeSchwartzValue`, the Fourier transform of `Op(b) u` is `ζ ↦ b(2πζ) (𝓕 u ζ)`.
For operator-valued `b` of temperate growth this is a continuous linear map of Schwartz spaces,
`TauCeti.quantizeFrequencyCLM b : 𝓢(E, V) →L[ℂ] 𝓢(E, W)`, extending Mathlib's scalar
`SchwartzMap.fourierMultiplierCLM` to matrix-valued (bundle) symbols.

Composition on the right with a frequency multiplier is exact in the left quantization:
`Op(a) ∘ Op(b) = Op(a b)`, with the pointwise product `a(x, ξ) ∘ b(ξ)`, and no lower-order
correction (`TauCeti.quantizeSchwartzValue_quantizeFrequencyCLM`). In particular composing a
quantization with Mathlib's Bessel potential `J^s`, the Fourier multiplier
`(1 + ‖ζ‖²) ^ (s / 2)` in Mathlib's frequency `ζ`, multiplies its symbol by the Bessel weight
`(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency `ξ = 2πζ`. Composition on the left is not
exact: for a symbol `a` with compact spatial support, `b(D) ∘ Op(a)` is the quantization of the
composition symbol `b # a` (`TauCeti.Symbol.sharp`). That symbol need not have compact spatial
support, but its estimates hold uniformly in the position (`TauCeti.Symbol.IsUniform.sharp`). So
composing such a quantization on either side with the Bessel potential `J^s` stays in the calculus
of uniform symbols. For the Bessel multiplier `J² = 1 - (2π)⁻² Δ` of order `2` and an arbitrary
uniform symbol `a`, the left composition is given by the commutator with the Laplacian
(`TauCeti.Symbol.besselMultiplier_two_quantizeUniformCLM`), so that `J² ∘ Op(a)` is again the
quantization of a uniform symbol.

On `ℝⁿ`, a smooth coefficient `b(ξ)` with `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` is a symbol of order
`m` with estimates uniform in the position (`TauCeti.Symbol.ofFrequency`), and its quantization
is `b(D)`. For the examples of `TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic`, the
quantization of the Bessel weight (`TauCeti.Symbol.besselPotential`, of order `s`) is Mathlib's
Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)`, the Schwartz-space form of
`TemperedDistribution.besselPotential`, and the quantization of the linear coefficient `⟪ξ, v⟫`
(`TauCeti.Symbol.ofInner`) is `-i ∂_v`.

## Main declarations

* `TauCeti.quantizeFrequencyCLM`: the Fourier multiplier `b(D)` of an operator-valued
  frequency coefficient, with `TauCeti.fourier_quantizeFrequencyCLM_apply` and
  `TauCeti.quantizeSchwartzValue_comp_snd`.
* `TauCeti.quantizeSchwartzValue_quantizeFrequencyCLM`: `Op(a) (b(D) u) = Op(a b) u`, and
  `TauCeti.quantizeSchwartzValue_fourierMultiplierCLM` for Mathlib's scalar multipliers, which
  are frequency multipliers by `TauCeti.fourierMultiplierCLM_eq_quantizeFrequencyCLM`.
* `TauCeti.quantizeFrequencyCLM_comp`: frequency multipliers compose by the pointwise product.
* `TauCeti.quantizeFrequencyCLM_compSubConstCLM`: frequency multipliers commute with translations.
* `TauCeti.quantizeFrequencyCLM_eq_zero_iff`: `b(D) = 0` exactly when `b = 0`.
* `TauCeti.quantizeFrequencyCLM_besselWeight`,
  `TauCeti.toTemperedDistribution_quantizeFrequencyCLM_besselPotential`: the Bessel weight
  quantizes to Mathlib's Bessel multiplier and Bessel potential.
* `TauCeti.Symbol.quantizeSchwartzValue_ofFrequency`,
  `TauCeti.Symbol.quantizeUniformCLM_ofFrequency`: the frequency-only symbol
  `TauCeti.Symbol.ofFrequency` quantizes to `b(D)`.
* `TauCeti.Symbol.quantizeSchwartzValue_ofFrequency_sharp`,
  `TauCeti.Symbol.quantizeSchwartzValue_besselPotential_sharp`: `c(D) ∘ Op(a) = Op(c # a)` and
  `J^s ∘ Op(a) = Op(⟨ξ / 2π⟩ ^ s # a)` for a symbol `a` with compact spatial support.
* `TauCeti.Symbol.quantizeUniformCLM_ofSchwartzFrequency`: a Schwartz frequency coefficient
  `f(ξ)` quantizes to `f(D)`.
* `TauCeti.Symbol.quantizeSchwartzValue_besselPotential` and
  `TauCeti.Symbol.quantizeSchwartzValue_ofInner`: the quantizations of the example symbols.
* `TauCeti.Symbol.quantizeUniformCLM_comp_quantizeFrequencyCLM`,
  `TauCeti.Symbol.quantizeFrequencyCLM_comp_quantizeUniformCLM`: for a smooth frequency
  coefficient `b(ξ)` with the symbol estimates `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m' - k)` of some order
  `m'`, the operator forms `Op(a) ∘ b(D) = Op(a b)` for a uniform symbol `a` and
  `b(D) ∘ Op(a) = Op(b # a)` for `a` with compact spatial support, as continuous linear maps of
  Schwartz spaces.
* `TauCeti.Symbol.quantizeUniformCLM_comp_besselMultiplier`,
  `TauCeti.Symbol.besselMultiplier_comp_quantizeUniformCLM`: their Bessel cases
  `Op(a) ∘ J^t = Op(a ⟨ξ / 2π⟩ ^ t)` for uniform `a` and `J^t ∘ Op(a) = Op(⟨ξ / 2π⟩ ^ t # a)` for
  `a` with compact spatial support.
* `TauCeti.Symbol.quantizeUniformCLM_comp_besselPotential_two`: `Op(a) ∘ J²` is `J² ∘ Op(a)` plus
  `(2π)⁻²` times the quantization of the Laplacian commutator symbol.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.1)–(1.4) and (2.5)–(2.7).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff LineDeriv
open MeasureTheory Real FourierTransform

noncomputable section

namespace TauCeti

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

open scoped Classical in
/-- The quantization `b(D)` of a coefficient `b(ξ)` depending only on the angular frequency, as a
continuous linear map of Schwartz spaces: `u ↦ 𝓕⁻ (ζ ↦ b(2πζ) (𝓕 u ζ))`. For a scalar
coefficient this is Mathlib's `SchwartzMap.fourierMultiplierCLM` with the frequency rescaled by
`2π` (`TauCeti.quantizeFrequencyCLM_smul_id`). If `b` does not have temperate growth, the map is
defined to be `0`. -/
def quantizeFrequencyCLM (b : E → V →L[ℂ] W) : 𝓢(E, V) →L[ℂ] 𝓢(E, W) :=
  if hb : b.HasTemperateGrowth then
    fourierInvCLM ℂ 𝓢(E, W) ∘L
      SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ W)
        (g := fun ζ : E ↦ b ((2 * π) • ζ)) (by fun_prop) ∘L
      fourierCLM ℂ 𝓢(E, V)
  else 0

/-- The multiplier of a coefficient without temperate growth is defined to be `0`. -/
theorem quantizeFrequencyCLM_of_not_hasTemperateGrowth {b : E → V →L[ℂ] W}
    (hb : ¬b.HasTemperateGrowth) : quantizeFrequencyCLM b = 0 := by
  simp [quantizeFrequencyCLM, hb]

variable [CompleteSpace W] {b : E → V →L[ℂ] W}

/-- The Fourier transform of `b(D) u` is `ζ ↦ b(2πζ) (𝓕 u ζ)`. -/
@[simp]
theorem fourier_quantizeFrequencyCLM_apply (hb : b.HasTemperateGrowth) (u : 𝓢(E, V)) (ζ : E) :
    𝓕 (quantizeFrequencyCLM b u) ζ = b ((2 * π) • ζ) (𝓕 u ζ) := by
  simp [quantizeFrequencyCLM, hb]

/-- **Quantization of a frequency-only coefficient.** The left quantization of `(x, ξ) ↦ b(ξ)` is
the Fourier multiplier `b(D)`. -/
theorem quantizeSchwartzValue_comp_snd (hb : b.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue (fun p ↦ b p.2) u x = quantizeFrequencyCLM b u x := by
  conv_rhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, W)) (quantizeFrequencyCLM b u)]
  rw [quantizeSchwartzValue_eq_fourierInv, SchwartzMap.fourierInv_coe]
  exact congrArg (fun f : E → W ↦ 𝓕⁻ f x)
    (funext fun ζ ↦ (fourier_quantizeFrequencyCLM_apply hb u ζ).symm)

/-- **Composition with a frequency multiplier on the right is exact.** In the left quantization,
`Op(a) ∘ b(D) = Op(a b)` for the pointwise product `(a b)(x, ξ) = a(x, ξ) ∘ b(ξ)`. -/
theorem quantizeSchwartzValue_quantizeFrequencyCLM (hb : b.HasTemperateGrowth)
    (a : E × E → W →L[ℂ] U) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue a (quantizeFrequencyCLM b u) x =
      quantizeSchwartzValue (fun p ↦ (a p).comp (b p.2)) u x := by
  simp [quantizeSchwartzValue_def, hb]

/-- Frequency multipliers compose by the pointwise product of their coefficients. -/
theorem quantizeFrequencyCLM_comp [CompleteSpace U] {c : E → W →L[ℂ] U}
    (hb : b.HasTemperateGrowth) (hc : c.HasTemperateGrowth) :
    (quantizeFrequencyCLM c).comp (quantizeFrequencyCLM b) =
      quantizeFrequencyCLM (fun ξ ↦ (c ξ).comp (b ξ)) := by
  have hcb : (fun ξ ↦ (c ξ).comp (b ξ)).HasTemperateGrowth :=
    (ContinuousLinearMap.compL ℂ V W U).bilinear_hasTemperateGrowth hc hb
  ext u x
  rw [ContinuousLinearMap.comp_apply, ← quantizeSchwartzValue_comp_snd hc,
    quantizeSchwartzValue_quantizeFrequencyCLM hb, ← quantizeSchwartzValue_comp_snd hcb]

/-- **Frequency multipliers commute with translations**: `b(D)` of the translate `u (· - a)` is
the translate of `b(D) u`. -/
theorem quantizeFrequencyCLM_compSubConstCLM (u : 𝓢(E, V)) (a : E) :
    quantizeFrequencyCLM b (u.compSubConstCLM ℂ a) =
      (quantizeFrequencyCLM b u).compSubConstCLM ℂ a := by
  by_cases hb : b.HasTemperateGrowth
  · rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, W)) (quantizeFrequencyCLM b _),
      ← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, W))
        ((quantizeFrequencyCLM b u).compSubConstCLM ℂ a)]
    congr 1
    ext ζ
    rw [fourier_quantizeFrequencyCLM_apply hb, SchwartzMap.fourier_compSubConstCLM_apply,
      SchwartzMap.fourier_compSubConstCLM_apply, fourier_quantizeFrequencyCLM_apply hb,
      Circle.smul_def, Circle.smul_def, ContinuousLinearMap.map_smul]
  · simp [quantizeFrequencyCLM_of_not_hasTemperateGrowth hb]

/-- A frequency multiplier `b(D)` vanishes exactly when its coefficient `b` does: testing on a
Schwartz function whose Fourier transform is a bump times `v` near the frequency `ζ / 2π` recovers
`b(ζ) v`. -/
theorem quantizeFrequencyCLM_eq_zero_iff [CompleteSpace V] (hb : b.HasTemperateGrowth) :
    quantizeFrequencyCLM b = 0 ↔ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext ζ v
    obtain ⟨c, rfl⟩ : ∃ c, ζ = (2 * π) • c :=
      ⟨(2 * π)⁻¹ • ζ, (smul_inv_smul₀ (by positivity : (2 * π) ≠ 0) ζ).symm⟩
    -- A Schwartz function equal to `v` at the frequency `c`: a bump times `v`.
    let ρ : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
    let ψ : 𝓢(E, V) := (ρ.hasCompactSupport.smul_right (f' := fun _ ↦ v)).toSchwartzMap
      (ρ.contDiff.smul contDiff_const)
    have hψ : ψ c = v := by
      simp [ψ, ρ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    have h0 : 𝓕 (quantizeFrequencyCLM b (𝓕⁻ ψ)) c = 0 := by simp [h]
    rwa [fourier_quantizeFrequencyCLM_apply hb, fourier_fourierInv_eq, hψ] at h0
  · rintro rfl
    ext1 u
    rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, W))
      (quantizeFrequencyCLM (0 : E → V →L[ℂ] W) u)]
    have : 𝓕 (quantizeFrequencyCLM (0 : E → V →L[ℂ] W) u) = 0 := by
      ext ζ
      simp [hb]
    simp [this]

/-- For a scalar coefficient `g(ξ)`, the multiplier `g(D)` is Mathlib's Fourier multiplier with
the frequency rescaled by `2π`. -/
theorem quantizeFrequencyCLM_smul_id [CompleteSpace V] {g : E → ℂ} (hg : g.HasTemperateGrowth) :
    quantizeFrequencyCLM (fun ξ ↦ g ξ • ContinuousLinearMap.id ℂ V) =
      SchwartzMap.fourierMultiplierCLM V (fun ζ ↦ g ((2 * π) • ζ)) := by
  ext u x
  rw [← quantizeSchwartzValue_comp_snd (by fun_prop),
    quantizeSchwartzValue_eq_fourierMultiplierCLM hg]

omit [CompleteSpace W] in
/-- Mathlib's scalar Fourier multiplier `g(D)` in the frequency `ζ` is the multiplier with
coefficient `g(ξ / 2π)` in the angular frequency `ξ = 2πζ`. -/
theorem fourierMultiplierCLM_eq_quantizeFrequencyCLM [CompleteSpace V] {g : E → ℂ}
    (hg : g.HasTemperateGrowth) :
    SchwartzMap.fourierMultiplierCLM V g =
      quantizeFrequencyCLM (fun ξ ↦ g ((2 * π)⁻¹ • ξ) • ContinuousLinearMap.id ℂ V) := by
  rw [quantizeFrequencyCLM_smul_id (by fun_prop)]
  simp only [inv_smul_smul₀ (by positivity : (2 * π) ≠ 0)]

omit [CompleteSpace W] in
/-- **Composition with a scalar Fourier multiplier on the right.** For Mathlib's multiplier
`g(D)` in the frequency `ζ`, `Op(a) ∘ g(D) = Op(g(ξ / 2π) a)` in the angular frequency `ξ`. -/
theorem quantizeSchwartzValue_fourierMultiplierCLM [CompleteSpace V] {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue a (SchwartzMap.fourierMultiplierCLM V g u) x =
      quantizeSchwartzValue (fun p ↦ g ((2 * π)⁻¹ • p.2) • a p) u x := by
  rw [fourierMultiplierCLM_eq_quantizeFrequencyCLM hg,
    quantizeSchwartzValue_quantizeFrequencyCLM (by fun_prop)]
  simp

/-- **The Bessel weight quantizes to the Bessel multiplier.** The multiplier with coefficient
`(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency `ξ` is Mathlib's Fourier multiplier
`(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`. -/
theorem quantizeFrequencyCLM_besselWeight [CompleteSpace V] (s : ℝ) :
    quantizeFrequencyCLM (fun ξ : E ↦
        (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) =
      SchwartzMap.fourierMultiplierCLM V (fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
  (fourierMultiplierCLM_eq_quantizeFrequencyCLM
    (g := fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop)).symm

/-- **The Bessel weight quantizes to the Bessel potential.** As a tempered distribution, the
multiplier with coefficient `(1 + ‖ξ / 2π‖²) ^ (s / 2)` in the angular frequency `ξ` is Mathlib's
Bessel potential `TemperedDistribution.besselPotential E V s`, the multiplier
`(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`. -/
theorem toTemperedDistribution_quantizeFrequencyCLM_besselPotential [CompleteSpace V] (s : ℝ)
    (u : 𝓢(E, V)) :
    (quantizeFrequencyCLM (fun ξ : E ↦
        (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) u :
          𝓢'(E, V)) =
      TemperedDistribution.besselPotential E V s u := by
  rw [quantizeFrequencyCLM_besselWeight, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]

end Multiplier

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

section Frequency

variable {b : CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
  (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))

/-- The quantization of a frequency-only symbol is the Fourier multiplier `b(D)`. -/
theorem quantizeSchwartzValue_ofFrequency [CompleteSpace W] (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofFrequency b hb hbound).coefficient u x =
      quantizeFrequencyCLM b u x := by
  rw [funext (coefficient_ofFrequency hb hbound)]
  exact quantizeSchwartzValue_comp_snd
    (Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hb hbound) u x

/-- The quantization of a frequency-only symbol is the Fourier multiplier `b(D)`, as a continuous
linear map of Schwartz spaces. -/
theorem quantizeUniformCLM_ofFrequency [CompleteSpace W] :
    quantizeUniformCLM (ofFrequency b hb hbound) (isUniform_ofFrequency hb hbound) =
      quantizeFrequencyCLM b := by
  ext u x
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_ofFrequency]

/-- **Composition with a frequency multiplier on the left.** For a symbol `a` with compact spatial
support, `c(D) ∘ Op(a) = Op(c # a)`: the Fourier multiplier `c(D)` applied to the test function
`Op(a) u` is the quantization of the composition symbol of the frequency-only symbol `c` with `a`.
This symbol is uniform (`TauCeti.Symbol.IsUniform.sharp`, `TauCeti.Symbol.isUniform_ofFrequency`)
but in general has no compact spatial support. -/
theorem quantizeSchwartzValue_ofFrequency_sharp {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [CompleteSpace U] [CompleteSpace W] {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {m' : ℝ} {c : CoordinateSpace n → W →L[ℂ] U}
    (hc : ContDiff ℝ ∞ c)
    (hcbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k c ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2))
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((ofFrequency c hc hcbound).sharp a ha).coefficient u x =
      quantizeFrequencyCLM c ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
        (a.contDiff_quantizeSchwartzValue u)) x := by
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue, quantizeSchwartzValue_ofFrequency]

end Frequency

section Examples

/-- The quantization of the Bessel weight is the Schwartz-space form of Mathlib's Bessel potential:
the Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)` in the frequency `ζ = ξ / 2π`. -/
theorem quantizeSchwartzValue_besselPotential (s : ℝ) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (besselPotential s : Symbol n V V s).coefficient u x =
      SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u x := by
  rw [funext (coefficient_besselPotential (n := n) (V := V) s),
    quantizeSchwartzValue_eq_fourierMultiplierCLM
      (g := fun ξ ↦ (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop)]
  simp only [inv_smul_smul₀ (by positivity : (2 * π) ≠ 0)]

/-- **Composition with the Bessel potential on the left.** For a symbol `a` with compact spatial
support, Mathlib's Bessel multiplier `(1 + ‖ζ‖²) ^ (s / 2)` applied to the test function `Op(a) u`
is the quantization of the composition symbol `⟨ξ / 2π⟩ ^ s # a`, a uniform symbol of order `s + m`
(`TauCeti.Symbol.IsUniform.sharp`, `TauCeti.Symbol.isUniform_besselPotential`). -/
theorem quantizeSchwartzValue_besselPotential_sharp [CompleteSpace W] {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue ((besselPotential s : Symbol n W W s).sharp a ha).coefficient u x =
      SchwartzMap.fourierMultiplierCLM W
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (a.contDiff_quantizeSchwartzValue u)) x := by
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue, quantizeSchwartzValue_besselPotential]

/-- The symbol `⟪ξ, v⟫` quantizes to `D_v = -i ∂_v`. -/
theorem quantizeSchwartzValue_ofInner [CompleteSpace V] (v : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofInner v : Symbol n V V 1).coefficient u x =
      -Complex.I • ∂_{v} u x := by
  rw [funext (coefficient_ofInner (V := V) v)]
  exact quantizeSchwartzValue_inner_eq_lineDerivOp v u x

/-- The quantization of a Schwartz frequency coefficient `f(ξ)` is the Fourier multiplier `f(D)`,
as a continuous linear map of Schwartz spaces. -/
theorem quantizeUniformCLM_ofSchwartzFrequency [CompleteSpace W] (m : ℝ)
    (f : 𝓢(CoordinateSpace n, V →L[ℂ] W)) :
    quantizeUniformCLM (ofSchwartzFrequency m f) (isUniform_ofSchwartzFrequency m f) =
      quantizeFrequencyCLM f := by
  ext u x
  rw [quantizeUniformCLM_apply, ← quantizeSchwartzValue_comp_snd f.hasTemperateGrowth]
  congr 1
  funext ⟨y, ξ⟩
  exact coefficient_ofSchwartzFrequency m f y ξ

end Examples

section Uniform

variable [CompleteSpace V] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The quantization of the Bessel weight `⟨ξ / 2π⟩ ^ s` is Mathlib's Bessel multiplier `J^s`, the
Fourier multiplier `(1 + ‖ζ‖²) ^ (s / 2)`. -/
theorem quantizeUniformCLM_besselPotential (s : ℝ) :
    quantizeUniformCLM (besselPotential s : Symbol n V V s) (isUniform_besselPotential s) =
      SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
  ext u x
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_besselPotential]

omit [CompleteSpace W] in
/-- **Composition with a frequency multiplier on the right is exact.** For a uniform symbol `a` and
a smooth frequency coefficient `b(ξ)` with the symbol estimates `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m' - k)`
of some order `m'`, `Op(a) ∘ b(D) = Op(a b)` with the pointwise product of `a` and the
frequency-only symbol `b`. -/
theorem quantizeUniformCLM_comp_quantizeFrequencyCLM {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {m' : ℝ} {b : CoordinateSpace n → U →L[ℂ] V} (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2))
    (a : Symbol n V W m) (ha : a.IsUniform) :
    quantizeUniformCLM a ha ∘L quantizeFrequencyCLM b =
      quantizeUniformCLM (a.comp (ofFrequency b hb hbound))
        (ha.comp (isUniform_ofFrequency hb hbound)) := by
  ext u x
  rw [ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply, quantizeUniformCLM_apply,
    quantizeSchwartzValue_quantizeFrequencyCLM
      (Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hb hbound)]
  congr 1
  ext1 p
  rw [coefficient_comp, coefficient_ofFrequency]

omit [CompleteSpace W] in
/-- **Composition with a Bessel multiplier on the right is exact.** `Op(a) ∘ J^t` is the
quantization of `a ⟨ξ / 2π⟩ ^ t`. -/
theorem quantizeUniformCLM_comp_besselMultiplier (a : Symbol n V W m) (ha : a.IsUniform)
    (t : ℝ) :
    quantizeUniformCLM a ha ∘L SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) =
      quantizeUniformCLM (a.comp (besselPotential t)) (ha.comp (isUniform_besselPotential t)) := by
  simp only [besselPotential_eq_ofFrequency]
  rw [← quantizeFrequencyCLM_besselWeight (E := CoordinateSpace n) (V := V) t]
  exact quantizeUniformCLM_comp_quantizeFrequencyCLM (contDiff_besselWeight_smul_id t)
    (exists_norm_iteratedFDeriv_besselWeight_smul_id_le t) a ha

omit [CompleteSpace V] in
/-- **Composition with a frequency multiplier on the left.** For a smooth frequency coefficient
`b(ξ)` with the symbol estimates `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m' - k)` of some order `m'` and a symbol
`a` with compact spatial support, `b(D) ∘ Op(a) = Op(b # a)`, the quantization of a uniform symbol
which need not have compact spatial support. -/
theorem quantizeFrequencyCLM_comp_quantizeUniformCLM {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [CompleteSpace U] {m' : ℝ} {b : CoordinateSpace n → W →L[ℂ] U}
    (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - k) / 2))
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) :
    quantizeFrequencyCLM b ∘L quantizeUniformCLM a ha.isUniform =
      quantizeUniformCLM ((ofFrequency b hb hbound).sharp a ha)
        ((isUniform_ofFrequency hb hbound).sharp ha) := by
  rw [quantizeUniformCLM_sharp (isUniform_ofFrequency hb hbound) ha,
    quantizeUniformCLM_ofFrequency]

omit [CompleteSpace V] in
/-- **Composition with a Bessel multiplier on the left.** For a symbol `a` with compact spatial
support, `J^t ∘ Op(a)` is the quantization of the uniform symbol `⟨ξ / 2π⟩ ^ t # a` of order
`t + m`, which need not have compact spatial support. -/
theorem besselMultiplier_comp_quantizeUniformCLM {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    SchwartzMap.fourierMultiplierCLM W
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) ∘L
          quantizeUniformCLM a ha.isUniform =
      quantizeUniformCLM ((besselPotential t).sharp a ha)
        ((isUniform_besselPotential t).sharp ha) := by
  simp only [besselPotential_eq_ofFrequency]
  rw [← quantizeFrequencyCLM_besselWeight (E := CoordinateSpace n) (V := W) t]
  exact quantizeFrequencyCLM_comp_quantizeUniformCLM (contDiff_besselWeight_smul_id t)
    (exists_norm_iteratedFDeriv_besselWeight_smul_id_le t) ha

/-- The commutator with `J²` in the form `Op(a) ∘ J² = J² ∘ Op(a) + (2π)⁻² Op(c)`, where
`c = (Δ_x + 2i ⟪ξ, ∇_x⟫) a` and `Op(a) ∘ J²` is the quantization of `a ⟨ξ / 2π⟩²`. -/
theorem quantizeUniformCLM_comp_besselPotential_two (a : Symbol n V W m)
    (ha : a.IsUniform) :
    quantizeUniformCLM (a.comp (besselPotential 2)) (ha.comp (isUniform_besselPotential 2)) =
      SchwartzMap.fourierMultiplierCLM W
          (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) ∘L
        quantizeUniformCLM a ha +
        ((2 * π) ^ 2)⁻¹ • quantizeUniformCLM a.laplacianCommutator ha.laplacianCommutator := by
  ext1 u
  rw [← quantizeUniformCLM_comp_besselMultiplier a ha, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.comp_apply, besselMultiplier_two_quantizeUniformCLM, smul_apply]
  abel

end Uniform

end Symbol

end TauCeti
