/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
public import TauCeti.Analysis.Pseudodifferential.UniformSobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Frequency multipliers are not compact on the whole space

A coefficient `b(ξ)` depending only on the frequency quantizes to the Fourier multiplier `b(D)`
(`TauCeti.quantizeFrequencyCLM`), which commutes with translations
(`TauCeti.quantizeFrequencyCLM_compSubConstCLM`). On a nonzero space no nonzero operator
commuting with translations extends to a compact operator between Bessel-potential spaces
(`BesselPotentialSpace.not_isCompactOperator_of_comp_eq`), so **no extension
`H^{s,p} → H^{r,q}` of a nonzero Fourier multiplier is compact**, whatever the orders and
exponents (`TauCeti.not_isCompactOperator_of_comp_eq_quantizeFrequencyCLM`). In the symbol
calculus this applies to every nonzero frequency-only symbol
(`TauCeti.Symbol.not_isCompactOperator_of_comp_eq_quantizeUniformCLM_ofFrequency`).

The case of a nonzero Schwartz coefficient `f(ξ)` separates smoothing from compactness. Its symbol
is uniformly smoothing (`TauCeti.Symbol.isUniformlySmoothing_ofSchwartzFrequency`), so `f(D)` is
bounded from `H^t` to `H^s` for all real `t` and `s`. For a scalar coefficient, `f(D)` is the
convolution with a Schwartz function (`TauCeti.quantizeFrequencyCLM_smul_id` and
`SchwartzMap.fourierMultiplierCLM_eq_convolution`), so its kernel is smooth. Still none of these
operators is compact
(`TauCeti.Symbol.exists_comp_eq_quantizeUniformCLM_ofSchwartzFrequency_and_not_isCompactOperator`).
Compact spatial support is one localization that makes a smoothing operator compact between
Sobolev spaces (`TauCeti.Symbol.IsSmoothing.exists_isCompactOperator_quantizeSobolev`). Without
some decay in the spatial variable, as for these translation-invariant examples, compactness
fails: on a noncompact base a smooth kernel does not by itself give a compact operator.

## Main results

* `TauCeti.not_isCompactOperator_of_comp_eq_quantizeFrequencyCLM`: an extension
  `H^{s,p} → H^{r,q}` of the Fourier multiplier of a nonzero coefficient is not compact.
* `TauCeti.Symbol.not_isCompactOperator_of_comp_eq_quantizeUniformCLM_ofFrequency`: the same for
  the quantization of a nonzero frequency-only symbol.
* `TauCeti.Symbol.exists_comp_eq_quantizeUniformCLM_ofSchwartzFrequency_and_not_isCompactOperator`:
  the quantization of a nonzero Schwartz frequency coefficient extends to a bounded operator
  `H^t → H^s` for all real `t` and `s`, and this extension is not compact.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §3.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (Rellich's theorem, and its failure on the whole space).
-/

public section

noncomputable section

open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff

namespace TauCeti

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {s r : ℝ}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Fourier multipliers are not compact on the whole space.** On a nonzero space `E`, let `b` be
a nonzero coefficient of temperate growth. No continuous linear map
`T : H^{s,p}(E, V) → H^{r,q}(E, W)` extending the Fourier multiplier `b(D)` from Schwartz
functions is a compact operator, for any real orders `s`, `r` and exponents `1 ≤ p, q ≤ ∞`. -/
theorem not_isCompactOperator_of_comp_eq_quantizeFrequencyCLM [Nontrivial E] {b : E → V →L[ℂ] W}
    (hb : b.HasTemperateGrowth) (hb0 : b ≠ 0) {T : H^{s, p}(E, V) →L[ℂ] H^{r, q}(E, W)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM s p =
      SchwartzMap.toBesselPotentialSpaceCLM r q ∘L quantizeFrequencyCLM b) :
    ¬IsCompactOperator T :=
  BesselPotentialSpace.not_isCompactOperator_of_comp_eq
    (mt (quantizeFrequencyCLM_eq_zero_iff hb).1 hb0)
    (fun a u ↦ quantizeFrequencyCLM_compSubConstCLM u a) hT

end Multiplier

namespace Symbol

variable {n : ℕ} [Nontrivial (CoordinateSpace n)]

section Frequency

variable {m s r : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- **Frequency-only symbols do not quantize to compact operators.** In positive dimension, let
`b(ξ)` be a nonzero frequency-only symbol of order `m` (`TauCeti.Symbol.ofFrequency`). No
continuous linear map `T : H^{s,p} → H^{r,q}` extending its quantization from Schwartz functions
is a compact operator, for any real orders `s`, `r` and exponents `1 ≤ p, q ≤ ∞`. -/
theorem not_isCompactOperator_of_comp_eq_quantizeUniformCLM_ofFrequency
    {b : CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))
    (hb0 : b ≠ 0)
    {T : H^{s, p}(CoordinateSpace n, V) →L[ℂ] H^{r, q}(CoordinateSpace n, W)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM s p =
      SchwartzMap.toBesselPotentialSpaceCLM r q ∘L
        quantizeUniformCLM (ofFrequency b hb hbound) (isUniform_ofFrequency hb hbound)) :
    ¬IsCompactOperator T := by
  rw [quantizeUniformCLM_ofFrequency] at hT
  exact not_isCompactOperator_of_comp_eq_quantizeFrequencyCLM
    (Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hb hbound) hb0 hT

end Frequency

section SchwartzFrequency

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A uniformly smoothing operator need not be compact.** In positive dimension, let `f(ξ)` be a
nonzero Schwartz frequency coefficient, a symbol of every order `m`
(`TauCeti.Symbol.ofSchwartzFrequency`). For all real orders `t` and `s`, its quantization `f(D)`
extends from Schwartz functions to a bounded operator `T : H^t → H^s` between complex Hilbert
fibres, and `T` is not a compact operator. -/
theorem exists_comp_eq_quantizeUniformCLM_ofSchwartzFrequency_and_not_isCompactOperator
    (m : ℝ) (f : 𝓢(CoordinateSpace n, V →L[ℂ] W)) (hf : f ≠ 0) (t s : ℝ) :
    ∃ T : H^{t}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, W),
      T ∘L SchwartzMap.toBesselPotentialSpaceCLM t 2 =
          SchwartzMap.toBesselPotentialSpaceCLM s 2 ∘L
            quantizeUniformCLM (ofSchwartzFrequency m f) (isUniform_ofSchwartzFrequency m f) ∧
        ¬IsCompactOperator T := by
  obtain ⟨T, hT⟩ := SchwartzMap.hasSobolevExtension_iff.mp
    ((isUniformlySmoothing_ofSchwartzFrequency m f).hasSobolevExtension_quantizeUniformCLM t s)
  refine ⟨T, hT, ?_⟩
  rw [quantizeUniformCLM_ofSchwartzFrequency] at hT
  exact not_isCompactOperator_of_comp_eq_quantizeFrequencyCLM f.hasTemperateGrowth
    (fun h ↦ hf (SchwartzMap.ext (congrFun h))) hT

end SchwartzFrequency

end Symbol

end TauCeti
