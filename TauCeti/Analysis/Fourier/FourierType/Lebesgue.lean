/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Lebesgue

/-!
# Fourier type of Lebesgue spaces

For conjugate exponents `p, q` and `p ≤ r ≤ q`, the scalar Lebesgue space `Lʳ(μ)` has Fourier
bound `1` at `(p, q)` on every finite-dimensional real inner product space. The measure `μ` is
arbitrary. At `p = 1`, the bound holds for every Banach fibre, including `r = ∞`.

For `p > 1`, apply `ContinuousLinearMap.hasTensorExtension_Lp` to the scalar Fourier operator.
The two mixed-norm interchanges in that construction preserve its norm bound. The elementary
tensor formula identifies the resulting operator with the Bochner Fourier integral on
`L¹ ∩ Lᵖ`, by `TauCeti.fourierBound_iff_hasTensorExtension`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4 (Fourier type of Lebesgue spaces).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace α]
  {μ : Measure α} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Fourier type of `Lʳ`.** For conjugate exponents `p, q` and `p ≤ r ≤ q`, the scalar
Lebesgue space `Lʳ(μ)` has Fourier bound `1` at `(p, q)`, for any measure `μ`. In particular
`‖𝓕 f‖_{L^q(V; Lʳ(μ))} ≤ ‖f‖_{Lᵖ(V; Lʳ(μ))}` on `L¹ ∩ Lᵖ`. -/
theorem fourierBound_Lp (hpr : p ≤ r) (hrq : r ≤ q) (hpq : p⁻¹ + q⁻¹ = 1) :
    FourierBound (Lp ℂ r μ) V p q 1 := by
  have : p.HolderConjugate q := ENNReal.holderTriple_iff p q 1 |>.2 (by rwa [inv_one])
  by_cases hp : p = 1
  · have hq : q = ∞ := by simpa [hp] using hpq
    subst p q
    exact fourierBound_one_top
  have hp₂ : p ≤ 2 := by
    by_contra h
    exact h ((hpr.trans hrq).trans (ENNReal.HolderConjugate.le_two (le_of_not_ge h)))
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp
  obtain ⟨T, hT, hTF⟩ := fourierBound_iff.1 (fourierBound_complex (V := V) hp₂ hpq)
  exact (fourierBound_iff_hasTensorExtension hp_top hTF).2
    ⟨T.hasTensorExtension_Lp μ hpr hrq hq_top,
      (T.norm_tensorExtension_Lp_le hpr hrq hq_top).trans hT⟩

end TauCeti
