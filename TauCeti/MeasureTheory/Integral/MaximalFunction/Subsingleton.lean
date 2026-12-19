/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# The maximal function on a space with at most one point

On a space with at most one point every ball of positive radius is the whole space, so every
average of `‖f‖ₑ` defining the centred Hardy–Littlewood maximal function
(`TauCeti.maximalFunction`) is the value of `‖f‖ₑ` at the point, provided the measure is nonzero
and finite. Then `M f = ‖f‖ₑ` (`TauCeti.maximalFunction_of_subsingleton`).

There the strong type `(p, p)` maximal inequality holds with equality for every `p`
(`TauCeti.lintegral_rpow_maximalFunction_of_subsingleton`), and `1` is the least constant for
which it holds (`TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_subsingleton`).

This is the situation of the zero-dimensional real normed space, where an additive Haar measure
is a nonzero finite measure on a single point (`Module.finrank_zero_iff`). So `M f = ‖f‖ₑ` there
too, and the strong type inequality holds with equality and least constant `1`
(`TauCeti.lintegral_rpow_maximalFunction_of_finrank_eq_zero`,
`TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_finrank_eq_zero`). The constant
`TauCeti.maximalFunctionConst n p` of the general inequality
`TauCeti.lintegral_rpow_maximalFunction_le` is a bound and not the optimal constant: in dimension
`n = 0` at `p = 2` it is `2 · 2 · 2 / 1 · 4⁰ = 8` (`TauCeti.maximalFunctionConst_zero_two`), eight
times the optimal constant.

## Main declarations

* `TauCeti.maximalFunction_of_subsingleton`: `M f = ‖f‖ₑ` on a space with at most one point.
* `TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_subsingleton`: the optimal constant
  of the strong type `(p, p)` inequality on such a space is `1`.
* `TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_finrank_eq_zero`: the same in
  dimension `0`.
* `TauCeti.maximalFunctionConst_zero_two`: the general constant at `n = 0`, `p = 2` is `8`.

## References

* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter I, §1.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal

section Subsingleton

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {μ : Measure X}
  [IsFiniteMeasure μ] [NeZero μ]

/-- **The maximal function on a space with at most one point** is the extended norm of the
function, for a nonzero finite measure: every ball of positive radius is the whole space, and the
average of `‖f‖ₑ` over it is the value at the point. -/
@[simp]
theorem maximalFunction_of_subsingleton [Subsingleton X] (f : X → F) (x : X) :
    maximalFunction μ f x = ‖f x‖ₑ := by
  have havg : ∀ r > 0, ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ = ‖f x‖ₑ := fun r hr => by
    have hball : ball x r = univ :=
      eq_univ_of_forall fun y => by simpa [Subsingleton.elim y x] using hr
    have hf : (fun y => ‖f y‖ₑ) = fun _ => ‖f x‖ₑ :=
      funext fun y => by rw [Subsingleton.elim y x]
    rw [hball, hf, Measure.restrict_univ, laverage_const]
  exact le_antisymm (maximalFunction_le fun r hr => (havg r hr).le)
    ((havg 1 one_pos).ge.trans (setLAverage_le_maximalFunction μ f x one_pos))

/-- **The strong type `(p, p)` maximal inequality on a space with at most one point holds with
equality**, for every exponent `p` and a nonzero finite measure:
`∫⁻ (M f) ^ p ∂μ = ∫⁻ ‖f‖ₑ ^ p ∂μ`. -/
theorem lintegral_rpow_maximalFunction_of_subsingleton [Subsingleton X] (f : X → F) (p : ℝ) :
    ∫⁻ x, maximalFunction μ f x ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  simp only [maximalFunction_of_subsingleton]

/-- **The optimal constant of the maximal inequality on a space with at most one point is `1`**,
for a nonzero finite measure. For every exponent `p`, the least `C` with
`∫⁻ (M f) ^ p ≤ C ∫⁻ ‖f‖ₑ ^ p` for every real function `f` is `1`. The constant is attained by
equality, and the constant function `1`, whose integral is the finite nonzero mass of the space,
shows that no smaller constant works. -/
theorem isLeast_setOf_lintegral_rpow_maximalFunction_le_of_subsingleton [Subsingleton X] (p : ℝ) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ, ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ} 1 := by
  refine ⟨fun f => by rw [one_mul, lintegral_rpow_maximalFunction_of_subsingleton], ?_⟩
  intro C hC
  have h := hC fun _ => 1
  simp only [lintegral_rpow_maximalFunction_of_subsingleton, eNorm_one, ENNReal.one_rpow,
    lintegral_const, one_mul] at h
  exact (ENNReal.mul_le_mul_iff_left (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
    (measure_ne_top μ univ)).1 (by rwa [one_mul])

end Subsingleton

section ZeroDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [ENorm F] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The strong type `(p, p)` maximal inequality in dimension zero holds with equality**, for every
exponent `p`: `∫⁻ (M f) ^ p ∂μ = ∫⁻ ‖f‖ₑ ^ p ∂μ`. The space is a single point, and an additive Haar
measure on it is nonzero and finite, so this is
`TauCeti.lintegral_rpow_maximalFunction_of_subsingleton`. -/
theorem lintegral_rpow_maximalFunction_of_finrank_eq_zero (hE : finrank ℝ E = 0) (f : E → F)
    (p : ℝ) : ∫⁻ x, maximalFunction μ f x ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  have : Subsingleton E := Module.finrank_zero_iff.1 hE
  lintegral_rpow_maximalFunction_of_subsingleton f p

/-- **The optimal constant of the maximal inequality in dimension zero is `1`.** For every
exponent `p`, the least `C` with `∫⁻ (M f) ^ p ≤ C ∫⁻ ‖f‖ₑ ^ p` for every real function `f` is `1`
(`TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_subsingleton`). For `1 < p`, where
`TauCeti.lintegral_rpow_maximalFunction_le` applies, its general constant
`TauCeti.maximalFunctionConst 0 p` is a bound for it; at `p = 2` that constant is `8`
(`TauCeti.maximalFunctionConst_zero_two`). -/
theorem isLeast_setOf_lintegral_rpow_maximalFunction_le_of_finrank_eq_zero (hE : finrank ℝ E = 0)
    (p : ℝ) :
    IsLeast {C : ℝ≥0∞ | ∀ f : E → ℝ, ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ} 1 :=
  have : Subsingleton E := Module.finrank_zero_iff.1 hE
  isLeast_setOf_lintegral_rpow_maximalFunction_le_of_subsingleton p

end ZeroDimensional

/-- **The constant of the strong type `(2, 2)` maximal inequality in dimension zero** is
`2 · 2 · 2 ^ 1 / 1 · 4 ^ 0 = 8`. It bounds the optimal constant `1` of that dimension
(`TauCeti.isLeast_setOf_lintegral_rpow_maximalFunction_le_of_finrank_eq_zero`) and is not equal to
it. -/
theorem maximalFunctionConst_zero_two : maximalFunctionConst 0 2 = 8 := by
  rw [maximalFunctionConst_def]
  norm_num

end TauCeti
