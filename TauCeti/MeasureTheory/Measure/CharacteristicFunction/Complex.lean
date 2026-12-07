/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Finite measures on `ℂ` are determined by their real projections

Regard `ℂ` as a two-dimensional real inner product space. Every real linear functional on `ℂ` is
`z ↦ Re (w * z)` for some `w : ℂ`, and the characteristic function of a measure `μ` on `ℂ` at
`t` is the characteristic function at `1` of the image of `μ` under `z ↦ Re (conj t * z)`. So
two finite measures on `ℂ` agree as soon as all their real projections `Re (w * ·)` have the same
law. This is the measure-level Cramér–Wold device on `ℂ`. It identifies complex laws, such as
rotation-invariant laws, from the scalar laws of their real projections.

## Main results

* `MeasureTheory.Measure.ext_of_map_re_mul`: two finite measures on `ℂ` whose images under every
  real projection `z ↦ Re (w * z)` agree are equal.

## References

* H. Cramér and H. Wold, *Some theorems on distribution functions*, J. London Math. Soc. **11**
  (1936), 290–294.
-/

public section

open ComplexConjugate

namespace MeasureTheory.Measure

/-- **Cramér–Wold device on `ℂ`.** Two finite measures on `ℂ` are equal if, for every `w : ℂ`,
their images under the real projection `z ↦ Re (w * z)` agree. -/
theorem ext_of_map_re_mul {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : ℂ, μ.map (fun z ↦ (w * z).re) = ν.map (fun z ↦ (w * z).re)) : μ = ν := by
  refine ext_of_charFun (funext fun t ↦ ?_)
  -- The real inner product `⟪z, t⟫_ℝ` on `ℂ` is the projection `Re (conj t * z)`.
  have hinner : (fun z : ℂ ↦ inner ℝ z t) = fun z ↦ (conj t * z).re := by
    funext z
    rw [Complex.inner, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have key (ρ : Measure ℂ) : charFun ρ t = charFun (ρ.map fun z ↦ (conj t * z).re) 1 := by
    simpa [hinner] using charFun_map_eq_charFun_map_inner_one (μ := ρ) aemeasurable_id t
  rw [key μ, key ν, h]

end MeasureTheory.Measure
