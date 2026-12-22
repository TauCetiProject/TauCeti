/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.One

/-!
# Integer random variables of maximal span `d`

A measure `μ` on `ℤ` has maximal span `d`, carried by the coset `c + dℤ`, in the sense of
`MeasureTheory.Measure.HasMaximalSpan`. The affine change of variable `k ↦ (k - c) / d` sends such
a law to a law of maximal span one. This file states this reduction for an integer random variable
`X`: almost surely `X = c + d Y`, where the law of `Y = (X - c) / d` has maximal span one. It also
gives a criterion for maximal span `d` in terms of two atoms.

## Main results

* `hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero`, in the namespace
  `MeasureTheory.Measure`: a measure carried by `c + dℤ` with atoms at `k` and `k + d` has maximal
  span `d`.
* `MeasureTheory.Measure.HasMaximalSpan.aemeasurable_of_map`: an integer random variable whose law
  has a maximal span is almost everywhere measurable.
* `MeasureTheory.Measure.HasMaximalSpan.ae_eq_add_mul_sub_ediv_of_map`: `X = c + d ((X - c) / d)`
  almost surely.
* `MeasureTheory.Measure.HasMaximalSpan.hasMaximalSpanOne_map_sub_ediv_of_map`: the law of
  `(X - c) / d` has maximal span one.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §3.5: the definitions of a
  lattice law and its span before Example 3.5.1 (p. 161).
-/

public section

namespace MeasureTheory.Measure

variable {μ : Measure ℤ} {c : ℤ} {d : ℕ}

/-- A measure with atoms at `k` and `k + d`, carried by `c + dℤ` with `d > 0`, has maximal span
`d` on `c + dℤ`. -/
theorem hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero {k : ℤ}
    (hd : 0 < d) (hc : μ {j : ℤ | ¬ (d : ℤ) ∣ j - c} = 0) (hk : μ {k} ≠ 0)
    (hkd : μ {k + d} ≠ 0) : μ.HasMaximalSpan c d := by
  rw [hasMaximalSpan_iff_exists_measure_singleton_ne_zero]
  refine ⟨hd, ae_iff_of_countable.1 (ae_iff.2 hc), fun b h hdh ↦ ?_⟩
  -- A coset `b + hℤ` that contains both atoms gives `h ∣ d`.
  by_contra! hb
  have hdvd : (h : ℤ) ∣ d := by
    simpa only [sub_sub_sub_cancel_right, add_sub_cancel_left] using dvd_sub (hb _ hkd) (hb _ hk)
  exact absurd (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.1 hdvd)) (not_le.2 hdh)

/-- If a coset `c + hℤ` carries `μ`, then `μ`-almost every `k` is `c + h ((k - c) / h)`. -/
theorem ae_eq_add_mul_sub_ediv_of_measure_setOfPred_not_dvd_sub_eq_zero {h : ℤ}
    (hc : μ {k : ℤ | ¬ h ∣ k - c} = 0) : ∀ᵐ k ∂μ, k = c + h * ((k - c) / h) := by
  filter_upwards [ae_iff.2 hc] with k hk
  rw [Int.mul_ediv_cancel' hk, add_sub_cancel]

/-- An integer random variable `X` whose law has a maximal span is almost everywhere
measurable. -/
theorem HasMaximalSpan.aemeasurable_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℤ} (hX : (P.map X).HasMaximalSpan c d) : AEMeasurable X P :=
  -- The image of the law under `k ↦ (k - c) / d` has maximal span one.
  HasMaximalSpanOne.aemeasurable_of_map_map hX.hasMaximalSpanOne_map_sub_ediv

/-- If the law of an integer random variable `X` has maximal span `d` on `c + dℤ`, then
`X = c + d ((X - c) / d)` almost surely. -/
theorem HasMaximalSpan.ae_eq_add_mul_sub_ediv_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℤ} (hX : (P.map X).HasMaximalSpan c d) :
    ∀ᵐ ω ∂P, X ω = c + d * ((X ω - c) / d) :=
  ae_of_ae_map hX.aemeasurable_of_map
    (ae_eq_add_mul_sub_ediv_of_measure_setOfPred_not_dvd_sub_eq_zero
      (ae_iff.1 hX.ae_dvd_sub))

/-- **Reduction to span one, for a random variable.** If the law of an integer random variable
`X` has maximal span `d` on `c + dℤ`, then the law of `(X - c) / d` has maximal span one. -/
theorem HasMaximalSpan.hasMaximalSpanOne_map_sub_ediv_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℤ} (hX : (P.map X).HasMaximalSpan c d) :
    (P.map fun ω ↦ (X ω - c) / d).HasMaximalSpanOne := by
  have hY := hX.hasMaximalSpanOne_map_sub_ediv
  rwa [AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
    hX.aemeasurable_of_map, Function.comp_def] at hY

end MeasureTheory.Measure
