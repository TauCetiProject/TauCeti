/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import TauCeti.InformationTheory.RenyiDivergence.Prod

/-!
# Relative entropy of product measures

Relative entropy tensorizes over finite products of probability measures:
`klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i)`. In particular the relative
entropy between the laws of `n` independent observations from `P` and from `Q` is
`n * klDiv P Q`, the form used in minimax lower bounds for samples of size `n`.

This is the order `1` of the additivity of the Rényi divergence over finite products
(`TauCeti.renyiDiv_pi`).

Infinite products are in `TauCeti.InformationTheory.KullbackLeibler.InfinitePi`.

## Main statements

* `TauCeti.klDiv_pi`: tensorization over a finite index type, for dependent products.
* `MeasureTheory.Measure.klDiv_pi_const`: `klDiv (P^n) (Q^n) = n * klDiv P Q`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Section 2.4,
  property (iii) of the Kullback divergence, p. 85.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace TauCeti

/-- **Tensorization** of relative entropy over finite products of probability measures. -/
theorem klDiv_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i) := by
  simpa only [Measure.renyiDiv_one] using renyiDiv_pi 1 P Q

end TauCeti

namespace MeasureTheory.Measure

/-- Relative entropy between the laws of `n` independent observations from `P` and from `Q`:
`klDiv (P^n) (Q^n) = n * klDiv P Q`. -/
theorem klDiv_pi_const {X : Type*} [MeasurableSpace X] {n : ℕ} (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) = n * klDiv P Q := by
  simp [TauCeti.klDiv_pi]

end MeasureTheory.Measure
