/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
import TauCeti.InformationTheory.RenyiDivergence.InfinitePi

/-!
# Relative entropy of infinite product measures

Relative entropy is additive over infinite products of probability measures, for an arbitrary index
type:

`klDiv (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, klDiv (P i) (Q i)`,

where both sides may be infinite.

This is the order `1` of the additivity of the Rényi divergence over infinite products
(`TauCeti.renyiDiv_infinitePi`).

## Main results

* `TauCeti.klDiv_infinitePi`: additivity over infinite products.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 28, p. 15, for the order `1`.

## Provenance

The statement is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, declaration
`renyiDiv_infinitePi`, at the order `1` and for countable products.
-/

public section

open InformationTheory MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **Additivity of relative entropy over infinite products** of probability measures, for an
arbitrary index type; both sides may be infinite. -/
theorem klDiv_infinitePi {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, klDiv (P i) (Q i) := by
  simpa only [Measure.renyiDiv_one] using renyiDiv_infinitePi P Q one_pos

end TauCeti
