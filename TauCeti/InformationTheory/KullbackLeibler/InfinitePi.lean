/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.RenyiDivergence.InfinitePi
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Relative entropy of infinite product measures

Relative entropy is additive over infinite products of probability measures, for an arbitrary index
type:

`klDiv (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, klDiv (P i) (Q i)`,

where both sides may be infinite.

The partial sums are the relative entropies of the marginals over finitely many coordinates
(`TauCeti.klDiv_pi`), which are at most that of the products by data processing. Conversely, the
Rényi divergences of the products of orders `0 < α < 1` tend to their relative entropy as `α`
increases to `1`, and each of them is the sum over `i` of the Rényi divergences of the factors
(`TauCeti.renyiDiv_infinitePi`), which are at most their relative entropies.

## Main results

* `TauCeti.klDiv_infinitePi`: additivity over infinite products.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 28, p. 15, for the order `1`.

## Provenance

The statement is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, declaration
`renyiDiv_infinitePi`, at the order `1` and for countable products. The proof is different.
-/

public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **Additivity of relative entropy over infinite products** of probability measures, for an
arbitrary index type; both sides may be infinite. -/
theorem klDiv_infinitePi {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, klDiv (P i) (Q i) := by
  refine le_antisymm (le_of_tendsto tendsto_renyiDiv_nhdsLT_one ?_) ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    rw [renyiDiv_infinitePi P Q hα.1]
    exact tsum_le_tsum fun i ↦ renyiDiv_le_klDiv hα.1.le hα.2.le
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc ∑ i ∈ s, klDiv (P i) (Q i)
        = klDiv ((Measure.infinitePi P).map s.restrict)
            ((Measure.infinitePi Q).map s.restrict) := by
          rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, klDiv_pi]
          exact (Finset.sum_coe_sort s fun i ↦ klDiv (P i) (Q i)).symm
      _ ≤ klDiv (Measure.infinitePi P) (Measure.infinitePi Q) :=
          klDiv_map_le _ _ (Finset.measurable_restrict s)

end TauCeti
