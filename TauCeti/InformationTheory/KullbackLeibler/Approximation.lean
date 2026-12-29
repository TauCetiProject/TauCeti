/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Approximation
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Relative entropy as a limit along finer and finer observations

Let `g n : X → Y n` be measurable maps whose σ-algebras increase to the σ-algebra of `X`. For
probability measures `P` and `Q`, the relative entropies of the images converge to the relative
entropy:

`klDiv (P.map (g n)) (Q.map (g n)) → klDiv P Q`,

whether the limit is finite or not.

By data processing no term exceeds the limit. For the other inequality, the relative entropy of the
images is at least their Rényi divergence of any order `α < 1`, which converges to the Rényi
divergence of `P` and `Q` of order `α`; and that tends to `klDiv P Q` as `α` increases to `1`.

## Main results

* `TauCeti.tendsto_klDiv_map_of_iSup_comap_eq`: the convergence above.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 21, p. 13, for the order `1`.

## Provenance

The statement is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, declaration
`tendsto_renyiDiv_map_of_iSup_comap_eq`, at the order `1`. The proof is different.
-/

public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **Relative entropy is a limit along finer and finer observations.** If the σ-algebras generated
by the maps `g n` increase to the whole σ-algebra, then for probability measures `P` and
`Q` the relative entropies of the images of `P` and `Q` by `g n` converge to that of `P` and `Q`,
finite or not. -/
theorem tendsto_klDiv_map_of_iSup_comap_eq {X : Type*} [mX : MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Y : ℕ → Type*}
    [mY : ∀ n, MeasurableSpace (Y n)] {g : ∀ n, X → Y n}
    (hmono : Monotone fun n ↦ (mY n).comap (g n)) (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ klDiv (P.map (g n)) (Q.map (g n))) atTop (𝓝 (klDiv P Q)) := by
  -- The maps are measurable, since the σ-algebras they generate are below their supremum.
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_iff_comap_le.2 ((le_iSup (fun n ↦ (mY n).comap (g n)) n).trans_eq hsup)
  have (n : ℕ) : IsProbabilityMeasure (P.map (g n)) :=
    (Measure.isProbabilityMeasure_map_iff (hg n).aemeasurable).2 ‹_›
  have (n : ℕ) : IsProbabilityMeasure (Q.map (g n)) :=
    (Measure.isProbabilityMeasure_map_iff (hg n).aemeasurable).2 ‹_›
  refine tendsto_of_le_liminf_of_limsup_le (le_of_tendsto tendsto_renyiDiv_nhdsLT_one ?_)
    (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ klDiv_map_le P Q (hg n)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  rw [← (tendsto_renyiDiv_map_of_iSup_comap_eq hα.1 P Q hmono hsup).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ renyiDiv_le_klDiv hα.1.le hα.2.le)

end TauCeti
