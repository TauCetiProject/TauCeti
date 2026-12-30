/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.RenyiDivergence.Approximation
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Prod
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Process.Filtration.PiFinset

/-!
# Additivity of the Rényi divergence over infinite products

For families `P`, `Q` of probability measures indexed by an arbitrary type and an order `α > 0`,

`renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, renyiDiv α (P i) (Q i)`,

where both sides may be infinite. For `0 < α < 1` the divergence is infinite exactly when the
products are mutually singular, so this is a quantitative form of the divergent half of Kakutani's
dichotomy.

The divergence of the products bounds the divergence over any finite set of coordinates, which is
the partial sum (`TauCeti.renyiDiv_pi`), by data processing. This gives `≥` for every real order.
For a countable index type the finite sets of coordinates can be taken increasing, the σ-algebras
they generate increase to the product σ-algebra, and
`TauCeti.tendsto_renyiDiv_map_of_iSup_comap_eq` gives equality. For a general
index type and `α ≠ 1`, if the sum is finite then all but countably many factors agree, and the
coordinates where they agree contribute nothing. At the order `1` both sides are `0`, the
conventional value of `renyiDiv`.

## Main results

* `TauCeti.tsum_renyiDiv_le_renyiDiv_infinitePi`: the inequality `≥`, for every real order.
* `TauCeti.renyiDiv_infinitePi`: the equality, for `α > 0`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 28, p. 15.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, for countable products. The
statement for an arbitrary index type is new here.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- The Rényi divergence of the marginals of two infinite products over a finite set of coordinates
is the sum of the divergences of the factors. -/
private lemma renyiDiv_map_restrict_infinitePi (α : ℝ) (s : Finset ι) :
    renyiDiv α ((Measure.infinitePi P).map s.restrict) ((Measure.infinitePi Q).map s.restrict) =
      ∑ i ∈ s, renyiDiv α (P i) (Q i) := by
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, renyiDiv_pi]
  exact Finset.sum_coe_sort s fun i ↦ renyiDiv α (P i) (Q i)

/-- The Rényi divergences of the factors sum to at most the Rényi divergence of the infinite
products, for an arbitrary index type and every real order. For `α > 0` this is an equality, see
`TauCeti.renyiDiv_infinitePi`. -/
theorem tsum_renyiDiv_le_renyiDiv_infinitePi (α : ℝ) :
    ∑' i, renyiDiv α (P i) (Q i) ≤ renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← renyiDiv_map_restrict_infinitePi]
  exact renyiDiv_map_le α _ _ (Finset.measurable_restrict s).aemeasurable
    (Finset.measurable_restrict s).aemeasurable

/-- Additivity of the Rényi divergence over countable products; the index type is arbitrary in
`renyiDiv_infinitePi`. -/
private lemma renyiDiv_infinitePi_of_countable [Countable ι] {α : ℝ} (hα : 0 < α) :
    renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, renyiDiv α (P i) (Q i) := by
  obtain ⟨s, hs, hs'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  have hcover (i : ι) : ∃ n, i ∈ s n :=
    (hs'.eventually (eventually_finset_mem_atTop i)).exists
  -- The divergence over the coordinates in `s n` tends to the divergence of the products, and is
  -- the partial sum over `s n`.
  have h := tendsto_renyiDiv_map_of_iSup_comap_eq hα (Measure.infinitePi P) (Measure.infinitePi Q)
    (g := fun n ↦ (s n).restrict)
    (fun _ _ hmn ↦ Filtration.piFinset.mono (hs hmn)) (Filtration.iSup_piFinset_eq_pi hcover)
  simp_rw [renyiDiv_map_restrict_infinitePi] at h
  exact tendsto_nhds_unique h (CompleteLattice.summable.hasSum.comp hs')

/-- **Additivity of the Rényi divergence over infinite products** of probability measures, for an
arbitrary index type and an order `α > 0`; both sides may be infinite (cf. van Erven and Harremoës,
Theorem 28).

At the order `1`, where `renyiDiv` takes the conventional value `0`, see `TauCeti.klDiv_infinitePi`
for the relative entropy. The order `0` is excluded because the divergence `-log Q(p > 0)` of
order `0` of the source is not additive over infinite products. -/
theorem renyiDiv_infinitePi {α : ℝ} (hα : 0 < α) :
    renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' i, renyiDiv α (P i) (Q i) := by
  classical
  refine le_antisymm ?_ (tsum_renyiDiv_le_renyiDiv_infinitePi P Q α)
  by_cases hsum : ∑' i, renyiDiv α (P i) (Q i) = ∞
  · rw [hsum]
    exact le_top
  rcases eq_or_ne α 1 with rfl | hα1
  · simp [renyiDiv_one]
  -- The sum is finite, so only countably many factors differ. Split both products into the block of
  -- these coordinates and the block of the others, on which the two products agree.
  let T : Set ι := Function.support fun i ↦ renyiDiv α (P i) (Q i)
  have : Countable T := (Summable.countable_support_ennreal hsum).to_subtype
  let e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ T)
  have hmap (R : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (R i)] :=
    (measurePreserving_piEquivPiSubtypeProd_infinitePi R (· ∈ T)).symm.map_eq
  have hcompl : (fun i : {i // i ∉ T} ↦ P i) = fun i : {i // i ∉ T} ↦ Q i :=
    funext fun i ↦ (renyiDiv_eq_zero_iff hα hα1).1 (Function.notMem_support.1 i.property)
  rw [← hmap P, ← hmap Q]
  refine (renyiDiv_map_le α _ _ e.symm.measurable.aemeasurable
    e.symm.measurable.aemeasurable).trans ?_
  rw [renyiDiv_prod, hcompl, renyiDiv_self, add_zero]
  exact ((renyiDiv_infinitePi_of_countable (fun i : T ↦ P i) (fun i : T ↦ Q i) hα).trans
    (tsum_subtype_support fun i ↦ renyiDiv α (P i) (Q i))).le

end TauCeti
