/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Configuration
public import TauCeti.MeasureTheory.Measure.PointMeasure.Finset
import TauCeti.Data.Fintype.Card.Embedding

/-!
# The point measure of a finite tuple

The point measure `TauCeti.PointMeasure.ofTuple x = ∑_{i < n} δ_{x i}` of a tuple
`x : Fin n → S` has underlying measure `TauCeti.configurationMeasure ⟨n, x⟩`; a point repeated
in the tuple keeps its multiplicity. On a measurable set its count is the number of entries of
the tuple in the set, and reindexing the tuple by a bijection does not change it. For measurable
singletons the mass of `{a}` is the number of indices `i` with `x i = a`, so the point measure of
a tuple is simple exactly when the tuple is injective. The point measure `ofFinset s` of a finite
set is the point measure of any enumeration of `s`. For pairwise disjoint measurable windows
`B j`, the factorial count moment of `ofTuple x` counts the injective choices `a` of labels
whose `p`th point `x (a p)` lies in the window `B (c p)`.

## Main definitions

* `TauCeti.PointMeasure.ofTuple`: the point measure `∑_{i < n} δ_{x i}` of a tuple.

## Main statements

* `TauCeti.PointMeasure.toMeasure_ofTuple`: the underlying measure is `configurationMeasure`.
* `TauCeti.PointMeasure.ofTuple_eq_sum_map_dirac`: the point measure as a sum over the multiset of
  entries of the tuple.
* `TauCeti.PointMeasure.count_ofTuple`: the count on a measurable set is the number of entries of
  the tuple in the set.
* `TauCeti.PointMeasure.ofTuple_comp_equiv`: reindexing the tuple by a bijection does not change
  its point measure.
* `TauCeti.PointMeasure.isSimple_ofTuple_iff`: for measurable singletons, the point measure of a
  tuple is simple exactly when the tuple is injective.
* `TauCeti.PointMeasure.ofTuple_equivFin_symm`: the point measure of an enumeration of a finite
  set is the point measure of the set.
* `TauCeti.PointMeasure.measurable_ofTuple`: the point measure of a tuple depends measurably on
  the tuple.
* `TauCeti.PointMeasure.factorialCountMoment_ofTuple`: for pairwise disjoint measurable windows,
  the factorial count moment is the number of injective label choices `a` with
  `x (a p) ∈ B (c p)`.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, (4.4), p. 28.
* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 1.12, p. 27.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The point measure `∑_{i < n} δ_{x i}` of a tuple `x : Fin n → S`, keeping a repeated point
with its multiplicity. -/
def ofTuple {n : ℕ} (x : Fin n → S) : PointMeasure S :=
  ∑ i, PointMeasure.dirac (x i)

/-- The point measure of a tuple is the superposition of the Dirac point measures at its
entries. -/
theorem ofTuple_def {n : ℕ} (x : Fin n → S) : ofTuple x = ∑ i, PointMeasure.dirac (x i) := (rfl)

/-- The point measure of a tuple is the sum of the Dirac point measures over the multiset of its
entries. -/
theorem ofTuple_eq_sum_map_dirac {n : ℕ} (x : Fin n → S) :
    ofTuple x = ((Finset.univ.val.map x).map PointMeasure.dirac).sum := by
  rw [ofTuple_def, Multiset.map_map, Finset.sum_eq_multiset_sum]
  simp only [Function.comp_def]

/-- The underlying measure of the point measure of a tuple is the measure of the
configuration. -/
@[simp, norm_cast]
theorem toMeasure_ofTuple {n : ℕ} (x : Fin n → S) :
    (ofTuple x : Measure S) = configurationMeasure ⟨n, x⟩ := by
  simp [ofTuple_def, configurationMeasure_def]

/-- The empty tuple has the zero point measure. -/
@[simp]
theorem ofTuple_zero (x : Fin 0 → S) : ofTuple x = 0 :=
  ext (by simp)

/-- Adding a point `a` in front of a tuple superposes `δ_a`. -/
theorem ofTuple_cons {n : ℕ} (a : S) (x : Fin n → S) :
    ofTuple (Fin.cons a x : Fin (n + 1) → S) = PointMeasure.dirac a + ofTuple x :=
  ext (by simp [configurationMeasure_cons])

/-- The count of the point measure of a tuple `x` on a measurable set `A` is the number of
indices `i` with `x i ∈ A`. -/
theorem count_ofTuple {n : ℕ} (x : Fin n → S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    (ofTuple x).count A = (Finset.univ.filter fun i ↦ x i ∈ A).card := by
  rw [count_eq_iff, toMeasure_ofTuple, configurationMeasure_apply x hA, ENat.toENNReal_coe]

/-- The total count of the point measure of a tuple of length `n` is `n`. -/
@[simp]
theorem count_univ_ofTuple {n : ℕ} (x : Fin n → S) : (ofTuple x).count univ = n := by
  rw [count_eq_iff, toMeasure_ofTuple, configurationMeasure_univ, ENat.toENNReal_coe]

/-- Reindexing a tuple by a bijection does not change its point measure. -/
theorem ofTuple_comp_equiv {m n : ℕ} (x : Fin n → S) (e : Fin m ≃ Fin n) :
    ofTuple (x ∘ e) = ofTuple x :=
  ext (by simp only [toMeasure_ofTuple, configurationMeasure_comp_equiv])

/-- For measurable singletons, the point measure of a tuple `x` is simple exactly when `x` is
injective. -/
theorem isSimple_ofTuple_iff [MeasurableSingletonClass S] {n : ℕ} (x : Fin n → S) :
    (ofTuple x).IsSimple ↔ Function.Injective x := by
  classical
  simp only [isSimple_def, toMeasure_ofTuple, configurationMeasure_apply_singleton,
    Nat.cast_le_one, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hij ↦ h (x j) i hij j rfl, fun h a i hi j hj ↦ h (hi.trans hj.symm)⟩

/-- The point measure of an enumeration of a finite set `s` is the point measure of `s`. -/
theorem ofTuple_equivFin_symm (s : Finset S) :
    ofTuple (fun i ↦ (s.equivFin.symm i : S)) = ofFinset s := by
  ext1
  rw [toMeasure_ofTuple, toMeasure_ofFinset, configurationMeasure_def, ← Finset.sum_coe_sort s]
  exact s.equivFin.symm.sum_comp fun y : s ↦ Measure.dirac (y : S)

/-- The point measure of a tuple depends measurably on the tuple. -/
@[fun_prop]
theorem measurable_ofTuple {n : ℕ} : Measurable (ofTuple : (Fin n → S) → PointMeasure S) := by
  refine measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  simp only [toMeasure_ofTuple, configurationMeasure_def, _root_.sum_apply,
    Measure.dirac_apply' _ hA]
  refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
  exact ((measurable_one (α := ℝ≥0∞)).indicator hA).comp (measurable_pi_apply i)

open Function in
/-- For pairwise disjoint measurable windows, the factorial count moment of the point measure
`∑ᵢ δ_{xᵢ}` of a tuple counts the injective choices `a` of labels with `x (a p) ∈ B (c p)`. -/
theorem factorialCountMoment_ofTuple {κ : Type*} [Fintype κ] [DecidableEq κ] {n k : ℕ}
    {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j)) (hd : Pairwise (Disjoint on B))
    (c : Fin k → κ) (x : Fin n → S) :
    (ofTuple x).factorialCountMoment B c =
      ∑ a : Fin k ↪ Fin n, (univ.pi fun p ↦ B (c p)).indicator 1 (x ∘ a) := by
  classical
  simp only [factorialCountMoment_def, count_ofTuple _ (hB _), ENat.toNat_natCast]
  rw [← Nat.cast_prod, ← card_filter_embedding_forall_mem_eq_prod_descFactorial hd x c,
    Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : ∀ p, x (a p) ∈ B (c p) <;> simp [h]

end TauCeti.PointMeasure
