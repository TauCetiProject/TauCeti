/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.Data.Fintype.Card.Embedding

/-!
# Factorial powers of point measures

The `n`th factorial power `ξ⁽ⁿ⁾` of a point measure `ξ` (`MeasureTheory.Measure.factorialMeasure`)
counts the ordered `n`-tuples of distinct points of `ξ`, a point of mass `m` counting as `m`
separate points. On a product `B_{c 0} × ⋯ × B_{c (n - 1)}` of disjoint windows of finite mass it is
the factorial count moment `∏ⱼ ξ(Bⱼ)^{(nⱼ)}` (`TauCeti.PointMeasure.factorialCountMoment`), where
`nⱼ` is the number of indices `i` with `c i = j`: the `nⱼ` entries in the window `Bⱼ` are an
injective tuple of the `ξ(Bⱼ)` points there. This identity is what turns the factorial moment
measures `B ↦ 𝔼 N⁽ⁿ⁾(B)` of a point process into the factorial moments of its counts.

The proof restricts `ξ` to the union `W` of the windows, which is a finite integer-valued measure
and hence, on a standard Borel space, a finite sum of point masses; the factorial powers commute
with the restriction to `Wⁿ`, and the injective tuples into disjoint windows are counted cell by
cell.

## Main statements

* `TauCeti.PointMeasure.factorialMeasure_pi_eq_factorialCountMoment`: on products of disjoint
  measurable windows of finite mass, the factorial power of a point measure is the factorial
  count moment.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.6)–(4.7), p. 28.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Finset

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- **Factorial powers on disjoint windows.** On the product `B_{c 0} × ⋯ × B_{c (n - 1)}` of
pairwise disjoint measurable windows of finite mass, the `n`th factorial power of an s-finite point
measure `ξ` on a standard Borel space is the factorial count moment `∏ⱼ ξ(Bⱼ)^{(nⱼ)}`, where `nⱼ` is
the number of indices `i` with `c i = j`. Disjointness is needed: for `ξ = 3δ_a + δ_b`,
`ξ⁽²⁾({a, b} × {a}) = 9` while `ξ({a, b}) ξ({a}) = 12`. -/
theorem factorialMeasure_pi_eq_factorialCountMoment [StandardBorelSpace S]
    (ξ : PointMeasure S) [SFinite (ξ : Measure S)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ j, (ξ : Measure S) (B j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint B)) {n : ℕ} (c : Fin n → κ) :
    (ξ : Measure S).factorialMeasure n (univ.pi fun i ↦ B (c i)) =
      ξ.factorialCountMoment B c := by
  classical
  have hW : MeasurableSet (⋃ j, B j) := .iUnion hB
  have : IsFiniteMeasure ((ξ : Measure S).restrict (⋃ j, B j)) :=
    isFiniteMeasure_restrict.2 ((measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun j _ ↦ (hfin j).lt_top)).ne
  obtain ⟨k, x, hx⟩ :=
    (ξ.isIntegerValued.restrict (A := ⋃ j, B j)).exists_eq_sum_fin_dirac
  -- the window `B j` holds the points `x a` with `a` in the cell `t j`
  let t (j : κ) : Finset (Fin k) := {a | x a ∈ B j}
  have ht : Pairwise (Function.onFun Disjoint t) := fun j j' hjj' ↦
    Finset.disjoint_filter.2 fun a _ h h' ↦ Set.disjoint_left.1 (hd hjj') h h'
  have hcount (j : κ) : (ξ.count (B j)).toNat = #(t j) := by
    have h : ((ξ.count (B j) : ℕ∞) : ℝ≥0∞) = ((#(t j) : ℕ) : ℕ∞) := by
      rw [coe_count, ← Measure.restrict_eq_self _ (subset_iUnion B j), hx, ENat.toENNReal_coe]
      simp [Measure.dirac_apply' _ (hB j), indicator_apply, Finset.sum_boole, t]
    rw [ENat.toENNReal_inj.1 h, ENat.toNat_natCast]
  have hbox : (univ.pi fun i ↦ B (c i)) ⊆ univ.pi fun _ ↦ ⋃ j, B j :=
    pi_mono fun i _ ↦ subset_iUnion B (c i)
  rw [← Measure.restrict_eq_self _ hbox, ← Measure.factorialMeasure_restrict _ hW, hx,
    Measure.factorialMeasure_sum_dirac_univ_pi x fun i ↦ hB (c i), factorialCountMoment_def]
  have hcard : Nat.card {σ : Fin n ↪ Fin k // ∀ i, x (σ i) ∈ B (c i)} =
      Nat.card {σ : Fin n ↪ Fin k // ∀ i, σ i ∈ t (c i)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ by simp [t])
  rw [hcard, Nat.card_embedding_mem_comp_eq_prod_descFactorial t ht c, Nat.cast_prod]
  simp [hcount, Function.occCount_eq_card_filter]

end TauCeti.PointMeasure
