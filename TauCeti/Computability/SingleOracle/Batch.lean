/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Stage

/-!
# Finite simultaneous preservation of oracle computations

For a finite family of successful computations, agreement below the largest recorded use
preserves every output and use. Each computation may start at its own fuel or normalized
stage. When the starting data consist of values of partial evaluations, the whole family
can be observed at one common stage, uniformly over answers agreeing on the finite prefix.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, III.1.7–9.
-/

public section

namespace TauCeti.Oracle.Single.Code

variable {ι : Type*} {I : Finset ι} {σ τ : ℕ → Option ℕ}
  {c : ι → Code} {x k : ι → ℕ} {d : ι → Halt}

/-- A finite family of raw runs persists at the original or any larger fuels when the
answers agree below the largest recorded use. -/
theorem forall_evaln_eq_some_of_eqOn_sup_use
    (hrun : ∀ i ∈ I, evaln σ (k i) (c i) (x i) = some (d i))
    (hστ : Set.EqOn σ τ (Set.Iio (I.sup fun i => (d i).use))) :
    ∀ i ∈ I, ∀ t ≥ k i, evaln τ t (c i) (x i) = some (d i) :=
  fun i hi _ ht => evaln_mono ht <| evaln_eq_some_of_eqOn (hrun i hi)
    (hστ.mono (Set.Iio_subset_Iio (Finset.le_sup (f := fun j => (d j).use) hi)))

/-- A finite family of normalized stage computations persists with the same outputs and
uses when the stage bounds increase and the answers agree below the largest use. -/
theorem forall_evalStage_eq_some_of_eqOn_sup_use
    (hrun : ∀ i ∈ I, evalStage σ (k i) (c i) (x i) = some (d i))
    (hστ : Set.EqOn σ τ (Set.Iio (I.sup fun i => (d i).use))) :
    ∀ i ∈ I, ∀ t ≥ k i, evalStage τ t (c i) (x i) = some (d i) :=
  fun i hi _ ht => evalStage_eq_some_of_eqOn (hrun i hi)
    (hστ.mono (Set.Iio_subset_Iio (Finset.le_sup (f := fun j => (d j).use) hi))) ht

/-- Finitely many values of partial evaluations can be observed from one common stage
onward. Their uses are fixed before choosing the new answer table, which need only agree
below the largest of these uses. -/
theorem exists_forall_evalStage_eq_some_of_forall_mem_eval {O : ℕ →. ℕ} {y : ι → ℕ}
    (hσ : ∀ z v, v ∈ O z → σ z = some v) (h : ∀ i ∈ I, y i ∈ eval O (c i) (x i)) :
    ∃ (u : ι → ℕ) (s : ℕ), ∀ τ, Set.EqOn σ τ (Set.Iio (I.sup u)) →
      ∀ t ≥ s, ∀ i ∈ I, evalStage τ t (c i) (x i) = some ⟨y i, u i⟩ := by
  have hstage (i) (hi : i ∈ I) :
      ∃ u s, evalStage σ s (c i) (x i) = some ⟨y i, u⟩ := by
    obtain ⟨⟨v, u⟩, rfl, s, hs⟩ := exists_eventually_evalStage_eq_some_of_mem_eval hσ (h i hi)
    exact ⟨u, s, hs s le_rfl⟩
  choose! u k hk using hstage
  refine ⟨u, I.sup k, fun τ hστ t ht i hi => ?_⟩
  exact forall_evalStage_eq_some_of_eqOn_sup_use (d := fun j => ⟨y j, u j⟩)
    hk hστ i hi t ((Finset.le_sup hi).trans ht)

end TauCeti.Oracle.Single.Code
