/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.Order.UpperLower.Finite
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Young's lattice

*Young's lattice* is the set of all Young diagrams ordered by containment. A Young diagram is a
finite lower set of `ℕ × ℕ`, so Young's lattice is the lattice of finite lower sets
`TauCeti.finiteLowerSets (ℕ × ℕ)`. Under this identification the grade is the number of cells, and
the diagrams with `n` cells are counted by the partitions of `n`; the rank-generating series of
Young's lattice is therefore the generating function of partitions, Mathlib's
`Nat.Partition.genFun` with all weights `1`.

## Main definitions

* `YoungDiagram.orderIsoFiniteLowerSets`: Young's lattice is the lattice of finite lower sets of
  `ℕ × ℕ`.

## Main results

* `YoungDiagram.grade_orderIsoFiniteLowerSets_apply`: the grade is the number of cells.
* `YoungDiagram.mk_natCard_card_eq_genFun`: the rank-generating series is the generating function of
  partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.4, Example 3.4.4(b).
* `YoungDiagram.orderIsoFiniteLowerSets` is adapted from `youngDiagramOrderIso` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/Lattice/Distributive.lean`, by Colin Defant (Apache-2.0).
-/

public section

open TauCeti

namespace YoungDiagram

/-- Young's lattice is the lattice of finite lower sets of `ℕ × ℕ`: a Young diagram is sent to its
set of cells. -/
noncomputable def orderIsoFiniteLowerSets : YoungDiagram ≃o finiteLowerSets (ℕ × ℕ) where
  toFun μ := ⟨⟨μ.cells, μ.isLowerSet⟩, mem_finiteLowerSets.2 μ.cells.finite_toSet⟩
  invFun s := ⟨(finiteLowerSets.finite_coe s).toFinset, by simp⟩
  left_inv μ := by
    ext c
    simp
  right_inv s := by
    ext c
    simp
  map_rel_iff' := Finset.coe_subset.trans cells_subset_iff

/-- The finite lower set of a Young diagram is its set of cells. -/
@[simp]
theorem coe_orderIsoFiniteLowerSets_apply (μ : YoungDiagram) :
    ((orderIsoFiniteLowerSets μ : LowerSet (ℕ × ℕ)) : Set (ℕ × ℕ)) = μ.cells :=
  (rfl)

/-- A cell belongs to the finite lower set of a Young diagram exactly when it belongs to the
diagram. -/
@[simp]
theorem mem_orderIsoFiniteLowerSets_apply {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ (orderIsoFiniteLowerSets μ : LowerSet (ℕ × ℕ)) ↔ c ∈ μ :=
  Iff.rfl

/-- The cells of the Young diagram of a finite lower set are the elements of that set. -/
@[simp]
theorem mem_orderIsoFiniteLowerSets_symm_apply {s : finiteLowerSets (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ orderIsoFiniteLowerSets.symm s ↔ c ∈ (s : LowerSet (ℕ × ℕ)) :=
  (finiteLowerSets.finite_coe s).mem_toFinset

/-- Young's lattice is graded by the number of cells. -/
theorem grade_orderIsoFiniteLowerSets_apply (μ : YoungDiagram) :
    grade ℕ (orderIsoFiniteLowerSets μ) = μ.card := by
  simp

/-- The rank-generating series of Young's lattice, whose coefficient of `X ^ n` is the number of
Young diagrams with `n` cells, is the generating function of partitions.
`Nat.Partition.hasProd_genFun` writes it as an infinite product. -/
theorem mk_natCard_card_eq_genFun (R : Type*) [CommSemiring R] :
    (PowerSeries.mk fun n ↦ (Nat.card {μ : YoungDiagram // μ.card = n} : R)) =
      Nat.Partition.genFun fun _ _ ↦ 1 := by
  ext n
  simp [Nat.card_congr equivPartition, Finsupp.prod]

end YoungDiagram
