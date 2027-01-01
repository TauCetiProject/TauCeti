/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Labelling.FirstChild

/-!
# Labelled plane trees whose labels stay positive

A labelled tree has root label `0`, and labels that change by at most `1` along each edge. Give the
root the label `i` instead, by adding `i` to all the labels. The number of labelled trees with `n`
edges whose labels are then all positive is `TauCeti.positiveLabelCount i n`.

Splitting off the first child of the root, whose label is `i - 1`, `i` or `i + 1`, gives a recursion
on the number of edges. In terms of the generating series `Rᵢ = ∑ₙ positiveLabelCount i n Xⁿ`, it is

`Rᵢ = 1 + X Rᵢ (Rᵢ₋₁ + Rᵢ + Rᵢ₊₁)` for `1 ≤ i`, with `R₀ = 0`.

In the Cori–Vauquelin–Schaeffer bijection the labels are distances to a marked vertex up to a
shift. For `1 ≤ n`, these numbers count the rooted planar quadrangulations with `n` faces and a
marked vertex whose root edge points towards the marked vertex and starts at distance at most `i`
from it; this is not proved here. It is the reason for the name *two-point function* of the series
`Rᵢ`.

For `i = 1` the trees are the well-labelled trees of Chassaing and Schaeffer, and for `n < i`
every labelled tree satisfies the condition, so that all `3 ^ n * catalan n` of them are counted.

## Main definitions

* `TauCeti.positiveLabelCount i n`: the number of labelled trees with `n` edges whose labels are
  positive when `i` is added to all of them.
* `TauCeti.LabelledTree.positive n i`: the set of these labelled trees.

## Main statements

* `TauCeti.LabelledTree.positive_nonempty_iff`: there is such a labelled tree iff `0 < i`. For the
  count this is `TauCeti.positiveLabelCount_pos_iff`.
* `TauCeti.positiveLabelCount_succ_succ`: the recursion on the number of edges. The initial values
  are `TauCeti.positiveLabelCount_zero_left` and `TauCeti.positiveLabelCount_succ_zero`.
* `TauCeti.mk_positiveLabelCount_zero`, `TauCeti.mk_positiveLabelCount_succ`: the equations for the
  generating series.
* `TauCeti.positiveLabelCount_one_left`: the case `i = 1` counts the well-labelled trees.
* `TauCeti.positiveLabelCount_mono`, `TauCeti.positiveLabelCount_eq_of_lt`: the count is monotone
  in `i`, with value `3 ^ n * catalan n` for `n < i`.

## References

* J. Bouttier, P. Di Francesco and E. Guitter, *Geodesic distance in planar graphs*, Nuclear Phys. B
  663 (2003), 535–567 (the equation for the generating series).
* É. Fusy, lecture notes on planar maps, lecture III, pp. 11–16,
  https://monge.univ-eiffel.fr/~fusy/Talks/PlanarMaps3.pdf.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), §3.1 (well-labelled trees).
-/

public section

open Finset

namespace TauCeti

/-- The number of labelled trees with `n` edges all of whose labels become positive when `i` is
added to them. The root then has label `i`, so there is no such tree for `i = 0`. -/
noncomputable def positiveLabelCount (i n : ℕ) : ℕ :=
  Nat.card {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 u}

theorem positiveLabelCount_def (i n : ℕ) : positiveLabelCount i n =
    Nat.card {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 u} :=
  (rfl)

namespace LabelledTree

variable {n i : ℕ}

/-- The labelled trees with `n` edges all of whose labels become positive when `i` is added to
them. -/
def positive (n i : ℕ) : Set (LabelledTree n) :=
  {x | ∀ v ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 v}

@[simp] theorem mem_positive_iff {x : LabelledTree n} :
    x ∈ positive n i ↔ ∀ v ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 v :=
  Iff.rfl

/-- The number of labelled trees with positive labels is `positiveLabelCount i n`. -/
@[simp] theorem ncard_positive (n i : ℕ) : (positive n i).ncard = positiveLabelCount i n := by
  rw [positiveLabelCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_positive_iff)

/-- There is a labelled tree with positive labels exactly when the label of the root is positive:
then all labels may be equal. -/
@[simp] theorem positive_nonempty_iff : (positive n i).Nonempty ↔ 0 < i := by
  refine ⟨fun ⟨x, hx⟩ ↦ by simpa [x.property.2.apply_nil] using hx [] (by simp), fun hi ↦ ?_⟩
  have h : 0 < Nat.card (LabelledTree n) := by
    rw [natCard_labelledTree]
    exact Nat.mul_pos (by positivity) (Nat.catalan_pos n)
  obtain ⟨⟨x⟩, -⟩ := Nat.card_pos_iff.1 h
  -- The anonymous constructor unfolds the `@[expose]` definition `LabelledTree` to its subtype, as
  -- recorded by `labelledTree_def`.
  exact ⟨⟨(x.val.1, 0), x.property.1, (PlaneTree.isLabelling_def _ _).2 (by simp)⟩,
    fun v _ ↦ by simpa using hi⟩

end LabelledTree

/-- The number of labelled trees with positive labels is positive exactly when the label of the root
is. -/
@[simp] theorem positiveLabelCount_pos_iff {i n : ℕ} : 0 < positiveLabelCount i n ↔ 0 < i := by
  rw [← LabelledTree.ncard_positive, Set.ncard_pos (Set.toFinite _),
    LabelledTree.positive_nonempty_iff]

/-- No labelled tree has only positive labels, since its root has label `0`. -/
@[simp] theorem positiveLabelCount_zero_left (n : ℕ) : positiveLabelCount 0 n = 0 := by
  have : IsEmpty {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < ((0 : ℕ) : ℤ) + x.val.2 u} :=
    ⟨fun x ↦ by simpa [x.val.property.2.apply_nil] using x.property [] (by simp)⟩
  rw [positiveLabelCount_def, Nat.card_of_isEmpty]

/-- The tree with no edge has one labelling, with label `0`, which becomes positive when `i + 1` is
added. -/
@[simp] theorem positiveLabelCount_succ_zero (i : ℕ) : positiveLabelCount (i + 1) 0 = 1 := by
  have h (x : LabelledTree 0) : ∀ u ∈ x.val.1.vertices, 0 < ((i + 1 : ℕ) : ℤ) + x.val.2 u := by
    intro u hu
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (x.val.1.length_vertices.trans x.property.1)
    have hroot := x.val.1.nil_mem_vertices
    rw [hv, List.mem_singleton] at hu hroot
    rw [hu, ← hroot, x.property.2.apply_nil]
    omega
  rw [positiveLabelCount_def, Nat.card_congr (Equiv.subtypeUnivEquiv h), natCard_labelledTree]
  simp

/-- **The recursion of the two-point function.** Give the root of a tree with `n + 1` edges the
label `i + 1`. Its first child has label `i`, `i + 1` or `i + 2`. The subtree of this child and the
rest of the tree have `n` edges in total, and their labels are positive independently. -/
theorem positiveLabelCount_succ_succ (i n : ℕ) :
    positiveLabelCount (i + 1) (n + 1) =
      ∑ p ∈ antidiagonal n,
        (positiveLabelCount i p.1 + positiveLabelCount (i + 1) p.1 +
          positiveLabelCount (i + 2) p.1) * positiveLabelCount (i + 1) p.2 := by
  have hshift (δ : ℤ) (j k : ℕ) (hj : (j : ℤ) = (i + 1 : ℕ) + δ) :
      Nat.card {x : LabelledTree k // ∀ u ∈ x.val.1.vertices,
        0 < ((i + 1 : ℕ) : ℤ) + (δ + x.val.2 u)} = positiveLabelCount j k := by
    simp only [positiveLabelCount_def, hj, add_assoc]
  have hsum (f : ℤ → ℕ) : ∑ δ ∈ Icc (-1) 1, f δ = f (-1) + f 0 + f 1 := by
    rw [show Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, sum_insert (by simp), sum_pair (by simp),
      add_assoc]
  rw [positiveLabelCount_def, natCard_labelledTree_forall_succ n (0 < ((i + 1 : ℕ) : ℤ) + ·)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hsum, hshift (-1) i _ (by simp), hshift 0 (i + 1) _ (by simp),
    hshift 1 (i + 2) _ (by push_cast; ring), ← positiveLabelCount_def]

/-- The generating series `R₀` is zero: with root label `0`, no labelled tree is counted. -/
@[simp] theorem mk_positiveLabelCount_zero : PowerSeries.mk (positiveLabelCount 0) = 0 := by
  ext n
  simp

/-- **The equation of the two-point function.** The generating series `Rᵢ` of the numbers
`positiveLabelCount i n` satisfy `Rᵢ = 1 + X Rᵢ (Rᵢ₋₁ + Rᵢ + Rᵢ₊₁)` for `1 ≤ i`. -/
theorem mk_positiveLabelCount_succ (i : ℕ) :
    PowerSeries.mk (positiveLabelCount (i + 1)) =
      1 + PowerSeries.X * PowerSeries.mk (positiveLabelCount (i + 1)) *
        (PowerSeries.mk (positiveLabelCount i) + PowerSeries.mk (positiveLabelCount (i + 1)) +
          PowerSeries.mk (positiveLabelCount (i + 2))) := by
  ext (_ | n)
  · simp
  · rw [mul_assoc, mul_comm (PowerSeries.mk _), map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul]
    simp [positiveLabelCount_succ_succ, PowerSeries.coeff_one]

/-- For `i = 1` the trees are the well-labelled trees, whose root has label `1` and whose labels are
positive. -/
theorem positiveLabelCount_one_left (n : ℕ) :
    positiveLabelCount 1 n = Nat.card (WellLabelledTree n) := by
  rw [positiveLabelCount_def, Nat.card_congr (wellLabelledTreeEquiv n), Nat.cast_one]

/-- The number of labelled trees whose labels are all positive does not decrease when the label of
the root increases. -/
theorem positiveLabelCount_mono (n : ℕ) : Monotone (positiveLabelCount · n) := fun i j h ↦ by
  simp only [positiveLabelCount_def]
  exact Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ fun x hx u hu ↦
    (hx u hu).trans_le (by gcongr)).injective

/-- A tree with `n` edges has no label below `-n`, so for `n < i` the count is that of all labelled
trees with `n` edges. -/
theorem positiveLabelCount_eq_of_lt {i n : ℕ} (h : n < i) :
    positiveLabelCount i n = 3 ^ n * catalan n := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
    cases n with
    | zero => simp
    | succ n =>
      rw [positiveLabelCount_succ_succ, catalan_succ', mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      have := mem_antidiagonal.1 hp
      rw [ih p.1 (by omega) (by omega), ih p.1 (by omega) (by omega), ih p.1 (by omega) (by omega),
        ih p.2 (by omega) (by omega), ← this]
      ring

end TauCeti
