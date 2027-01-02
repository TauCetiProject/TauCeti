/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Weight.Sublevel
public import TauCeti.LowDimTopology.Plumbing.DiagonalDominance
public import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# The weight function of a plumbing tree with at most one bad vertex

A vertex `v` of a plumbing graph is *bad* when its framing is larger than minus its degree. Let `P`
be a plumbing tree in which no vertex other than `b` is bad; the framing of `b` is arbitrary, and
the intersection form need not be negative definite. The characteristic weight function `χ_k` on the
lattice is studied on the fibres `{y | y_b = c}` of the coordinate at `b`.

* On each fibre `χ_k` is proper: it has finite sublevel sets. Indeed, lowering the framing of `b`
  makes the form negative definite and changes `χ_k` on the fibre by a constant.
* Call a point `x` of the fibre *increasing* when `χ_k(x) < χ_k(x + E_v)` for all `v ≠ b`. Each
  fibre has an increasing point, and every point `y ≥ x` of the fibre can be brought down to an
  increasing point `x`, one basis vector at a time, without increasing `χ_k`
  (`exists_characteristicWeight_sub_single_le`). To find the coordinate to lower, take a vertex `v`
  at which `y - x` is maximal, as far from `b` as possible: then at most the neighbour of `v`
  towards `b` has as large a coordinate, and the bound on the framing of `v` does the rest. This is
  the step that uses that the graph is a tree.
* So the increasing points of a fibre below a given one are finite in number, and there is a minimal
  one. Every point `y` of the fibre which is not above it can be moved up in some direction `v ≠ b`
  without increasing `χ_k` (`exists_forall_characteristicWeight_add_single_le`).

These moves are the computation sequences of Laufer and Némethi, in both directions.

## Main results

* `TauCeti.PlumbingGraph.finite_setOf_apply_eq_and_characteristicWeight_le`: the sublevel sets of
  the weight on the fibres of the coordinate at `b` are finite.
* `TauCeti.PlumbingGraph.exists_apply_eq_and_characteristicWeight_lt`: each fibre has an increasing
  point; this holds for every connected plumbing graph with at most one bad vertex.
* `TauCeti.PlumbingGraph.exists_characteristicWeight_sub_single_le`: descending from a point above
  an increasing one.
* `TauCeti.PlumbingGraph.characteristicWeight_le_of_forall_lt_add_single`: an increasing point has
  the least weight among the points of its fibre above it.
* `TauCeti.PlumbingGraph.exists_forall_characteristicWeight_add_single_le`: the minimal increasing
  points, and how to move towards them from the points which are not above.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841) (the weight functions).
* P. Ozsváth and Z. Szabó, *On the Floer homology of plumbed three-manifolds*,
  [arXiv:math/0203265](https://arxiv.org/abs/math/0203265) (bad vertices).
* T. László and A. Némethi, *Reduction theorem for lattice cohomology*,
  [arXiv:1302.4716](https://arxiv.org/abs/1302.4716) (the points `x(c)` of the fibres over the
  coordinates at the bad vertices).
-/

public section

open Finset

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

section Fibre

variable {b : V}

/-- **Properness of the weight on the fibres of a coordinate.** If the plumbing graph is connected
and every vertex other than `b` has framing at most minus its degree, then `χ_k` has finite sublevel
sets on the lattice points with a given coordinate at `b`. The framing of `b` is arbitrary, so the
intersection form need not be negative definite. -/
theorem finite_setOf_apply_eq_and_characteristicWeight_le
    (hconn : P.toSimpleGraph.Preconnected)
    (hP : ∀ v ≠ b, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors)
    (c N : ℤ) : {x : V → ℤ | x b = c ∧ P.characteristicWeight k x ≤ N}.Finite := by
  -- Lowering the framing of `b` makes the form negative definite, and changes the weight by a
  -- constant on the fibre.
  let P' : PlumbingGraph V :=
    { P with weight := Function.update P.weight b (-P.toSimpleGraph.degree b - 1) }
  have hdef : P'.IsNegativeDefinite := by
    refine P'.isNegativeDefinite_of_preconnected_of_weight_add_degree_nonpos hconn (fun i ↦ ?_)
      (i₀ := b) ?_
    · rcases eq_or_ne i b with rfl | hi
      · simp only [P', Function.update_self]
        lia
      · simpa [P', hi] using hP i hi
    · simp only [P', Function.update_self]
      lia
  refine (P'.finite_setOfPred_le_characteristicWeightNumerator hdef k.val
    (-(2 * N) + (-P.toSimpleGraph.degree b - 1 - P.weight b) * c ^ 2)).subset fun x hx ↦ ?_
  obtain ⟨hxb, hx⟩ := hx
  have hnum : P'.characteristicWeightNumerator k.val x = P.characteristicWeightNumerator k.val x +
      (-P.toSimpleGraph.degree b - 1 - P.weight b) * c ^ 2 := by
    have hweight (i : V) : P'.weight i = P.weight i +
        if i = b then -P.toSimpleGraph.degree b - 1 - P.weight b else 0 := by
      rcases eq_or_ne i b with rfl | hi
      · simp [P']
      · simp [P', hi]
    rw [characteristicWeightNumerator_def, characteristicWeightNumerator_def, intersectionForm_self,
      intersectionForm_self]
    simp only [hweight, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, hxb]
    ring
  have := P.two_mul_characteristicWeight k x
  simp only [Set.mem_ofPred_eq]
  linarith

/-- On each fibre of the coordinate at `b` of a connected plumbing graph in which every vertex
other than `b` has framing at most minus its degree, there is a lattice point at which every
increment of `χ_k` in a direction other than `b` is positive. -/
theorem exists_apply_eq_and_characteristicWeight_lt (hconn : P.toSimpleGraph.Preconnected)
    (hP : ∀ v ≠ b, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors)
    (c : ℤ) : ∃ x : V → ℤ, x b = c ∧
      ∀ v ≠ b, P.characteristicWeight k x < P.characteristicWeight k (x + Pi.single v 1) := by
  -- A minimum of the weight on the fibre with the largest coordinate sum will do.
  let x₀ : V → ℤ := Pi.single b c
  have hfin := P.finite_setOf_apply_eq_and_characteristicWeight_le hconn hP k c
    (P.characteristicWeight k x₀)
  obtain ⟨x, ⟨hxb, hx₀⟩, hx⟩ := Set.exists_min_image _
    (fun x ↦ toLex (P.characteristicWeight k x, -∑ i, x i)) hfin ⟨x₀, by simp [x₀]⟩
  refine ⟨x, hxb, fun v hvb ↦ ?_⟩
  by_contra! hle
  have h := hx (x + Pi.single v 1) ⟨by simpa [hvb.symm] using hxb, hle.trans hx₀⟩
  simp only [Prod.Lex.toLex_le_toLex, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ,
    ite_true] at h
  lia

end Fibre

section Tree

variable {b : V} (hT : P.toSimpleGraph.IsTree)
  (hP : ∀ v ≠ b, P.weight v + P.toSimpleGraph.degree v ≤ 0)
include hT hP

/-- The combinatorial estimate behind `exists_characteristicWeight_sub_single_le`: a nonzero
effective `d` vanishing at
`b` has a vertex `v` in its support at which the pairing of `d - E_v` with `E_v` is at most `1`, and
at most `0` if `v` is adjacent to `b`. -/
private theorem exists_sum_mul_intersectionMatrix_le {d : V → ℤ} (hd : 0 ≤ d) (hdb : d b = 0)
    (hd₀ : d ≠ 0) : ∃ v ≠ b, 1 ≤ d v ∧
      ∑ i, (d - Pi.single v 1 : V → ℤ) i * P.intersectionMatrix i v ≤
        1 - if P.toSimpleGraph.Adj b v then 1 else 0 := by
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 hd₀
  -- Among the vertices where `d` is maximal, `v` is one furthest from `b`.
  obtain ⟨v, -, hv⟩ := exists_max_image univ
    (fun v ↦ toLex (d v, P.toSimpleGraph.dist b v)) ⟨b, mem_univ b⟩
  have hv' (u : V) : d u < d v ∨
      d u = d v ∧ P.toSimpleGraph.dist b u ≤ P.toSimpleGraph.dist b v := by
    simpa [Prod.Lex.le_iff] using hv u (mem_univ u)
  have hdv : 1 ≤ d v := by
    have h₀ : 0 < d u₀ := lt_of_le_of_ne (hd u₀) (Ne.symm hu₀)
    rcases hv' u₀ with h | h <;> lia
  have hvb : v ≠ b := by
    rintro rfl
    lia
  obtain ⟨w, ⟨hvw, -⟩, huniq⟩ :=
    hT.isAcyclic.existsUnique_adj_dist_lt (hT.connected b v) hvb
  refine ⟨v, hvb, hdv, ?_⟩
  -- All neighbours of `v` but the one towards `b` have smaller `d`.
  have hsum : ∑ i, (d - Pi.single v 1 : V → ℤ) i * P.intersectionMatrix i v =
      (d v - 1) * P.weight v + ∑ u ∈ P.toSimpleGraph.neighborFinset v, d u := by
    rw [sum_mul_intersectionMatrix]
    congr 1
    · simp
    · refine sum_congr rfl fun u hu ↦ ?_
      simp [(show P.toSimpleGraph.Adj v u by simpa using hu).ne']
  have hwmem : w ∈ P.toSimpleGraph.neighborFinset v := by simpa using hvw
  have hrest : ∑ u ∈ (P.toSimpleGraph.neighborFinset v).erase w, d u ≤
      (P.toSimpleGraph.degree v - 1) * (d v - 1) := by
    refine (sum_le_card_nsmul _ _ (d v - 1) fun u hu ↦ ?_).trans ?_
    · have huv : P.toSimpleGraph.Adj v u := by simpa using mem_of_mem_erase hu
      have hne : ¬P.toSimpleGraph.dist b u < P.toSimpleGraph.dist b v :=
        fun h ↦ ne_of_mem_erase hu (huniq u ⟨huv, h⟩)
      have := hT.dist_ne_of_adj b huv
      rcases hv' u with h | h <;> lia
    · have hpos : 0 < P.toSimpleGraph.degree v := card_pos.2 ⟨w, hwmem⟩
      rw [card_erase_of_mem hwmem, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
        Nat.cast_pred hpos]
  have hdw : d w ≤ d v - if P.toSimpleGraph.Adj b v then 1 else 0 := by
    split_ifs with hbv
    · have : w = b := (huniq b ⟨hbv.symm, by
        rw [SimpleGraph.dist_self]
        exact (hT.connected b v).pos_dist_of_ne hvb.symm⟩).symm
      rw [this, hdb]
      lia
    · rcases hv' w with h | h <;> lia
  rw [hsum, ← add_sum_erase _ _ hwmem]
  nlinarith [mul_le_mul_of_nonneg_left (hP v hvb) (sub_nonneg.2 hdv)]

variable (k : P.characteristicVectors)

/-- **Descending from above.** Let `x` be a lattice point at which every increment of `χ_k` in a
direction other than `b` is positive, and let `y ≥ x` be another point with the same coordinate at
`b`. Then one can lower a coordinate `v` of `y` above that of `x` without increasing the weight; if
`v` is adjacent to `b`, the weight even drops. -/
theorem exists_characteristicWeight_sub_single_le {x y : V → ℤ}
    (hx : ∀ v ≠ b, P.characteristicWeight k x < P.characteristicWeight k (x + Pi.single v 1))
    (hxy : x ≤ y) (hb : x b = y b) (hne : x ≠ y) : ∃ v ≠ b, x v < y v ∧
      P.characteristicWeight k (y - Pi.single v 1) + (if P.toSimpleGraph.Adj b v then 1 else 0) ≤
        P.characteristicWeight k y := by
  obtain ⟨v, hvb, hv, hsum⟩ := P.exists_sum_mul_intersectionMatrix_le hT hP (d := y - x)
    (sub_nonneg.2 hxy) (by simp [hb]) (sub_ne_zero.2 hne.symm)
  refine ⟨v, hvb, by rw [Pi.sub_apply] at hv; lia, ?_⟩
  have h := P.characteristicWeight_add_single_sub_sub k x (y - Pi.single v 1) v
  have hneg : ∑ i, (x i - (y - Pi.single v 1 : V → ℤ) i) * P.intersectionMatrix i v =
      -∑ i, (y - x - Pi.single v 1 : V → ℤ) i * P.intersectionMatrix i v := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  rw [hneg, sub_add_cancel] at h
  have := hx v hvb
  lia

/-- Lowering the coordinates other than `b` of a point `y`, down to a point `x` at which every
increment of `χ_k` in a direction other than `b` is positive, does not increase the weight. -/
theorem characteristicWeight_le_of_forall_lt_add_single {x y : V → ℤ}
    (hx : ∀ v ≠ b, P.characteristicWeight k x < P.characteristicWeight k (x + Pi.single v 1))
    (hxy : x ≤ y) (hb : x b = y b) :
    P.characteristicWeight k x ≤ P.characteristicWeight k y := by
  induction hn : (∑ i, (y i - x i)).toNat using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases eq_or_ne x y with rfl | hne
    · rfl
    obtain ⟨v, hvb, hv, h⟩ := P.exists_characteristicWeight_sub_single_le hT hP k hx hxy hb hne
    have hle : x ≤ y - Pi.single v 1 := fun i ↦ by
      rcases eq_or_ne i v with rfl | hi
      · simpa using Int.le_sub_one_of_lt hv
      · simpa [hi] using hxy i
    have hsum : ∑ i, ((y - Pi.single v 1 : V → ℤ) i - x i) = ∑ i, (y i - x i) - 1 := by
      simp [sub_right_comm]
    have hpos : 0 < ∑ i, (y i - x i) :=
      sum_pos' (fun i _ ↦ sub_nonneg.2 (hxy i)) ⟨v, mem_univ v, sub_pos.2 hv⟩
    refine (ih _ ?_ hle (by simpa [hvb.symm] using hb) rfl).trans ?_
    · rw [hsum]
      lia
    · split_ifs at h <;> lia

/-- **The minimal lattice points of the fibres.** On each fibre `x_b = c` of the coordinate at `b`
there is a lattice point `x` at which every increment of `χ_k` in a direction other than `b` is
positive, and towards which one can move from every point of the fibre not above it: if `y ≱ x`,
one can raise a coordinate `v ≠ b` of `y` below that of `x` without increasing the weight. The
descent from points above `x` is `TauCeti.PlumbingGraph.exists_characteristicWeight_sub_single_le`.
-/
theorem exists_forall_characteristicWeight_add_single_le (c : ℤ) : ∃ x : V → ℤ, x b = c ∧
    (∀ v ≠ b, P.characteristicWeight k x < P.characteristicWeight k (x + Pi.single v 1)) ∧
    ∀ y : V → ℤ, y b = c → ¬x ≤ y → ∃ v ≠ b, y v < x v ∧
      P.characteristicWeight k (y + Pi.single v 1) ≤ P.characteristicWeight k y := by
  obtain ⟨m, hmb, hm⟩ :=
    P.exists_apply_eq_and_characteristicWeight_lt hT.connected.preconnected hP k c
  let Y : Set (V → ℤ) := {x | (x b = c ∧
    ∀ v ≠ b, P.characteristicWeight k x < P.characteristicWeight k (x + Pi.single v 1)) ∧ x ≤ m}
  have hfin : Y.Finite :=
    (P.finite_setOf_apply_eq_and_characteristicWeight_le hT.connected.preconnected hP k c
      (P.characteristicWeight k m)).subset fun x hx ↦
        ⟨hx.1.1, P.characteristicWeight_le_of_forall_lt_add_single hT hP k hx.1.2 hx.2
          (hx.1.1.trans hmb.symm)⟩
  obtain ⟨x, hxY, hmin⟩ := hfin.exists_minimal ⟨m, ⟨hmb, hm⟩, le_rfl⟩
  refine ⟨x, hxY.1.1, hxY.1.2, fun y hyb hxy ↦ ?_⟩
  -- By minimality some increment at `x ⊓ y` is not positive, and it is not one where `x ≤ y`.
  have hinf : x ⊓ y ∉ Y := fun h ↦ hxy ((hmin h inf_le_left).trans inf_le_right)
  have : ∃ v ≠ b, P.characteristicWeight k (x ⊓ y + Pi.single v 1) ≤
      P.characteristicWeight k (x ⊓ y) := by
    by_contra! h
    exact hinf ⟨⟨by simp [hxY.1.1, hyb], h⟩, inf_le_left.trans hxY.2⟩
  obtain ⟨v, hvb, hv⟩ := this
  have hlt : y v < x v := by
    by_contra! hle
    have := P.characteristicWeight_add_single_sub_le_of_apply_eq k (v := v)
      (inf_le_left : x ⊓ y ≤ x) (by simp [hle])
    have := hxY.1.2 v hvb
    lia
  have := P.characteristicWeight_add_single_sub_le_of_apply_eq k (v := v)
    (inf_le_right : x ⊓ y ≤ y) (by simp [hlt.le])
  exact ⟨v, hvb, hlt, by lia⟩

end Tree

end PlumbingGraph

end TauCeti
