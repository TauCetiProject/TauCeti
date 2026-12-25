/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Complex.RigidMotion
public import TauCeti.Topology.MetricSpace.DistinctDistances
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Finite.Lattice

/-!
# Equal-distance quadruples and rigid motions of the plane

Let `P` be a finite set of `N` points of the plane `ℂ`. A quadruple `(p, q, r, s)` of points of `P`
with `p ≠ q` and `dist p q = dist r s` determines exactly one rigid motion `z ↦ u z + b`, `‖u‖ = 1`,
that carries `p` to `r` and `q` to `s`. Counting the quadruples by their motions turns the number
of quadruples into a count of motions that carry many points of `P` into `P`. This is the first
step of the reduction of Elekes and Sharir for the distinct distances problem.

A rigid motion is given by its pair `(u, b) : Circle × ℂ`, which it determines
(`Circle.rigidMotion_inj`).

## Main definitions

* `Finset.motionCount P g`: the number of points of `P` that `g` maps into `P`.
* `Finset.richMotions P k`: the rigid motions that map at least `k` points of `P` into `P`.

## Main results

* `Finset.card_filter_rigidMotion_eq`: a motion that maps `m` points of `P` into `P` carries
  exactly `m (m - 1)` quadruples.
* `Finset.finite_richMotions`: `richMotions P k` is finite for `k ≥ 2`.
* `Finset.card_distanceQuadruples_eq_sum`: the number of quadruples is
  `∑ k ∈ Icc 2 N, (2 k - 2) * #(richMotions P k)`.
* `Finset.card_filter_exists_rigidMotion_eq_sum`: the same count for the quadruples whose motion
  lies in a given set.
* `Finset.card_filter_translation_le`: at most `N ^ 3` quadruples come from translations.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, Proposition 2.3, Lemma 2.4 and Lemma 2.12. The count of the quadruples by
  thresholds is the identity that they combine with their Proposition 2.5, a bound for the number
  of rich motions that is not proved here.
* Larry Guth, *The polynomial method*, lecture notes for MIT 18.S997 (Fall 2012), lecture of
  5 October 2012, Lemmas 4 and 5, for the count of the quadruples by thresholds.
* György Elekes and Micha Sharir, *Incidences in three dimensions and distinct distances in the
  plane*, Combin. Probab. Comput. 20 (2011), 571–608.
-/

public section

namespace Finset

section MotionCount

variable {α : Type*}

/-- The number of points of `P` that `g` maps into `P`. -/
noncomputable def motionCount (P : Finset α) (g : α → α) : ℕ :=
  {p | p ∈ P ∧ g p ∈ P}.ncard

/-- `motionCount P g` is the size of the filter of `P` by `g p ∈ P`, for any decidability. -/
theorem motionCount_eq_card_filter (P : Finset α) (g : α → α) [DecidablePred fun p ↦ g p ∈ P] :
    P.motionCount g = #{p ∈ P | g p ∈ P} := by
  rw [motionCount, ← Set.ncard_coe_finset, coe_filter]

/-- A map carries at most `#P` points of `P` into `P`. -/
theorem motionCount_le_card (P : Finset α) (g : α → α) : P.motionCount g ≤ #P := by
  classical
  exact (motionCount_eq_card_filter P g).trans_le (card_filter_le _ _)

/-- The identity carries all points of `P` into `P`. -/
@[simp]
theorem motionCount_id (P : Finset α) : P.motionCount id = #P := by
  classical
  simp [motionCount_eq_card_filter]

end MotionCount

variable (P : Finset ℂ)

/-- The rigid motions `z ↦ u z + b`, given by their pairs `(u, b)`, that map at least `k` points of
`P` into `P`. -/
def richMotions (k : ℕ) : Set (Circle × ℂ) :=
  {g | k ≤ P.motionCount (g.1.rigidMotion g.2)}

variable {P}

/-- A motion belongs to `P.richMotions k` exactly when it maps at least `k` points of `P` into
`P`. -/
@[simp]
theorem mem_richMotions {k : ℕ} {g : Circle × ℂ} :
    g ∈ P.richMotions k ↔ k ≤ P.motionCount (g.1.rigidMotion g.2) := Iff.rfl

variable (P)

/-- Raising the threshold shrinks the set of rich motions. -/
theorem richMotions_antitone : Antitone P.richMotions := fun _ _ hk _ hg ↦ hk.trans hg

variable {P}

/-- No motion maps more than `#P` points of `P` into `P`. -/
theorem richMotions_eq_empty {k : ℕ} (hk : #P < k) : P.richMotions k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hg ↦ (hg.trans (P.motionCount_le_card _)).not_gt hk

variable (P)

open scoped Classical in
/-- **Guth–Katz, Lemma 2.4**. A rigid motion that maps `m` points of `P` into `P` carries the first
pair to the second pair of exactly `m (m - 1)` equal-distance quadruples. -/
theorem card_filter_rigidMotion_eq (u : Circle) (b : ℂ) :
    #{x ∈ P.distanceQuadruples |
        u.rigidMotion b x.1 = x.2.2.1 ∧ u.rigidMotion b x.2.1 = x.2.2.2} =
      P.motionCount (u.rigidMotion b) * (P.motionCount (u.rigidMotion b) - 1) := by
  rw [motionCount_eq_card_filter, Nat.mul_sub_one, ← offDiag_card]
  symm
  refine card_bij (fun x _ ↦ (x.1, x.2, u.rigidMotion b x.1, u.rigidMotion b x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_offDiag, mem_filter] at hx
    simp only [mem_filter, mem_distanceQuadruples, AffineIsometryEquiv.dist_map, and_true]
    exact ⟨hx.1.1, hx.2.1.1, hx.1.2, hx.2.1.2, hx.2.2⟩
  · rintro ⟨p, q⟩ - ⟨p', q'⟩ - h
    simp_all
  · rintro ⟨p, q, r, s⟩ hx
    simp only [mem_filter, mem_distanceQuadruples] at hx
    obtain ⟨⟨hp, hq, hr, hs, hpq, -⟩, rfl, rfl⟩ := hx
    exact ⟨(p, q), by simp only [mem_offDiag, mem_filter]; exact ⟨⟨hp, hr⟩, ⟨hq, hs⟩, hpq⟩, rfl⟩

/-- For `k ≥ 2` only finitely many rigid motions map `k` points of `P` into `P`: each is
determined by one of the finitely many equal-distance quadruples. -/
theorem finite_richMotions {k : ℕ} (hk : 2 ≤ k) : (P.richMotions k).Finite := by
  classical
  refine (P.distanceQuadruples.finite_toSet.biUnion
    (t := fun x ↦ {g | g.1.rigidMotion g.2 x.1 = x.2.2.1 ∧ g.1.rigidMotion g.2 x.2.1 = x.2.2.2})
    fun x hx ↦ ?_).subset fun g hg ↦ ?_
  · obtain ⟨-, -, -, -, hne, hd⟩ := mem_distanceQuadruples.1 (mem_coe.1 hx)
    exact Set.Subsingleton.finite fun g hg g' hg' ↦
      (Circle.existsUnique_rigidMotion_apply_eq hne hd).unique hg hg'
  · have hm : 2 ≤ P.motionCount (g.1.rigidMotion g.2) := hk.trans hg
    have hpos : 0 < #{x ∈ P.distanceQuadruples |
        g.1.rigidMotion g.2 x.1 = x.2.2.1 ∧ g.1.rigidMotion g.2 x.2.1 = x.2.2.2} := by
      rw [card_filter_rigidMotion_eq]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    rw [mem_filter] at hx
    exact Set.mem_biUnion (mem_coe.2 hx.1) hx.2

/-- `m (m - 1)` as a sum of the weights `2 k - 2` over the thresholds `k ≤ m`. -/
private theorem mul_sub_one_eq_sum_ite {m N : ℕ} (hm : m ≤ N) :
    m * (m - 1) = ∑ k ∈ Icc 2 N, if k ≤ m then 2 * k - 2 else 0 := by
  rw [← sum_filter, show {k ∈ Icc 2 N | k ≤ m} = Icc 2 m by ext; simp; omega]
  cases m with
  | zero => rfl
  | succ n =>
    rw [← sum_range_id_mul_two, sum_range_succ', add_zero, sum_mul, ← Ico_add_one_right_eq_Icc,
      sum_Ico_eq_sum_range]
    exact sum_congr (by congr 1) fun i _ ↦ by omega

open scoped Classical in
/-- The number of equal-distance quadruples whose rigid motion lies in a set `M` is the sum of
`(2 k - 2) * #(richMotions P k ∩ M)` over the thresholds `2 ≤ k ≤ #P`. -/
theorem card_filter_exists_rigidMotion_eq_sum (M : Set (Circle × ℂ)) :
    #{x ∈ P.distanceQuadruples | ∃ g ∈ M,
        g.1.rigidMotion g.2 x.1 = x.2.2.1 ∧ g.1.rigidMotion g.2 x.2.1 = x.2.2.2} =
      ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.richMotions k ∩ M).ncard := by
  -- The finitely many motions of `M` that carry a quadruple.
  let G : Finset (Circle × ℂ) := {g ∈ (P.finite_richMotions le_rfl).toFinset | g ∈ M}
  let F (g : Circle × ℂ) : Finset (ℂ × ℂ × ℂ × ℂ) := {x ∈ P.distanceQuadruples |
    g.1.rigidMotion g.2 x.1 = x.2.2.1 ∧ g.1.rigidMotion g.2 x.2.1 = x.2.2.2}
  have hF (g : Circle × ℂ) : #(F g) =
      P.motionCount (g.1.rigidMotion g.2) * (P.motionCount (g.1.rigidMotion g.2) - 1) :=
    P.card_filter_rigidMotion_eq g.1 g.2
  -- The quadruples are the disjoint union of the fibres over `G`.
  have hU : ({x ∈ P.distanceQuadruples | ∃ g ∈ M,
      g.1.rigidMotion g.2 x.1 = x.2.2.1 ∧ g.1.rigidMotion g.2 x.2.1 = x.2.2.2}) =
      G.biUnion F := by
    ext x
    simp only [mem_filter, mem_biUnion, F, G, Set.Finite.mem_toFinset, mem_richMotions]
    refine ⟨fun ⟨hx, g, hgM, hg⟩ ↦ ⟨g, ⟨?_, hgM⟩, hx, hg⟩, fun ⟨g, hg, hx, h⟩ ↦ ⟨hx, g, hg.2, h⟩⟩
    have hpos : 0 < #(F g) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hg⟩⟩
    rw [hF] at hpos
    have := Nat.pos_of_mul_pos_left hpos
    omega
  rw [hU, card_biUnion]
  · calc ∑ g ∈ G, #(F g)
        = ∑ g ∈ G, ∑ k ∈ Icc 2 #P,
            if k ≤ P.motionCount (g.1.rigidMotion g.2) then 2 * k - 2 else 0 :=
          sum_congr rfl fun g _ ↦ by
            rw [hF, mul_sub_one_eq_sum_ite (P.motionCount_le_card _)]
      _ = ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.richMotions k ∩ M).ncard := by
          rw [sum_comm]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset]
          congr 2
          ext g
          have := (mem_Icc.1 hk).1
          simp only [coe_filter, mem_filter, G, Set.Finite.mem_toFinset, mem_richMotions,
            Set.mem_ofPred_eq, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨this.trans h.1, h.2⟩, h.1⟩⟩
  · -- A quadruple has only one motion.
    refine fun g _ g' _ hne ↦ disjoint_left.2 fun x hx hx' ↦ hne ?_
    obtain ⟨hQ, hx⟩ := mem_filter.1 hx
    obtain ⟨-, -, -, -, hpq, hd⟩ := mem_distanceQuadruples.1 hQ
    exact (Circle.existsUnique_rigidMotion_apply_eq hpq hd).unique hx (mem_filter.1 hx').2

/-- The number of equal-distance quadruples of `P` is the sum of `(2 k - 2) * #(richMotions P k)`
over the thresholds `2 ≤ k ≤ #P` (Guth, lecture of 5 October 2012, Lemmas 4 and 5). Guth and Katz
combine this identity with their Proposition 2.5, a bound for `#(richMotions P k)` that is not
proved here. -/
theorem card_distanceQuadruples_eq_sum :
    #P.distanceQuadruples = ∑ k ∈ Icc 2 #P, (2 * k - 2) * (P.richMotions k).ncard := by
  classical
  have h := P.card_filter_exists_rigidMotion_eq_sum Set.univ
  simp only [Set.inter_univ] at h
  rw [← h, filter_true_of_mem]
  intro x hx
  obtain ⟨-, -, -, -, hpq, hd⟩ := mem_distanceQuadruples.1 hx
  obtain ⟨g, hg, -⟩ := Circle.existsUnique_rigidMotion_apply_eq hpq hd
  exact ⟨g, Set.mem_univ g, hg⟩

open scoped Classical in
/-- **Guth–Katz, Lemma 2.12**. At most `#P ^ 3` equal-distance quadruples come from translations:
the last point is determined by the other three. -/
theorem card_filter_translation_le :
    #{x ∈ P.distanceQuadruples | ∃ b : ℂ,
        Circle.rigidMotion 1 b x.1 = x.2.2.1 ∧ Circle.rigidMotion 1 b x.2.1 = x.2.2.2} ≤
      #P ^ 3 := by
  calc _ ≤ #(P ×ˢ P ×ˢ P) := by
        refine card_le_card_of_injOn (fun x ↦ (x.1, x.2.1, x.2.2.1)) ?_ ?_
        · intro x hx
          obtain ⟨hp, hq, hr, -⟩ := mem_distanceQuadruples.1 (mem_filter.1 (mem_coe.1 hx)).1
          simp [hp, hq, hr]
        · rintro ⟨p, q, r, s⟩ hx ⟨p', q', r', s'⟩ hx' h
          obtain ⟨b, h₁, h₂⟩ := (mem_filter.1 (mem_coe.1 hx)).2
          obtain ⟨b', h₁', h₂'⟩ := (mem_filter.1 (mem_coe.1 hx')).2
          simp only [Circle.rigidMotion_apply, Circle.coe_one, one_mul, Prod.mk.injEq]
            at h h₁ h₂ h₁' h₂' ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, by linear_combination h₂' - h₂ + h₁ - h₁'⟩
    _ = #P ^ 3 := by simp only [card_product]; ring

end Finset
