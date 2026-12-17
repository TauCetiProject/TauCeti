/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.Potential
public import TauCeti.Combinatorics.Network.Shift

/-!
# Costs of flows, residual costs and the dual value

A network flow problem becomes an optimization problem once every arrow `e` carries a cost `c e`
per unit of flow. The *cost* of an arrow assignment `f` is `flowCost c f = ∑ c e * f e`, and a
*minimum-cost* assignment of prescribed excess `b` between the bounds `lo` and `hi` is one whose
cost is at most that of every other such assignment.

Raising `f e` costs `c e` per unit and lowering it saves `c e` per unit, so the *residual cost* of
the forward residual copy of `e` is `c e` and that of its reverse copy is `-c e`. With this
convention the cost of a residual update is additive: updating `f` by a residual assignment `r`
changes the cost by `flowCost (residualCost c) r`. Augmenting along a residual walk `q` by an
amount `ε` changes the cost by the residual cost `walkWeight (residualCost c) q` of the walk times
`ε`.

For a function `p` on the vertices, the reduced cost of an arrow `e` from `x` to `y` is
`reweight c p e = c e + p x - p y`. The cost of an assignment `g` of excess `b` is
`∑ v, p v * b v` plus its cost for the reduced costs. Bounding the reduced cost of each arrow
below by the smaller of its values at `lo e` and at `hi e` gives the *dual value* of `p`, a lower
bound for the cost of every feasible assignment of excess `b`.

## Main definitions

* `TauCeti.flowCost c f`: the cost `∑ c e * f e` of the assignment `f` for the costs `c`.
* `TauCeti.residualCost c`: the residual costs, `c e` on forward and `-c e` on reverse copies.
* `TauCeti.IsMinCost c f`: `f` has least cost among the assignments with its bounds and excess.
* `TauCeti.dualValue lo hi c b p`: the dual value of the function `p` on the vertices.

## Main results

* `TauCeti.flowCost_walkAssignment`: a walk weighted by `ε` costs its walk weight times `ε`.
* `TauCeti.flowCost_residualUpdate`: the cost of a residual update is the cost of `f` plus the
  residual cost of the residual assignment.
* `TauCeti.flowCost_eq_sum_add_flowCost_reweight`: the cost of `g` is `∑ v, p v * excessAt g v`
  plus its cost for the reduced costs.
* `TauCeti.dualValue_le_flowCost`: weak duality, the dual value of every `p` is at most the cost of
  every feasible assignment of excess `b`.
* `TauCeti.isMinCost_of_flowCost_le_dualValue`: a feasible assignment whose cost is at most some
  dual value has minimum cost.
* `TauCeti.flowCost_eq_dualValue_excessAt`: For bounds `lo ≤ hi`, an assignment at its lower
  bound where the reduced cost is positive and at its upper bound where it is negative costs the
  dual value for its own excess (complementary slackness).

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017, §4.6, pp. 70–73 (minimum-cost flows and residual costs).
* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, Chapter 9 (reduced costs and minimum-cost flow duality).
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} {Q : V → V → Type*} {K : Type*}

/-! ### Residual costs -/

section ResidualCost

variable [Neg K]

/-- The *residual costs* for the arrow costs `c`: the forward residual copy of an arrow `e` costs
`c e` and its reverse copy costs `-c e`. -/
def residualCost (c : Assignment Q K) : Assignment (ResidualHom Q) K :=
  fun _ _ a ↦ Sum.elim (fun e ↦ c e) (fun e ↦ -c e) a

@[simp]
theorem residualCost_inl (c : Assignment Q K) {v w : V} (e : Q v w) :
    residualCost c (Sum.inl e : ResidualHom Q v w) = c e :=
  (rfl)

@[simp]
theorem residualCost_inr (c : Assignment Q K) {v w : V} (e : Q w v) :
    residualCost c (Sum.inr e : ResidualHom Q v w) = -c e :=
  (rfl)

/-- The two residual copies of an arrow have opposite residual costs. -/
@[simp]
theorem residualCost_swap {K : Type*} [InvolutiveNeg K] (c : Assignment Q K) {v w : V}
    (a : ResidualHom Q v w) : residualCost c (a.swap : ResidualHom Q w v) = -residualCost c a := by
  rcases a with e | e <;> simp

end ResidualCost

/-! ### The cost of an assignment -/

section FlowCost

variable [Fintype V] [∀ x y, Fintype (Q x y)]

section Semiring

variable [NonUnitalNonAssocSemiring K]

/-- The *cost* of the arrow assignment `f` for the arrow costs `c`: the sum of `c e * f e` over
all arrows `e`. -/
def flowCost (c f : Assignment Q K) : K :=
  ∑ x, ∑ y, ∑ e : Q x y, c e * f e

theorem flowCost_def (c f : Assignment Q K) :
    flowCost c f = ∑ x, ∑ y, ∑ e : Q x y, c e * f e :=
  (rfl)

@[simp]
theorem flowCost_zero_right (c : Assignment Q K) : flowCost c 0 = 0 := by
  simp [flowCost_def]

@[simp]
theorem flowCost_zero_left (f : Assignment Q K) : flowCost 0 f = 0 := by
  simp [flowCost_def]

@[simp]
theorem flowCost_add_right (c f g : Assignment Q K) :
    flowCost c (f + g) = flowCost c f + flowCost c g := by
  simp only [flowCost_def, Pi.add_apply, mul_add, sum_add_distrib]

@[simp]
theorem flowCost_add_left (c d f : Assignment Q K) :
    flowCost (c + d) f = flowCost c f + flowCost d f := by
  simp only [flowCost_def, Pi.add_apply, add_mul, sum_add_distrib]

/-- The cost of a sum of a list of assignments is the sum of their costs. -/
theorem flowCost_list_sum (c : Assignment Q K) (l : List (Assignment Q K)) :
    flowCost c l.sum = (l.map (flowCost c)).sum := by
  induction l with
  | nil => simp
  | cons f l ih => rw [List.sum_cons, flowCost_add_right, ih, List.map_cons, List.sum_cons]

/-- The assignment carrying `q` on the arrow `e` alone costs `c e * q`. -/
@[simp]
theorem flowCost_single (c : Assignment Q K) {x y : V} (e : Q x y) (q : K) :
    flowCost c (Assignment.single e q) = c e * q := by
  classical
  rw [flowCost_def, Finset.sum_eq_single x, Finset.sum_eq_single y, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    rw [Assignment.single_apply_of_ne e q (by simpa using he'), mul_zero]
  · simp
  · intro y' _ hy'
    refine sum_eq_zero fun e' _ ↦ ?_
    rw [Assignment.single_apply_of_ne e q (by simp [hy']), mul_zero]
  · simp
  · intro x' _ hx'
    refine sum_eq_zero fun y' _ ↦ sum_eq_zero fun e' _ ↦ ?_
    rw [Assignment.single_apply_of_ne e q (by simp [hx']), mul_zero]
  · simp

/-- **Cost of a walk.** The walk `p` weighted by `q` costs the weight of `p` times `q`; an arrow
traversed `n` times contributes `n` times its cost. -/
@[simp]
theorem flowCost_walkAssignment (c : Assignment Q K) {s t : V} (p : ArrowWalk Q s t) (q : K) :
    flowCost c (walkAssignment p q) = walkWeight c p * q := by
  induction p with
  | nil => rw [walkAssignment_nil, flowCost_zero_right, walkWeight_nil, zero_mul]
  | cons p e ih =>
    rw [walkAssignment_cons, flowCost_add_right, ih, flowCost_single, walkWeight_cons, add_mul]

end Semiring

section Ring

variable [NonUnitalNonAssocRing K]

@[simp]
theorem flowCost_neg_right (c f : Assignment Q K) : flowCost c (-f) = -flowCost c f := by
  simp [flowCost_def]

@[simp]
theorem flowCost_neg_left (c f : Assignment Q K) : flowCost (-c) f = -flowCost c f := by
  simp [flowCost_def]

@[simp]
theorem flowCost_sub_right (c f g : Assignment Q K) :
    flowCost c (f - g) = flowCost c f - flowCost c g := by
  simp only [flowCost_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

@[simp]
theorem flowCost_sub_left (c d f : Assignment Q K) :
    flowCost (c - d) f = flowCost c f - flowCost d f := by
  simp only [flowCost_def, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- The cost of the net change of a residual assignment `r` is the residual cost of `r`. -/
@[simp]
theorem flowCost_residualNet (c : Assignment Q K) (r : Assignment (ResidualHom Q) K) :
    flowCost c (residualNet r) = flowCost (residualCost c) r := by
  simp only [flowCost_def, residualNet_apply, mul_sub, sum_sub_distrib, Fintype.sum_sum_type,
    residualCost_inl, residualCost_inr, neg_mul, sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  exact sum_comm

/-- **Cost of a residual update.** Updating `f` by the residual assignment `r` changes its cost by
the residual cost of `r`. -/
@[simp]
theorem flowCost_residualUpdate (c f : Assignment Q K) (r : Assignment (ResidualHom Q) K) :
    flowCost c (residualUpdate f r) = flowCost c f + flowCost (residualCost c) r := by
  rw [residualUpdate_def, flowCost_add_right, flowCost_residualNet]

/-- **Cost and reduced costs.** For every function `p` on the vertices, the cost of `g` is
`∑ v, p v * excessAt g v` plus the cost of `g` for the reduced costs `c e + p x - p y`. -/
theorem flowCost_eq_sum_add_flowCost_reweight (c g : Assignment Q K) (p : V → K) :
    flowCost c g = ∑ v, p v * excessAt g v + flowCost (reweight c p) g := by
  simp only [flowCost_def, excessAt_def, reweight_apply, mul_sub, mul_sum, add_mul, sub_mul,
    sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
    (f := fun x y ↦ ∑ e : Q y x, p x * g e)]
  abel

end Ring

end FlowCost

/-! ### Minimum-cost assignments and the dual value -/

section MinCost

variable [Fintype V] [∀ x y, Fintype (Q x y)]

section Preorder

variable [NonUnitalNonAssocRing K] [Preorder K]

/-- A *minimum-cost* assignment of prescribed excess: `f` costs at most every assignment between
the same bounds `lo` and `hi` with the same excess `b`. -/
def IsMinCost {lo hi : Assignment Q K} {b : V → K} (c : Assignment Q K)
    (f : ExcessFlow lo hi b) : Prop :=
  ∀ g : ExcessFlow lo hi b, flowCost c f.val ≤ flowCost c g.val

theorem isMinCost_def {lo hi : Assignment Q K} {b : V → K} {c : Assignment Q K}
    {f : ExcessFlow lo hi b} :
    IsMinCost c f ↔ ∀ g : ExcessFlow lo hi b, flowCost c f.val ≤ flowCost c g.val :=
  Iff.rfl

end Preorder

section LinearOrder

variable [NonUnitalNonAssocRing K] [LinearOrder K]

/-- The *dual value* of a function `p` on the vertices for the bounds `lo` and `hi`, the costs
`c` and the excess `b`: the sum of `p v * b v` over the vertices plus, for every arrow `e` with
reduced cost `r = reweight c p e = c e + p x - p y`, the smaller of `r * lo e` and `r * hi e`. -/
def dualValue (lo hi c : Assignment Q K) (b p : V → K) : K :=
  ∑ v, p v * b v + ∑ x, ∑ y, ∑ e : Q x y, min (reweight c p e * lo e) (reweight c p e * hi e)

theorem dualValue_def (lo hi c : Assignment Q K) (b p : V → K) :
    dualValue lo hi c b p = ∑ v, p v * b v +
      ∑ x, ∑ y, ∑ e : Q x y, min (reweight c p e * lo e) (reweight c p e * hi e) :=
  (rfl)

end LinearOrder

section OrderedRing

variable [Ring K] [LinearOrder K] [IsOrderedRing K] {lo hi c : Assignment Q K} {b : V → K}

/-- **Weak duality.** The dual value of every function `p` on the vertices is at most the cost of
every assignment between `lo` and `hi` with excess `b`. -/
theorem dualValue_le_flowCost (f : ExcessFlow lo hi b) (p : V → K) :
    dualValue lo hi c b p ≤ flowCost c f.val := by
  rw [flowCost_eq_sum_add_flowCost_reweight c f.val p, dualValue_def, flowCost_def]
  simp only [ExcessFlow.excessAt_eq]
  gcongr with x _ y _ e _
  rcases le_total 0 (reweight c p e) with hr | hr
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (f.mem_Icc.1 x y e) hr)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (f.mem_Icc.2 x y e) hr)

/-- **Complementary slackness.** For bounds `lo ≤ hi`, if an assignment `f` sits at its lower
bound on every arrow of positive reduced cost and at its upper bound on every arrow of negative
reduced cost for `p`, then its cost is the dual value of `p` for its own excess. -/
theorem flowCost_eq_dualValue_excessAt (hlohi : lo ≤ hi) {f : Assignment Q K} {p : V → K}
    (hlo : ∀ ⦃x y : V⦄ (e : Q x y), 0 < reweight c p e → f e = lo e)
    (hhi : ∀ ⦃x y : V⦄ (e : Q x y), reweight c p e < 0 → f e = hi e) :
    flowCost c f = dualValue lo hi c (excessAt f) p := by
  rw [flowCost_eq_sum_add_flowCost_reweight c f p, dualValue_def, flowCost_def]
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun e _ ↦ ?_
  have hle : lo e ≤ hi e := hlohi x y e
  rcases lt_trichotomy (reweight c p e) 0 with h | h | h
  · rw [hhi e h, min_eq_right (mul_le_mul_of_nonpos_left hle h.le)]
  · rw [h, zero_mul, zero_mul, zero_mul, min_self]
  · rw [hlo e h, min_eq_left (mul_le_mul_of_nonneg_left hle h.le)]

/-- A feasible assignment whose cost is at most some dual value has minimum cost. -/
theorem isMinCost_of_flowCost_le_dualValue {f : ExcessFlow lo hi b} {p : V → K}
    (h : flowCost c f.val ≤ dualValue lo hi c b p) : IsMinCost c f :=
  fun g ↦ h.trans (dualValue_le_flowCost g p)

end OrderedRing

end MinCost

end TauCeti
