/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Filter.Extr
public import TauCeti.Data.Matrix.Marginals

import Mathlib.Algebra.Order.Monoid.Submonoid
import TauCeti.Combinatorics.Network.MinCost.Integrality
import TauCeti.Combinatorics.Network.MinCost.ReducedCost
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Transportation integrality and duality

A transportation plan ships goods from finitely many suppliers to finitely many customers.
The row and column sums in `Matrix.HasMarginals` prescribe the quantities shipped and received.
A price pair consists of a supplier price and a customer price whose sum on each route is at
most the unit cost. Prices may have either sign.

* `Equiv.isTransportPlan_toMatrix_toPEquiv` and
  `TauCeti.Transportation.transportCost_toMatrix_toPEquiv` give a bijection its plan and cost.
* `TauCeti.Transportation.exists_isMinOn_transportCost_mem` gives a cheapest plan in any
  additive subgroup containing the supplies and demands.
* `TauCeti.Transportation.IsTransportPlan.dual_eq_transportCost_iff` characterizes equality in
  weak duality by tightness of the price inequalities on the routes used.
* `TauCeti.Transportation.isLeast_transportCost_isGreatest` gives strong duality with separate
  subgroup constraints on the plan and on the prices.

We use the complete bipartite network directed from suppliers to customers. For integrality
we bound each arrow by its supplier's entire supply and apply `TauCeti.exists_isMinCost_mem`.
For prices we increase each bound by one. This leaves the feasible plans unchanged and makes
every forward arrow available in the residual network, even at suppliers with zero supply.
The reverse arrows enforce tightness wherever goods are shipped. We use
`TauCeti.isMinCost_iff_isConservative` and `TauCeti.IsConservative.exists_isPotential`
to find the prices directly in the subgroup containing the costs.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, March 23, 2017,
  §4.6, Application 4.3, p. 73 (transportation as a minimum-cost flow problem).
* [Tau Ceti, minimum-cost flow duality](https://github.com/TauCetiProject/TauCeti/pull/60329)
  for the use of `Quiver.Path.map_addWeight` to compare subgroup and ambient walk weights.
-/

public section

namespace TauCeti.Transportation

open Finset Sum

variable {ι κ K : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → K} {d : κ → K} {c X : ι → κ → K}

/-- A nonnegative shipment matrix with supplies `a` and demands `d` as its marginals.
For curried shipments this is membership in `Matrix.transportPolytope`. -/
abbrev IsTransportPlan [AddCommMonoid K] [LE K] (a : ι → K) (d : κ → K)
    (X : ι → κ → K) : Prop :=
  Matrix.of X ∈ Matrix.transportPolytope a d

/-- Shipments are nonnegative. -/
theorem IsTransportPlan.nonneg [AddCommMonoid K] [LE K] (hX : IsTransportPlan a d X) :
    ∀ i j, 0 ≤ X i j :=
  (Matrix.mem_transportPolytope.mp hX).1

/-- Each supplier ships its entire supply and each customer receives its demand. -/
theorem IsTransportPlan.marginals [AddCommMonoid K] [LE K] (hX : IsTransportPlan a d X) :
    Matrix.HasMarginals (Matrix.of X) a d :=
  (Matrix.mem_transportPolytope.mp hX).2

theorem isTransportPlan_iff [AddCommMonoid K] [LE K] :
    IsTransportPlan a d X ↔
      (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = a i) ∧ ∀ j, ∑ i, X i j = d j := by
  simp [IsTransportPlan]

/-- The cost of shipping the quantities `X` at unit costs `c`. -/
def transportCost [AddCommMonoid K] [Mul K] (c X : ι → κ → K) : K :=
  ∑ i, ∑ j, c i j * X i j

theorem transportCost_def [AddCommMonoid K] [Mul K] (c X : ι → κ → K) :
    transportCost c X = ∑ i, ∑ j, c i j * X i j :=
  (rfl)

@[simp] theorem transportCost_zero_right [NonUnitalNonAssocSemiring K] (c : ι → κ → K) :
    transportCost c 0 = 0 := by
  simp [transportCost_def]

@[simp] theorem transportCost_zero_left [NonUnitalNonAssocSemiring K] (X : ι → κ → K) :
    transportCost 0 X = 0 := by
  simp [transportCost_def]

@[simp] theorem transportCost_add_left [NonUnitalNonAssocSemiring K] (c c' X : ι → κ → K) :
    transportCost (c + c') X = transportCost c X + transportCost c' X := by
  simp [transportCost_def, add_mul, sum_add_distrib]

@[simp] theorem transportCost_add_right [NonUnitalNonAssocSemiring K] (c X Y : ι → κ → K) :
    transportCost c (X + Y) = transportCost c X + transportCost c Y := by
  simp [transportCost_def, mul_add, sum_add_distrib]

/-- Sending one unit along each pair of a bijection is a plan for unit supplies and demands. -/
@[simp↓]
theorem _root_.Equiv.isTransportPlan_toMatrix_toPEquiv [AddCommMonoid K] [One K]
    [LE K] [@Std.Refl K (· ≤ ·)] [ZeroLEOneClass K] [DecidableEq κ] (σ : ι ≃ κ) :
    IsTransportPlan 1 1 (σ.toPEquiv.toMatrix : Matrix ι κ K).row := by
  refine Matrix.mem_transportPolytope.2 ⟨fun i j ↦ ?_, σ.hasMarginals_toMatrix_toPEquiv⟩
  simp only [Matrix.row_apply, Matrix.of_apply, PEquiv.toMatrix_apply]
  exact ite_nonneg zero_le_one (Std.Refl.refl _)

/-- The cost of the plan of a bijection is the sum of the selected costs. -/
@[simp↓]
theorem transportCost_toMatrix_toPEquiv [NonAssocSemiring K]
    [DecidableEq κ] (c : ι → κ → K) (σ : ι ≃ κ) :
    transportCost c σ.toPEquiv.toMatrix.row = ∑ i, c i (σ i) := by
  simp [transportCost_def, Matrix.row_apply, mul_ite]

/-- A shipment cannot exceed the supply at its origin. -/
theorem IsTransportPlan.le_supply [AddCommMonoid K] [Preorder K] [AddLeftMono K]
    (hX : IsTransportPlan a d X) (i : ι) (j : κ) : X i j ≤ a i :=
  (hX.marginals.apply_le hX.nonneg i j).1

/-- A shipment cannot exceed the demand at its destination. -/
theorem IsTransportPlan.le_demand [AddCommMonoid K] [Preorder K] [AddLeftMono K]
    (hX : IsTransportPlan a d X) (i : ι) (j : κ) : X i j ≤ d j :=
  (hX.marginals.apply_le hX.nonneg i j).2

/-! ### Weak duality and complementary slackness -/

section Prices

variable {u : ι → K} {p : κ → K}

/-- Charging the two endpoint prices on each shipment gives the value of the price pair. -/
theorem IsTransportPlan.transportCost_add_prices [NonUnitalNonAssocSemiring K] [LE K]
    (hX : IsTransportPlan a d X) (u : ι → K) (p : κ → K) :
    transportCost (fun i j ↦ u i + p j) X = ∑ i, u i * a i + ∑ j, p j * d j := by
  simpa only [transportCost_def, Matrix.of_apply] using hX.marginals.sum_sum_add_mul u p

/-- **Weak duality.** Prices satisfying all route inequalities give a lower bound on cost. -/
theorem IsTransportPlan.dual_le_transportCost [NonUnitalNonAssocSemiring K]
    [Preorder K] [AddLeftMono K] [MulPosMono K]
    (hX : IsTransportPlan a d X) (h : ∀ i j, u i + p j ≤ c i j) :
    ∑ i, u i * a i + ∑ j, p j * d j ≤ transportCost c X := by
  rw [← hX.transportCost_add_prices, transportCost_def, transportCost_def]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (h i j) (hX.nonneg i j)

/-- **Complementary slackness.** A feasible pair of prices attains the cost of a plan exactly
when each route carrying a positive shipment is priced at its unit cost. -/
theorem IsTransportPlan.dual_eq_transportCost_iff [NonUnitalNonAssocSemiring K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] [MulPosStrictMono K]
    (hX : IsTransportPlan a d X) (h : ∀ i j, u i + p j ≤ c i j) :
    ∑ i, u i * a i + ∑ j, p j * d j = transportCost c X ↔
      ∀ i j, 0 < X i j → u i + p j = c i j := by
  have hle (i : ι) (j : κ) := mul_le_mul_of_nonneg_right (h i j) (hX.nonneg i j)
  rw [← hX.transportCost_add_prices, transportCost_def, transportCost_def,
    sum_eq_sum_iff_of_le (fun i _ ↦ sum_le_sum fun j _ ↦ hle i j)]
  simp only [mem_univ, forall_true_left, sum_eq_sum_iff_of_le (fun j _ ↦ hle _ j)]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rcases (hX.nonneg i j).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [imp_iff_right hp]
    refine ⟨fun he ↦ (h i j).eq_or_lt.resolve_right fun hlt ↦ ?_, fun he ↦ by rw [he]⟩
    exact (mul_lt_mul_of_pos_right hlt hp).ne he

end Prices

/-! ### The bipartite network -/

private abbrev Hom : ι ⊕ κ → ι ⊕ κ → Type
  | inl _, inr _ => Unit
  | _, _ => Empty

private instance instFintypeHom : ∀ x y : ι ⊕ κ, Fintype (Hom x y)
  | inl _, inr _ => inferInstanceAs (Fintype Unit)
  | inl _, inl _ => inferInstanceAs (Fintype Empty)
  | inr _, _ => inferInstanceAs (Fintype Empty)

private def assign (X : ι → κ → K) : Assignment (Hom (ι := ι) (κ := κ)) K
  | inl i, inr j, _ => X i j
  | inl _, inl _, e => nomatch e
  | inr _, _, e => nomatch e

private def entry (f : Assignment (Hom (ι := ι) (κ := κ)) K) (i : ι) (j : κ) : K :=
  f (x := inl i) (y := inr j) ()

omit [Fintype ι] [Fintype κ] in
private theorem entry_assign (X : ι → κ → K) : entry (assign X) = X :=
  rfl

private theorem flowCost_assign [NonUnitalNonAssocSemiring K] (c : ι → κ → K)
    (f : Assignment (Hom (ι := ι) (κ := κ)) K) :
    flowCost (assign c) f = transportCost c (entry f) := by
  simp [flowCost_def, Fintype.sum_sum_type, assign, transportCost_def, entry]

section Network

variable [AddCommGroup K]

private abbrev Flow [Preorder K] (a : ι → K) (d : κ → K) (b : ι → K) :=
  ExcessFlow 0 (assign fun i (_ : κ) ↦ b i) (Sum.elim (-a) d)

private theorem excessAt_eq_iff (f : Assignment (Hom (ι := ι) (κ := κ)) K) :
    excessAt f = Sum.elim (-a) d ↔ Matrix.HasMarginals (Matrix.of (entry f)) a d := by
  simp [funext_iff, Sum.forall, excessAt_def, Fintype.sum_sum_type, entry]

private theorem plan_of_flow [Preorder K] {b : ι → K} (f : Flow a d b) :
    IsTransportPlan a d (entry f.val) :=
  Matrix.mem_transportPolytope.mpr
    ⟨fun i j ↦ f.mem_Icc.1 (inl i) (inr j) (), (excessAt_eq_iff _).1 f.property.2⟩

private def toFlow [Preorder K] [AddLeftMono K]
    (hX : IsTransportPlan a d X) {b : ι → K} (hb : a ≤ b) : Flow a d b := by
  refine ⟨assign X, ?_, (excessAt_eq_iff _).2 (by rw [entry_assign]; exact hX.marginals)⟩
  constructor <;> rintro (i | j) (k | l) e <;> cases e
  · exact hX.nonneg i l
  · exact (hX.le_supply i l).trans (hb i)

private theorem toFlow_val [Preorder K] [AddLeftMono K]
    (hX : IsTransportPlan a d X) {b : ι → K} (hb : a ≤ b) :
    (toFlow hX hb).val = assign X :=
  rfl

end Network

/-! ### Integrality of the plan and the prices -/

section Optimality

omit [Fintype ι] [Fintype κ] in
private theorem assign_mem [AddGroup K] (H : AddSubgroup K) (hc : ∀ i j, c i j ∈ H)
    {x y : ι ⊕ κ} (e : Hom x y) : assign c e ∈ H := by
  cases x <;> cases y <;> cases e
  exact hc _ _

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If the marginals belong to an additive subgroup, there is a minimum-cost plan in that
subgroup whenever there is a plan at all. The costs are arbitrary. -/
theorem exists_isMinOn_transportCost_mem (c : ι → κ → K) (H : AddSubgroup K)
    (ha : ∀ i, a i ∈ H) (hd : ∀ j, d j ∈ H) (hne : ∃ X, IsTransportPlan a d X) :
    ∃ X, IsTransportPlan a d X ∧ IsMinOn (transportCost c) {Y | IsTransportPlan a d Y} X ∧
      ∀ i j, X i j ∈ H := by
  obtain ⟨X, hX⟩ := hne
  have hb : ∀ v, Sum.elim (-a) d v ∈ H := by
    rintro (i | j)
    · exact H.neg_mem (ha i)
    · exact hd j
  obtain ⟨f, hf, hmem⟩ := exists_isMinCost_mem (assign c) H (fun _ _ _ ↦ H.zero_mem)
    (fun _ _ e ↦ assign_mem H (fun i _ ↦ ha i) e) hb
    (lo := 0) (hi := assign fun i (_ : κ) ↦ a i) ⟨toFlow hX le_rfl⟩
  refine ⟨entry f.val, plan_of_flow f, isMinOn_iff.2 ?_, fun i j ↦
    hmem (x := inl i) (y := inr j) ()⟩
  intro Y hY
  have h := isMinCost_def.1 hf (toFlow hY le_rfl)
  rw [flowCost_assign, flowCost_assign, toFlow_val, entry_assign] at h
  exact h

/-- Adding one to the row bounds preserves optimality and leaves room on every route. -/
private theorem isMinCost_toFlow (hX : IsTransportPlan a d X)
    (hmin : IsMinOn (transportCost c) {Y | IsTransportPlan a d Y} X) :
    IsMinCost (assign c)
      (toFlow hX (b := fun i ↦ a i + 1) fun _ ↦ le_add_of_nonneg_right zero_le_one) := by
  refine isMinCost_def.2 fun f ↦ ?_
  rw [flowCost_assign, flowCost_assign, toFlow_val, entry_assign]
  exact isMinOn_iff.1 hmin _ (plan_of_flow f)

/-- Every cheapest plan admits prices in any additive subgroup containing the costs. Their
sum is bounded by the unit cost everywhere, with equality wherever the plan ships goods. -/
theorem IsTransportPlan.exists_tight_prices_mem (hX : IsTransportPlan a d X)
    (hmin : IsMinOn (transportCost c) {Y | IsTransportPlan a d Y} X)
    (H : AddSubgroup K) (hc : ∀ i j, c i j ∈ H) :
    ∃ (u : ι → K) (p : κ → K), (∀ i, u i ∈ H) ∧ (∀ j, p j ∈ H) ∧
      (∀ i j, u i + p j ≤ c i j) ∧ ∀ i j, 0 < X i j → u i + p j = c i j := by
  let cap := residualCapacity 0 (assign fun i (_ : κ) ↦ a i + 1) (assign X)
  -- Take walk weights in the ordered group of prices itself.
  let w : Assignment (PositiveHom cap) H := fun _ _ e ↦
    ⟨residualCost (assign c) e.val, by
      rcases e with ⟨e | e, -⟩ <;> simpa using assign_mem H hc e⟩
  have hw : IsConservative w := by
    refine isConservative_def.2 fun v P ↦ ?_
    rw [← Subtype.coe_le_coe, AddSubgroup.coe_zero, ← AddSubgroup.subtype_apply,
      @Quiver.Path.map_addWeight _ ⟨PositiveHom cap⟩]
    have hcons := (isMinCost_iff_isConservative _ _).1 (isMinCost_toFlow hX hmin)
    rw [toFlow_val] at hcons
    exact isConservative_def.1 hcons P
  obtain ⟨y, hy⟩ := hw.exists_isPotential
  let q : ι ⊕ κ → K := fun v ↦ y v
  have hq {x z : ι ⊕ κ} (e : ResidualHom Hom x z) (he : 0 < cap e) :
      q z ≤ q x + residualCost (assign c) e :=
    Subtype.coe_le_coe.2 (isPotential_def.1 hy ⟨e, he⟩)
  have hle (i : ι) (j : κ) : -q (inl i) + q (inr j) ≤ c i j := by
    rw [neg_add_le_iff_le_add]
    have hfwd := hq (Sum.inl () : ResidualHom Hom (inl i) (inr j)) (by
      simp only [cap, residualCapacity_inl, sub_pos]
      exact (hX.le_supply i j).trans_lt (lt_add_one _))
    rw [residualCost_inl] at hfwd
    exact hfwd
  refine ⟨fun i ↦ -q (inl i), fun j ↦ q (inr j), fun i ↦ H.neg_mem (y _).property,
    fun j ↦ (y _).property, hle, fun i j hij ↦ (hle i j).antisymm ?_⟩
  have hrev := hq (Sum.inr () : ResidualHom Hom (inr j) (inl i)) (by
    simp only [cap, residualCapacity_inr, Pi.zero_apply, sub_zero]
    exact hij)
  rw [residualCost_inr] at hrev
  exact le_neg_add_iff_add_le.mpr (le_add_neg_iff_add_le.mp hrev)

end Optimality

/-- **Transportation integrality and duality.** The least cost of a feasible plan equals the
greatest value of a feasible price pair. The plan can be chosen in any additive subgroup
containing the supplies and demands, and the prices in any subgroup containing the costs. -/
theorem isLeast_transportCost_isGreatest [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : ι → K) (d : κ → K) (c : ι → κ → K) (H₁ H₂ : AddSubgroup K)
    (ha : ∀ i, a i ∈ H₁) (hd : ∀ j, d j ∈ H₁) (hc : ∀ i j, c i j ∈ H₂)
    (hne : ∃ X, IsTransportPlan a d X) :
    ∃ m : K, IsLeast {x | ∃ X, IsTransportPlan a d X ∧ transportCost c X = x} m ∧
      IsGreatest {x | ∃ (u : ι → K) (p : κ → K), (∀ i j, u i + p j ≤ c i j) ∧
        ∑ i, u i * a i + ∑ j, p j * d j = x} m ∧
      (∃ X, IsTransportPlan a d X ∧ (∀ i j, X i j ∈ H₁) ∧ transportCost c X = m) ∧
      ∃ (u : ι → K) (p : κ → K), (∀ i j, u i + p j ≤ c i j) ∧ (∀ i, u i ∈ H₂) ∧
        (∀ j, p j ∈ H₂) ∧ ∑ i, u i * a i + ∑ j, p j * d j = m := by
  obtain ⟨X, hX, hmin, hmem⟩ := exists_isMinOn_transportCost_mem c H₁ ha hd hne
  obtain ⟨u, p, hu, hp, hle, htight⟩ := hX.exists_tight_prices_mem hmin H₂ hc
  have heq := (hX.dual_eq_transportCost_iff hle).2 htight
  refine ⟨transportCost c X, ⟨⟨X, hX, rfl⟩, ?_⟩, ⟨⟨u, p, hle, heq⟩, ?_⟩,
    ⟨X, hX, hmem, rfl⟩, u, p, hle, hu, hp, heq⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact isMinOn_iff.1 hmin _ hY
  · rintro _ ⟨v, q, hvq, rfl⟩
    exact hX.dual_le_transportCost hvq

end TauCeti.Transportation
