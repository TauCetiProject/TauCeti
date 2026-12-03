/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

/-!
# Consumer budget sets and local nonsatiation

The set `budgetSet` uses Mathlib's `dotProduct` to express affordability in the nonnegative
orthant. It is closed, is bounded and compact at strictly positive prices, is nonempty at
nonnegative income, and is empty at negative income when prices are nonnegative.
`LocallyNonsatiated` requires strictly better bundles arbitrarily close within that same orthant.
-/

public section

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι]

/-- At prices `p` and income `m`, the budget set consists of nonnegative bundles
whose cost is at most `m`. -/
def budgetSet (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ p ⬝ᵥ x ≤ m}

/-- A bundle belongs to `budgetSet p m` exactly when it is nonnegative and affordable. -/
@[simp] theorem mem_budgetSet_iff {p x : ι → ℝ} {m : ℝ} : x ∈ budgetSet p m ↔ 0 ≤ x ∧ p ⬝ᵥ x ≤ m :=
  Iff.rfl

/-- A utility `u` is locally nonsatiated if every positive-radius ball about a nonnegative
bundle contains a nonnegative bundle of strictly higher utility. See Border,
*Traditional Derivation*, definition before Lemma 1. -/
def LocallyNonsatiated (u : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, 0 ≤ x → ∀ ε > 0, ∃ z, 0 ≤ z ∧ dist z x < ε ∧ u x < u z

/-- A utility is locally nonsatiated exactly when every positive-radius ball about each
nonnegative bundle contains a nonnegative bundle of strictly higher utility. -/
@[simp] theorem locallyNonsatiated_iff (u : (ι → ℝ) → ℝ) :
    LocallyNonsatiated u ↔ ∀ x, 0 ≤ x → ∀ ε > 0, ∃ z, 0 ≤ z ∧ dist z x < ε ∧ u x < u z :=
  Iff.rfl

/-- Utility given by the quantity of good `i` is locally nonsatiated. -/
theorem LocallyNonsatiated.coordinate (i : ι) : LocallyNonsatiated (fun x : ι → ℝ => x i) := by
  apply (locallyNonsatiated_iff (fun x : ι → ℝ => x i)).2
  intro x hx ε hε
  refine ⟨fun j => x j + ε / 2, fun j => add_nonneg (hx j) (half_pos hε).le, ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).2
    intro j
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · exact lt_add_of_pos_right _ (half_pos hε)

/-- The zero bundle makes `budgetSet p m` nonempty at nonnegative income. -/
theorem budgetSet_nonempty (p : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) : (budgetSet p m).Nonempty := by
  refine ⟨0, mem_budgetSet_iff.2 ⟨le_rfl, ?_⟩⟩
  simpa only [dotProduct_zero] using hm

/-- The budget set is closed for all prices and incomes. -/
theorem isClosed_budgetSet (p : ι → ℝ) (m : ℝ) : IsClosed (budgetSet p m) := by
  have hcost : Continuous (fun x : ι → ℝ => p ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  have hclosed : IsClosed (Set.Ici (0 : ι → ℝ) ∩ {x | p ⬝ᵥ x ≤ m}) :=
    isClosed_Ici.inter (isClosed_le hcost continuous_const)
  exact hclosed

/-- At strictly positive prices, every affordable bundle has these coordinate bounds. -/
theorem budgetSet_subset_Icc {p : ι → ℝ} (hp : ∀ i, 0 < p i) (m : ℝ) :
    budgetSet p m ⊆ Set.Icc 0 (fun i => m / p i) := by
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  refine ⟨hx₀, fun i => (le_div_iff₀ (hp i)).2 ?_⟩
  have hterm : p i * x i ≤ p ⬝ᵥ x :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hx₀ j)) (Finset.mem_univ i)
  simpa only [mul_comm (x i) (p i)] using hterm.trans hxcost

/-- At strictly positive prices the budget set is compact, even at negative income. -/
theorem isCompact_budgetSet {p : ι → ℝ} (hp : ∀ i, 0 < p i) (m : ℝ) :
    IsCompact (budgetSet p m) := by
  refine (isCompact_Icc (a := 0) (b := fun i => m / p i)).of_isClosed_subset
    (isClosed_budgetSet p m) (budgetSet_subset_Icc hp m)

/-- At strictly positive prices the budget set is bounded. -/
theorem isBounded_budgetSet {p : ι → ℝ} (hp : ∀ i, 0 < p i) (m : ℝ) :
    Bornology.IsBounded (budgetSet p m) :=
  (isCompact_budgetSet hp m).isBounded

/-- At nonnegative prices no bundle is affordable when income is negative. -/
theorem budgetSet_eq_empty_of_neg {p : ι → ℝ} (hp : 0 ≤ p) {m : ℝ} (hm : m < 0) :
    budgetSet p m = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  have hcost : 0 ≤ p ⬝ᵥ x := dotProduct_nonneg_of_nonneg hp hx₀
  exact hm.not_ge (hcost.trans hxcost)

end TauCeti.ConsumerTheoryDuality
