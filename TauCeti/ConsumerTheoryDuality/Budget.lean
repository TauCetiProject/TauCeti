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
nonnegative income, and is empty at negative income when prices are nonnegative. It grows with
income, shrinks with prices, and is unchanged by common positive scaling of prices and income.
At strictly positive prices, `budgetSet_zero_income` identifies the budget set at zero income.
A bundle affordable at a convex combination of two price-income pairs is affordable at one of
them. `LocallyNonsatiated` requires strictly better bundles arbitrarily close within that same
orthant, so a bundle that leaves income unspent is beaten by an affordable one.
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

/-- Every affordable bundle lies in the nonnegative orthant. -/
theorem budgetSet_subset_Ici (p : ι → ℝ) (m : ℝ) : budgetSet p m ⊆ Set.Ici 0 :=
  fun _ hx => (mem_budgetSet_iff.1 hx).1

/-- Increasing income preserves affordability at fixed prices. -/
theorem budgetSet_mono_right (p : ι → ℝ) {m m' : ℝ} (hm : m ≤ m') :
    budgetSet p m ⊆ budgetSet p m' := by
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  exact mem_budgetSet_iff.2 ⟨hx₀, hxcost.trans hm⟩

/-- Increasing prices coordinatewise can only shrink the budget set at fixed income. -/
theorem budgetSet_antitone_left {p q : ι → ℝ} (hpq : p ≤ q) (m : ℝ) :
    budgetSet q m ⊆ budgetSet p m := by
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  have hcost : p ⬝ᵥ x ≤ q ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hpq hx₀
  exact mem_budgetSet_iff.2 ⟨hx₀, hcost.trans hxcost⟩

/-- Scaling prices and income by the same positive factor leaves the budget set unchanged. -/
@[simp] theorem budgetSet_smul (p : ι → ℝ) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    budgetSet (t • p) (t * m) = budgetSet p m := by
  ext x
  simp only [mem_budgetSet_iff, smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ ht]

/-- A bundle affordable at a convex combination of the price-income pairs `(p, m)` and `(q, n)`
is affordable at one of them. -/
theorem budgetSet_smul_add_smul_subset_union (p q : ι → ℝ) (m n : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    budgetSet (a • p + b • q) (a * m + b * n) ⊆ budgetSet p m ∪ budgetSet q n := by
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hxcost
  by_contra h
  simp only [Set.mem_union, mem_budgetSet_iff, hx₀, true_and, not_or, not_le] at h
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith [h.2]
  · nlinarith [mul_lt_mul_of_pos_left h.1 ha', mul_le_mul_of_nonneg_left h.2.le hb]

/-- A utility `u` is locally nonsatiated if every positive-radius ball about a nonnegative
bundle contains a nonnegative bundle of strictly higher utility. See Border,
*Traditional Derivation*, definition before Lemma 1. -/
def LocallyNonsatiated (u : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, 0 ≤ x → ∀ ε > 0, ∃ z, 0 ≤ z ∧ dist z x < ε ∧ u x < u z

-- Keep this out of the simp set so that simp preserves named `LocallyNonsatiated` hypotheses.
/-- A utility is locally nonsatiated exactly when every positive-radius ball about each
nonnegative bundle contains a nonnegative bundle of strictly higher utility. -/
theorem locallyNonsatiated_iff (u : (ι → ℝ) → ℝ) :
    LocallyNonsatiated u ↔ ∀ x, 0 ≤ x → ∀ ε > 0, ∃ z, 0 ≤ z ∧ dist z x < ε ∧ u x < u z :=
  Iff.rfl

/-- Under local nonsatiation, a nonnegative bundle costing strictly less than `m` is beaten by
some bundle of `budgetSet p m`. -/
theorem LocallyNonsatiated.exists_mem_budgetSet_lt {u : (ι → ℝ) → ℝ} (hlns : LocallyNonsatiated u)
    {p x : ι → ℝ} {m : ℝ} (hx : 0 ≤ x) (hxm : p ⬝ᵥ x < m) : ∃ z ∈ budgetSet p m, u x < u z := by
  have hcost : Continuous (fun y : ι → ℝ => p ⬝ᵥ y) := continuous_const.dotProduct continuous_id
  have hopen : IsOpen {y : ι → ℝ | p ⬝ᵥ y < m} := isOpen_lt hcost continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxm
  obtain ⟨z, hz₀, hzDist, hxz⟩ := (locallyNonsatiated_iff u).mp hlns x hx ε hε
  exact ⟨z, mem_budgetSet_iff.2 ⟨hz₀, (hball (Metric.mem_ball.mpr hzDist)).le⟩, hxz⟩

/-- Utility given by the quantity of good `i` is locally nonsatiated. -/
theorem locallyNonsatiated_apply (i : ι) : LocallyNonsatiated (fun x : ι → ℝ => x i) := by
  apply (locallyNonsatiated_iff (fun x : ι → ℝ => x i)).2
  intro x hx ε hε
  refine ⟨fun j => x j + ε / 2, fun j => add_nonneg (hx j) (half_pos hε).le, ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).2
    intro j
    simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)] using
      half_lt_self hε
  · exact lt_add_of_pos_right _ (half_pos hε)

/-- The zero bundle makes `budgetSet p m` nonempty at nonnegative income. -/
theorem nonempty_budgetSet (p : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) : (budgetSet p m).Nonempty := by
  refine ⟨0, mem_budgetSet_iff.2 ⟨le_rfl, ?_⟩⟩
  simpa only [dotProduct_zero] using hm

/-- The budget set is closed for all prices and incomes. -/
theorem isClosed_budgetSet (p : ι → ℝ) (m : ℝ) : IsClosed (budgetSet p m) := by
  have hcost : Continuous (fun x : ι → ℝ => p ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  rw [budgetSet, Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_id).inter (isClosed_le hcost continuous_const)

/-- At strictly positive prices, every affordable bundle has these coordinate bounds. -/
theorem budgetSet_subset_Icc {p : ι → ℝ} (hp : ∀ i, 0 < p i) (m : ℝ) :
    budgetSet p m ⊆ Set.Icc 0 (fun i => m / p i) := by
  intro x hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hx
  refine ⟨hx₀, fun i => (le_div_iff₀' (hp i)).2 ?_⟩
  have hterm : p i * x i ≤ ∑ j, p j * x j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hx₀ j)) (Finset.mem_univ i)
  rw [dotProduct] at hxcost
  exact hterm.trans hxcost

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

/-- At strictly positive prices and zero income, the budget set consists only of the zero bundle. -/
@[simp] theorem budgetSet_zero_income {p : ι → ℝ} (hp : ∀ i, 0 < p i) : budgetSet p 0 = {0} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hbounds : x ∈ Set.Icc 0 (fun i => 0 / p i) := budgetSet_subset_Icc hp 0 hx
    have hxle : x ≤ 0 := fun i => (hbounds.2 i).trans_eq (zero_div (p i))
    exact Set.mem_singleton_iff.mpr (le_antisymm hxle hbounds.1)
  · exact Set.singleton_subset_iff.mpr (by simp)

end TauCeti.ConsumerTheoryDuality
