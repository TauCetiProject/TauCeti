/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.LocalProduct.FullShift
import TauCeti.Dynamics.Transitive
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# The monotone shift: signed transitivity without unique equilibrium states

The *monotone shift* is the left shift on the closed, shift-invariant subspace of nondecreasing
two-sided binary sequences `monotoneShiftSet = {x : ℤ → Bool | Monotone x}`, endowed with the
two-sided sequence metric `SymbolicDynamics.FullShift.twoSidedMetricSpace`.

Every point of `monotoneShiftSet` is either constant (`constFalse` or `constTrue`) or a single
switch sequence `switch k = fun i ↦ decide (k ≤ i)` that switches from `false` to `true` at `k`.
The switch sequences form a single wandering `ℤ`-orbit accumulating on `constFalse` as `k → +∞`
and on `constTrue` as `k → -∞`, so:

* `monotoneShift` has hyperbolic local product structure
  (`hasHyperbolicLocalProductStructure_monotoneShift`);
* its `ℤ`-action is topologically transitive (`isTopologicallyTransitive_zpowers_monotoneShift`),
  witnessed by the dense orbit of `switch 0` (`dense_orbit_switch_zero`);
* it is **not** topologically transitive in forward time
  (`not_isTopologicallyTransitive_monotoneShift`), its only periodic points are `constFalse` and
  `constTrue` (`periodicPts_monotoneShift_eq`), and they are not dense
  (`not_dense_periodicPts_monotoneShift`);
* its topological entropy is `0` (`coverEntropy_monotoneShift_eq_zero`), every finite invariant
  measure is supported on `{constFalse, constTrue}`
  (`measure_eq_add_dirac_of_measurePreserving`), and the equilibrium states of the zero
  potential are precisely the invariant probabilities
  (`isEquilibriumState_zero_iff_mem_invariantProbabilities`), of which there are infinitely many
  (`infinite_setOf_isEquilibriumState_zero`).

This shows that forward transitivity cannot be weakened to signed-time transitivity in the
characterization of unique equilibrium states and density of periodic points for homeomorphisms
with hyperbolic local product structure.
-/

public section

open Dynamics Filter Function MeasureTheory Set SymbolicDynamics.FullShift TauCeti
open scoped ENNReal NNReal Topology Uniformity

namespace TauCeti.Examples.MonotoneShift

attribute [local instance] twoSidedMetricSpace

/-! ### The space and the shift homeomorphism -/

/-- The set of nondecreasing two-sided binary sequences. -/
def monotoneShiftSet : Set (ℤ → Bool) :=
  {x | Monotone x}

@[simp]
theorem mem_monotoneShiftSet {x : ℤ → Bool} : x ∈ monotoneShiftSet ↔ Monotone x :=
  Iff.rfl

/-- The set of nondecreasing two-sided binary sequences is closed. -/
theorem isClosed_monotoneShiftSet : IsClosed monotoneShiftSet := by
  let : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  exact isClosed_monotone

/-- The set of nondecreasing two-sided binary sequences is compact. -/
theorem isCompact_monotoneShiftSet : IsCompact monotoneShiftSet :=
  isClosed_monotoneShiftSet.isCompact

instance : CompactSpace monotoneShiftSet :=
  isCompact_iff_compactSpace.mp isCompact_monotoneShiftSet

/-- The constant-`false` sequence in `monotoneShiftSet`. -/
def constFalse : monotoneShiftSet :=
  ⟨fun _ ↦ false, monotone_const⟩

/-- The constant-`true` sequence in `monotoneShiftSet`. -/
def constTrue : monotoneShiftSet :=
  ⟨fun _ ↦ true, monotone_const⟩

/-- The switch sequence that is `false` on `i < k` and `true` on `k ≤ i`. -/
def switch (k : ℤ) : monotoneShiftSet :=
  ⟨fun i ↦ decide (k ≤ i), fun i j hij ↦ by
    by_cases h : k ≤ i
    · simp [h, le_trans h hij]
    · simp [h]⟩

instance : Nonempty monotoneShiftSet :=
  ⟨constFalse⟩

@[simp]
theorem constFalse_apply (i : ℤ) : (constFalse : ℤ → Bool) i = false :=
  (rfl)

@[simp]
theorem constTrue_apply (i : ℤ) : (constTrue : ℤ → Bool) i = true :=
  (rfl)

@[simp]
theorem switch_apply (k i : ℤ) : (switch k : ℤ → Bool) i = decide (k ≤ i) :=
  (rfl)

@[simp]
theorem constFalse_ne_constTrue : constFalse ≠ constTrue := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  simp at this

@[simp]
theorem switch_ne_constFalse (k : ℤ) : switch k ≠ constFalse := by
  intro h
  have := congrFun (congrArg Subtype.val h) k
  simp at this

@[simp]
theorem switch_ne_constTrue (k : ℤ) : switch k ≠ constTrue := by
  intro h
  have := congrFun (congrArg Subtype.val h) (k - 1)
  simp at this

theorem switch_injective : Injective switch := by
  intro k₁ k₂ h
  have heq (i : ℤ) : k₁ ≤ i ↔ k₂ ≤ i := by
    simpa [switch_apply] using congrFun (congrArg Subtype.val h) i
  exact le_antisymm ((heq k₂).2 le_rfl) ((heq k₁).1 le_rfl)

@[simp]
theorem switch_inj {k l : ℤ} : switch k = switch l ↔ k = l :=
  switch_injective.eq_iff

/-- Shifting preserves monotonicity of two-sided binary sequences. -/
theorem monotone_shift_iff {x : ℤ → Bool} : Monotone (shift (1 : ℤ) x) ↔ Monotone x := by
  refine ⟨fun h a b hab ↦ ?_,
    fun h a b hab ↦ h (by simpa [shift_apply] using add_le_add_right hab 1)⟩
  simpa [shift_apply] using h (a := a - 1) (b := b - 1) (by omega)

/-- The monotone shift: the left shift restricted to `monotoneShiftSet`. -/
noncomputable def monotoneShift : monotoneShiftSet ≃ₜ monotoneShiftSet :=
  (shiftHomeomorph (A := Bool) (1 : ℤ)).subtype (p := (· ∈ monotoneShiftSet))
    (q := (· ∈ monotoneShiftSet)) fun x ↦ by
      simp only [mem_monotoneShiftSet, coe_shiftHomeomorph]
      exact monotone_shift_iff.symm

@[simp]
theorem monotoneShift_apply (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift x : ℤ → Bool) i = (x : ℤ → Bool) (i + 1) := by
  simp [monotoneShift, Homeomorph.subtype, shift_apply, add_comm]

@[simp]
theorem monotoneShift_symm_apply (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift.symm x : ℤ → Bool) i = (x : ℤ → Bool) (i - 1) := by
  simp [monotoneShift, Homeomorph.subtype, shiftHomeomorph_symm, shift_apply, sub_eq_neg_add]

private theorem val_iterate_monotoneShift (n : ℕ) (x : monotoneShiftSet) :
    (monotoneShift^[n] x : ℤ → Bool) = (shiftHomeomorph (A := Bool) (1 : ℤ))^[n] x.val :=
  (Function.Semiconj.iterate_right (fun y ↦ by
    funext i; simp [monotoneShift_apply, coe_shiftHomeomorph, shift_apply, add_comm]) n) x

private theorem val_symm_iterate_monotoneShift (n : ℕ) (x : monotoneShiftSet) :
    (monotoneShift.symm^[n] x : ℤ → Bool) =
      (shiftHomeomorph (A := Bool) (1 : ℤ)).symm^[n] x.val :=
  (Function.Semiconj.iterate_right (fun y ↦ by
    funext i
    simp [monotoneShift_symm_apply, shiftHomeomorph_symm, coe_shiftHomeomorph, shift_apply,
      sub_eq_neg_add]) n) x

@[simp]
theorem monotoneShift_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  rw [val_iterate_monotoneShift, coe_shiftHomeomorph, shift_iterate, shift_apply,
    nsmul_eq_mul, mul_one, add_comm]

@[simp]
theorem monotoneShift_symm_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift.symm^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i - n) := by
  rw [val_symm_iterate_monotoneShift, shiftHomeomorph_symm, coe_shiftHomeomorph,
    shift_iterate, shift_apply, nsmul_eq_mul, mul_neg, mul_one, sub_eq_neg_add]

@[simp]
theorem monotoneShift_zpow_apply (n : ℤ) (x : monotoneShiftSet) (i : ℤ) :
    ((monotoneShift ^ n) x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  cases n with
  | ofNat n =>
    simp [zpow_natCast, Homeomorph.coe_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Homeomorph.inv_def, Homeomorph.coe_pow,
      monotoneShift_symm_iterate_apply]
    have : i - ((n + 1 : ℕ) : ℤ) = i + Int.negSucc n := by omega
    rw [this]

@[simp]
theorem monotoneShift_constFalse : monotoneShift constFalse = constFalse := by
  ext i; simp

@[simp]
theorem monotoneShift_constTrue : monotoneShift constTrue = constTrue := by
  ext i; simp

@[simp]
theorem monotoneShift_symm_constFalse : monotoneShift.symm constFalse = constFalse :=
  monotoneShift.symm_apply_eq.2 monotoneShift_constFalse.symm

@[simp]
theorem monotoneShift_symm_constTrue : monotoneShift.symm constTrue = constTrue :=
  monotoneShift.symm_apply_eq.2 monotoneShift_constTrue.symm

@[simp]
theorem monotoneShift_switch (k : ℤ) : monotoneShift (switch k) = switch (k - 1) := by
  ext i; simp only [monotoneShift_apply, switch_apply, decide_eq_decide]; omega

@[simp]
theorem monotoneShift_symm_switch (k : ℤ) : monotoneShift.symm (switch k) = switch (k + 1) := by
  ext i; simp only [monotoneShift_symm_apply, switch_apply, decide_eq_decide]; omega

@[simp]
theorem monotoneShift_iterate_switch (n : ℕ) (k : ℤ) :
    monotoneShift^[n] (switch k) = switch (k - n) := by
  ext i; simp only [monotoneShift_iterate_apply, switch_apply, decide_eq_decide]; omega

@[simp]
theorem monotoneShift_zpow_switch (n : ℤ) (k : ℤ) :
    (monotoneShift ^ n) (switch k) = switch (k - n) := by
  ext i; simp only [monotoneShift_zpow_apply, switch_apply, decide_eq_decide]; omega

/-! ### Classification of points -/

/-- Every nondecreasing two-sided binary sequence is `constFalse`, `constTrue`, or a single switch
sequence `switch k`. -/
theorem eq_constFalse_or_eq_constTrue_or_exists_switch (x : monotoneShiftSet) :
    x = constFalse ∨ x = constTrue ∨ ∃ k : ℤ, x = switch k := by
  by_cases ht : ∃ j : ℤ, (x : ℤ → Bool) j = true
  · by_cases hf : ∃ i : ℤ, (x : ℤ → Bool) i = false
    · obtain ⟨a, ha⟩ := hf
      have hbdd : ∃ b : ℤ, ∀ z : ℤ, (x : ℤ → Bool) z = true → b ≤ z := ⟨a, fun z hz ↦ by
        by_contra h
        have hza := x.property (le_of_not_ge h)
        rw [hz, ha] at hza
        exact absurd hza (by decide)⟩
      obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd hbdd ht
      refine .inr (.inr ⟨k, Subtype.ext (funext fun i ↦ ?_)⟩)
      by_cases hi : k ≤ i
      · have hle := x.property hi
        simp only [hk, Bool.le_iff_imp, true_implies] at hle
        simp [switch_apply, hi, hle]
      · have hfalse : (x : ℤ → Bool) i ≠ true := fun h ↦ hi (hmin i h)
        simp [switch_apply, hi, Bool.eq_false_of_not_eq_true hfalse]
    · refine .inr (.inl (Subtype.ext (funext fun i ↦ ?_)))
      push Not at hf
      exact Bool.eq_true_of_not_eq_false (hf i)
  · refine .inl (Subtype.ext (funext fun i ↦ ?_))
    push Not at ht
    exact Bool.eq_false_of_not_eq_true (ht i)

/-! ### Hyperbolic local product structure -/

/-- The monotone shift has hyperbolic local product structure, inheriting the metric and
contraction constants from the full two-sided shift. -/
theorem hasHyperbolicLocalProductStructure_monotoneShift :
    monotoneShift.HasHyperbolicLocalProductStructure where
  inter_nonempty δ hδ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    have hn' : (1 / 2 : ℝ) ^ (n + 1) ≤ δ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans hn.le
    refine ⟨(1 / 2) ^ (n + 1), by positivity, fun x z hxz ↦ ?_⟩
    have hag : ∀ i : ℤ, i.natAbs ≤ n + 1 → (x : ℤ → Bool) i = (z : ℤ → Bool) i :=
      dist_twoSided_lt_iff.1 hxz
    have h0 : (x : ℤ → Bool) 0 = (z : ℤ → Bool) 0 := hag 0 (by simp)
    let y : ℤ → Bool := fun i ↦ if 0 ≤ i then (x : ℤ → Bool) i else (z : ℤ → Bool) i
    have hymono : Monotone y := by
      intro i j hij
      by_cases hi : 0 ≤ i
      · simpa [y, hi, hi.trans hij] using x.property hij
      · by_cases hj : 0 ≤ j
        · simp only [y, hi, hj, ↓reduceIte]
          exact (z.property (le_of_not_ge hi)).trans (h0.symm ▸ x.property hj)
        · simpa [y, hi, hj] using z.property hij
    have hys : y ∈ localStableSet (shiftHomeomorph (A := Bool) (1 : ℤ)) x.val
        ((1 / 2) ^ (n + 1)) :=
      mem_localStableSet_shiftHomeomorph_iff.2 fun i hi ↦ by
        dsimp only [y]; split_ifs with hi0
        · rfl
        · exact hag i (by omega)
    have hyu : y ∈ (shiftHomeomorph (A := Bool) (1 : ℤ)).localUnstableSet z.val
        ((1 / 2) ^ (n + 1)) :=
      mem_localUnstableSet_shiftHomeomorph_iff.2 fun i hi ↦ by
        dsimp only [y]; split_ifs with hi0
        · exact (hag i (by omega)).symm
        · rfl
    refine ⟨⟨y, hymono⟩, localStableSet_mono hn' ?_, Homeomorph.localUnstableSet_mono hn' ?_⟩
    · refine mem_localStableSet_iff.2 fun k ↦ ?_
      simpa only [Subtype.dist_eq, val_iterate_monotoneShift] using mem_localStableSet_iff.1 hys k
    · refine Homeomorph.mem_localUnstableSet_iff.2 fun k ↦ ?_
      simpa only [Subtype.dist_eq, val_symm_iterate_monotoneShift] using
        Homeomorph.mem_localUnstableSet_iff.1 hyu k
  contraction := by
    obtain ⟨δ, hδ, r, hr, c, hc, hs, hu⟩ :=
      (hasHyperbolicLocalProductStructure_shiftHomeomorph (A := Bool)).contraction
    refine ⟨δ, hδ, r, hr, c, hc, fun x y h n ↦ ?_, fun x y h n ↦ ?_⟩
    · simpa only [Subtype.dist_eq, val_iterate_monotoneShift] using
        hs (x := x.val) (y := y.val) (mem_localStableSet_iff.2 fun k ↦ by
          simpa only [Subtype.dist_eq, val_iterate_monotoneShift] using
            mem_localStableSet_iff.1 h k) n
    · simpa only [Subtype.dist_eq, val_symm_iterate_monotoneShift] using
        hu (x := x.val) (y := y.val) (Homeomorph.mem_localUnstableSet_iff.2 fun k ↦ by
          simpa only [Subtype.dist_eq, val_symm_iterate_monotoneShift] using
            Homeomorph.mem_localUnstableSet_iff.1 h k) n

/-! ### Signed transitivity, forward non-transitivity, and periodic points -/

/-- As `k → +∞`, the switch sequence `switch k` converges to `constFalse`. -/
theorem tendsto_switch_atTop : Tendsto switch atTop (𝓝 constFalse) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(n : ℤ) + 1, fun k hk ↦ ?_⟩
  refine (dist_twoSided_lt_iff.2 fun i hi ↦ ?_).trans hn
  simp only [switch_apply, constFalse_apply, decide_eq_false_iff_not]
  omega

/-- As `k → -∞`, the switch sequence `switch k` converges to `constTrue`. -/
theorem tendsto_switch_atBot : Tendsto switch atBot (𝓝 constTrue) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atBot.2 ⟨-(n : ℤ) - 1, fun k hk ↦ ?_⟩
  refine (dist_twoSided_lt_iff.2 fun i hi ↦ ?_).trans hn
  simp only [switch_apply, constTrue_apply, decide_eq_true_eq]
  omega

/-- The `ℤ`-orbit of `switch 0` is dense in `monotoneShiftSet`. -/
theorem dense_orbit_switch_zero :
    Dense (MulAction.orbit (Subgroup.zpowers monotoneShift) (switch 0)) := by
  have hmem (k : ℤ) : switch k ∈ MulAction.orbit (Subgroup.zpowers monotoneShift) (switch 0) :=
    MulAction.mem_orbit_zpowers_iff.2
      ⟨-k, by rw [Homeomorph.smul_def, monotoneShift_zpow_switch]; simp⟩
  intro x
  rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨k, rfl⟩
  · exact mem_closure_of_tendsto tendsto_switch_atTop (Eventually.of_forall hmem)
  · exact mem_closure_of_tendsto tendsto_switch_atBot (Eventually.of_forall hmem)
  · exact subset_closure (hmem k)

/-- The `ℤ`-action of the monotone shift is topologically transitive. -/
theorem isTopologicallyTransitive_zpowers_monotoneShift :
    MulAction.IsTopologicallyTransitive (Subgroup.zpowers monotoneShift) monotoneShiftSet :=
  MulAction.isTopologicallyTransitive_of_dense_orbit dense_orbit_switch_zero

/-- The monotone shift is not topologically transitive in forward time: the clopen cylinder
`{x | x 0 = true}` is forward invariant and disjoint from `{x | x 0 = false}`. -/
theorem not_isTopologicallyTransitive_monotoneShift :
    ¬ MulAction.IsTopologicallyTransitive (IterateMulAct ⇑monotoneShift) monotoneShiftSet := by
  intro h
  have hcont : Continuous fun x : monotoneShiftSet ↦ (x : ℤ → Bool) 0 :=
    (continuous_apply 0).comp continuous_subtypeVal
  let U : Set monotoneShiftSet := {x | (x : ℤ → Bool) 0 = true}
  let V : Set monotoneShiftSet := {x | (x : ℤ → Bool) 0 = false}
  have hU : IsOpen U := (isOpen_discrete {true}).preimage hcont
  have hV : IsOpen V := (isOpen_discrete {false}).preimage hcont
  obtain ⟨⟨n⟩, _, ⟨x, hxU, rfl⟩, hxV⟩ :=
    h.exists_smul_inter hU ⟨constTrue, rfl⟩ hV ⟨constFalse, rfl⟩
  simp only [IterateMulAct.mk_smul] at hxV
  have hnx : (monotoneShift^[n] x : ℤ → Bool) 0 = false := hxV
  rw [monotoneShift_iterate_apply, zero_add] at hnx
  have hle := x.property (Int.natCast_nonneg n)
  have hx0 : (x : ℤ → Bool) 0 = true := hxU
  rw [hx0, hnx] at hle
  exact absurd hle (by decide)

/-- The periodic points of the monotone shift are precisely `constFalse` and `constTrue`. -/
theorem periodicPts_monotoneShift_eq :
    periodicPts monotoneShift = {constFalse, constTrue} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hx⟩
    rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨k, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
    · rw [IsPeriodicPt, IsFixedPt, monotoneShift_iterate_switch] at hx
      have := switch_injective hx
      omega
  · rintro (rfl | rfl)
    · exact ⟨1, one_pos, by simp [IsPeriodicPt, IsFixedPt]⟩
    · exact ⟨1, one_pos, by simp [IsPeriodicPt, IsFixedPt]⟩

/-- Each switch sequence is an isolated point of `monotoneShiftSet`. -/
theorem isOpen_singleton_switch (k : ℤ) : IsOpen ({switch k} : Set monotoneShiftSet) := by
  have h : ({switch k} : Set monotoneShiftSet) =
      {x : monotoneShiftSet | (x : ℤ → Bool) (k - 1) = false} ∩
      {x : monotoneShiftSet | (x : ℤ → Bool) k = true} := by
    refine Set.ext fun x ↦ ?_
    simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : k ≤ i
      · have hle := x.property hi
        simp only [h2, Bool.le_iff_imp, true_implies] at hle
        simp [switch_apply, hi, hle]
      · have hle := x.property (show i ≤ k - 1 by omega)
        rw [h1] at hle
        simp [switch_apply, hi, eq_bot_iff.mpr hle]
  have hcont (i : ℤ) : Continuous fun x : monotoneShiftSet ↦ (x : ℤ → Bool) i :=
    (continuous_apply i).comp continuous_subtypeVal
  have h1 : IsOpen {x : monotoneShiftSet | (x : ℤ → Bool) (k - 1) = false} :=
    (isOpen_discrete {false}).preimage (hcont (k - 1))
  have h2 : IsOpen {x : monotoneShiftSet | (x : ℤ → Bool) k = true} :=
    (isOpen_discrete {true}).preimage (hcont k)
  rw [h]
  exact h1.inter h2

/-- The periodic points of the monotone shift are not dense. -/
theorem not_dense_periodicPts_monotoneShift : ¬ Dense (periodicPts monotoneShift) := by
  intro hd
  have hmem := hd.mem_of_isOpen_singleton (isOpen_singleton_switch 0)
  rw [periodicPts_monotoneShift_eq] at hmem
  simp at hmem

/-! ### Zero topological entropy -/

/-- At scale `(1 / 2) ^ m`, the minimal `n`-step dynamical cover of `monotoneShift` has at most
`n + (2 * m + 3)` points. -/
theorem coverMincard_monotoneShift_le (m n : ℕ) :
    coverMincard monotoneShift univ {p | dist p.1 p.2 < (1 / 2) ^ m} n ≤ n + (2 * m + 3) := by
  classical
  let s : Finset monotoneShiftSet :=
    insert constFalse (insert constTrue ((Finset.Icc (-(m : ℤ)) (n + m : ℤ)).image switch))
  have hcover : IsDynCoverOf monotoneShift univ {p | dist p.1 p.2 < (1 / 2) ^ m} n (s : Set _) := by
    have hrefl (x : monotoneShiftSet) :
        (x, x) ∈ dynEntourage monotoneShift {p | dist p.1 p.2 < (1 / 2) ^ m} n :=
      mem_dynEntourage.2 fun _ _ ↦ by simp
    intro x _
    rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨constFalse, by simp [s], hrefl _⟩
    · exact ⟨constTrue, by simp [s], hrefl _⟩
    · by_cases hlo : k < -(m : ℤ)
      · refine ⟨constTrue, by simp [s], mem_dynEntourage.2 fun j _ ↦ ?_⟩
        refine dist_twoSided_lt_iff.2 fun i hi ↦ ?_
        rw [monotoneShift_iterate_apply, switch_apply, monotoneShift_iterate_apply, constTrue_apply]
        exact decide_eq_true (by omega)
      · by_cases hhi : (n + m : ℤ) < k
        · refine ⟨constFalse, by simp [s], mem_dynEntourage.2 fun j hj ↦ ?_⟩
          refine dist_twoSided_lt_iff.2 fun i hi ↦ ?_
          rw [monotoneShift_iterate_apply, switch_apply, monotoneShift_iterate_apply,
            constFalse_apply]
          exact decide_eq_false (by omega)
        · refine ⟨switch k, ?_, hrefl _⟩
          have hk : k ∈ Finset.Icc (-(m : ℤ)) (n + m : ℤ) :=
            Finset.mem_Icc.2 ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
          exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem switch hk)))
  have hcard : s.card ≤ n + (2 * m + 3) := by
    have hIcc : (Finset.Icc (-(m : ℤ)) (n + m : ℤ)).card = n + (2 * m + 1) := by
      rw [Int.card_Icc]
      omega
    calc s.card ≤ (insert constTrue ((Finset.Icc (-(m : ℤ)) (n + m : ℤ)).image switch)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((Finset.Icc (-(m : ℤ)) (n + m : ℤ)).image switch).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ (Finset.Icc (-(m : ℤ)) (n + m : ℤ)).card + 1 + 1 := by
          gcongr; exact Finset.card_image_le
      _ = n + (2 * m + 3) := by rw [hIcc]; omega
  exact hcover.coverMincard_le_card.trans (by exact_mod_cast hcard)

/-- A shifted linear sequence `n ↦ n + C` has nonpositive upper exponential growth. -/
private theorem expGrowthSup_add_le_zero (C : ℕ) :
    ExpGrowth.expGrowthSup (fun n : ℕ ↦ ((n + C : ℕ) : ℝ≥0∞)) ≤ 0 := by
  rw [ExpGrowth.expGrowthSup_comp_add (fun n : ℕ ↦ (n : ℝ≥0∞)) C]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) ^ (1 / n : ℝ)) atTop (𝓝 1) := by
    have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
      tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / (n : ℝ)))) atTop (𝓝 1) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
    refine h1.congr fun n ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (one_div_nonneg.2 (Nat.cast_nonneg n)),
      ENNReal.ofReal_natCast]
  rw [ExpGrowth.expGrowthSup_eq_log_of_tendsto_rpow htend, ENNReal.log_one]

/-- At every scale `(1 / 2) ^ m`, the cover entropy entourage of the monotone shift is at most
`0`. -/
private theorem coverEntropyEntourage_monotoneShift_nonpos (m : ℕ) :
    coverEntropyEntourage monotoneShift univ {p | dist p.1 p.2 < (1 / 2) ^ m} ≤ 0 :=
  (ExpGrowth.expGrowthSup_monotone fun n ↦
    (ENat.toENNReal_mono (coverMincard_monotoneShift_le m n)).trans_eq (by norm_cast)).trans
    (expGrowthSup_add_le_zero (2 * m + 3))

/-- The monotone shift has topological entropy `0`. -/
theorem coverEntropy_monotoneShift_eq_zero : coverEntropy monotoneShift univ = 0 := by
  refine le_antisymm ?_ (coverEntropy_nonneg monotoneShift univ_nonempty)
  have hbasis : (𝓤 monotoneShiftSet).HasBasis (fun _ : ℕ ↦ True)
      (fun m : ℕ ↦ {p : monotoneShiftSet × monotoneShiftSet | dist p.1 p.2 < (1 / 2) ^ m}) := by
    have hu : (inferInstance : UniformSpace monotoneShiftSet) = PseudoMetricSpace.toUniformSpace :=
      unique_uniformity_of_compact rfl rfl
    have heq : (𝓤 monotoneShiftSet) =
        @uniformity monotoneShiftSet PseudoMetricSpace.toUniformSpace :=
      congrArg (fun u : UniformSpace monotoneShiftSet ↦ @uniformity monotoneShiftSet u) hu
    rw [heq]
    exact Metric.uniformity_basis_dist_pow (r := 1 / 2) (by norm_num) (by norm_num)
  rw [coverEntropy_eq_iSup_basis hbasis monotoneShift univ]
  exact iSup₂_le fun m _ ↦ coverEntropyEntourage_monotoneShift_nonpos m

/-! ### Invariant probabilities and measures of maximal entropy -/

/-- Every finite invariant measure of the monotone shift assigns mass `0` to every switch
sequence. -/
theorem measure_singleton_switch_eq_zero {μ : Measure monotoneShiftSet} [IsFiniteMeasure μ]
    (hμ : MeasurePreserving monotoneShift μ μ) (k : ℤ) : μ {switch k} = 0 := by
  by_contra hne
  obtain ⟨x, hx, m, hm, hmx⟩ := hμ.exists_mem_iterate_mem
    (measurableSet_singleton _).nullMeasurableSet hne
  rw [mem_singleton_iff] at hx hmx
  have hper : switch k ∈ periodicPts monotoneShift :=
    ⟨m, Nat.pos_of_ne_zero hm, by simpa only [IsPeriodicPt, IsFixedPt, hx] using hmx⟩
  rw [periodicPts_monotoneShift_eq] at hper
  simp at hper

/-- Every finite invariant measure of the monotone shift is supported on
`{constFalse, constTrue}`. -/
theorem measure_eq_add_dirac_of_measurePreserving {μ : Measure monotoneShiftSet}
    [IsFiniteMeasure μ] (hμ : MeasurePreserving monotoneShift μ μ) :
    μ = μ {constFalse} • Measure.dirac constFalse +
      μ {constTrue} • Measure.dirac constTrue := by
  refine (Measure.ae_eq_or_eq_iff_eq_dirac_add_dirac constFalse_ne_constTrue).mp ?_
  have hnull : μ (⋃ k : ℤ, {switch k}) = 0 :=
    measure_iUnion_null (measure_singleton_switch_eq_zero hμ)
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨k, rfl⟩
  · exact absurd (.inl rfl) hx
  · exact absurd (.inr rfl) hx
  · exact mem_iUnion.2 ⟨k, rfl⟩

/-- Every invariant probability of the monotone shift is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_iff_mem_invariantProbabilities
    {μ : ProbabilityMeasure monotoneShiftSet} :
    IsEquilibriumState monotoneShift 0 μ ↔ μ ∈ invariantProbabilities monotoneShift :=
  isEquilibriumState_zero_iff_mem_invariantProbabilities_of_coverEntropy_eq_zero
    monotoneShift.continuous coverEntropy_monotoneShift_eq_zero

/-- The point mass at `constFalse` is invariant under the monotone shift. -/
theorem diracProba_constFalse_mem_invariantProbabilities :
    diracProba constFalse ∈ invariantProbabilities monotoneShift :=
  mem_invariantProbabilities.2
    (ergodic_dirac_of_isFixedPt monotoneShift.continuous.measurable
      monotoneShift_constFalse).toMeasurePreserving

/-- The point mass at `constTrue` is invariant under the monotone shift. -/
theorem diracProba_constTrue_mem_invariantProbabilities :
    diracProba constTrue ∈ invariantProbabilities monotoneShift :=
  mem_invariantProbabilities.2
    (ergodic_dirac_of_isFixedPt monotoneShift.continuous.measurable
      monotoneShift_constTrue).toMeasurePreserving

/-- The point mass at `constFalse` is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_diracProba_constFalse :
    IsEquilibriumState monotoneShift 0 (diracProba constFalse) :=
  isEquilibriumState_zero_iff_mem_invariantProbabilities.2
    diracProba_constFalse_mem_invariantProbabilities

/-- The point mass at `constTrue` is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_diracProba_constTrue :
    IsEquilibriumState monotoneShift 0 (diracProba constTrue) :=
  isEquilibriumState_zero_iff_mem_invariantProbabilities.2
    diracProba_constTrue_mem_invariantProbabilities

/-- The zero potential of the monotone shift has infinitely many equilibrium states. -/
theorem infinite_setOf_isEquilibriumState_zero :
    {μ : ProbabilityMeasure monotoneShiftSet | IsEquilibriumState monotoneShift 0 μ}.Infinite := by
  let t (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have ht_le (n : ℕ) : (t n : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.2
    (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 n) (by positivity))
  let f (n : ℕ) : ProbabilityMeasure monotoneShiftSet :=
    ProbabilityMeasure.convexComb (add_tsub_cancel_of_le (ht_le n))
      (diracProba constFalse) (diracProba constTrue)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun m n h ↦ ?_) fun n ↦ ?_
  · have heval := congrArg (fun μ : ProbabilityMeasure monotoneShiftSet ↦
      (μ : Measure monotoneShiftSet) {constFalse}) h
    have hval (k : ℕ) : (f k : Measure monotoneShiftSet) {constFalse} = t k := by
      simp [f, ProbabilityMeasure.toMeasure_convexComb, constFalse_ne_constTrue.symm]
    rw [hval m, hval n] at heval
    have hinv : (m : ℝ≥0) + 1 = (n : ℝ≥0) + 1 := by
      simpa [t, one_div] using congrArg Inv.inv (ENNReal.coe_inj.1 heval)
    exact_mod_cast add_right_cancel hinv
  · refine isEquilibriumState_zero_iff_mem_invariantProbabilities.2 ?_
    have hf := mem_invariantProbabilities.1 diracProba_constFalse_mem_invariantProbabilities
    have ht := mem_invariantProbabilities.1 diracProba_constTrue_mem_invariantProbabilities
    refine (mem_invariantProbabilities (T := monotoneShift)).2 ?_
    rw [ProbabilityMeasure.toMeasure_convexComb]
    exact (hf.smul_measure _).add_measure (ht.smul_measure _)

end TauCeti.Examples.MonotoneShift
