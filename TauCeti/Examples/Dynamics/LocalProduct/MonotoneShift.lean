/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.LocalProduct.FullShift
import TauCeti.Dynamics.Transitive
import TauCeti.Topology.UniformSpace.DiscreteUniformity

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
* its topological entropy is `0` (`coverEntropy_monotoneShift_eq_zero`), every invariant
  probability is a convex combination of the point masses at `constFalse` and `constTrue`
  (`measure_eq_add_dirac_of_mem_invariantProbabilities`), and the equilibrium states of the zero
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
  have h : monotoneShiftSet = ⋂ (i : ℤ) (j : ℤ) (_ : i ≤ j), {x : ℤ → Bool | x i ≤ x j} := by
    ext x
    simp [monotoneShiftSet, Monotone]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun x : ℤ → Bool ↦ (x i, x j) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact isClosed_discrete {p : Bool × Bool | p.1 ≤ p.2} |>.preimage hcont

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

theorem constFalse_ne_constTrue : constFalse ≠ constTrue := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  simp at this

theorem switch_ne_constFalse (k : ℤ) : switch k ≠ constFalse := by
  intro h
  have := congrFun (congrArg Subtype.val h) k
  simp at this

theorem switch_ne_constTrue (k : ℤ) : switch k ≠ constTrue := by
  intro h
  have := congrFun (congrArg Subtype.val h) (k - 1)
  simp at this

theorem switch_injective : Injective switch := by
  intro k₁ k₂ h
  have heq (i : ℤ) : k₁ ≤ i ↔ k₂ ≤ i := by
    simpa [switch_apply] using congrFun (congrArg Subtype.val h) i
  exact le_antisymm ((heq k₂).2 le_rfl) ((heq k₁).1 le_rfl)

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

theorem monotoneShift_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, monotoneShift_apply]
    push_cast
    ring_nf

theorem monotoneShift_symm_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift.symm^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i - n) := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, monotoneShift_symm_apply]
    push_cast
    ring_nf

theorem monotoneShift_zpow_apply (n : ℤ) (x : monotoneShiftSet) (i : ℤ) :
    ((monotoneShift ^ n) x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  have hpow (m : ℕ) (g : monotoneShiftSet ≃ₜ monotoneShiftSet) (y : monotoneShiftSet) :
      (g ^ m) y = g^[m] y := by
    induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']
  cases n with
  | ofNat n =>
    simp [zpow_natCast, hpow, monotoneShift_iterate_apply]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Homeomorph.inv_def, hpow, monotoneShift_symm_iterate_apply]
    have : i - ((n + 1 : ℕ) : ℤ) = i + Int.negSucc n := by omega
    rw [this]

@[simp]
theorem monotoneShift_constFalse : monotoneShift constFalse = constFalse := by
  ext i; simp

@[simp]
theorem monotoneShift_constTrue : monotoneShift constTrue = constTrue := by
  ext i; simp

@[simp]
theorem monotoneShift_switch (k : ℤ) : monotoneShift (switch k) = switch (k - 1) := by
  ext i; simp only [monotoneShift_apply, switch_apply, decide_eq_decide]; omega

@[simp]
theorem monotoneShift_symm_switch (k : ℤ) : monotoneShift.symm (switch k) = switch (k + 1) := by
  ext i; simp only [monotoneShift_symm_apply, switch_apply, decide_eq_decide]; omega

theorem monotoneShift_iterate_switch (n : ℕ) (k : ℤ) :
    monotoneShift^[n] (switch k) = switch (k - n) := by
  ext i; simp only [monotoneShift_iterate_apply, switch_apply, decide_eq_decide]; omega

theorem monotoneShift_zpow_switch (n : ℤ) (k : ℤ) :
    (monotoneShift ^ n) (switch k) = switch (k - n) := by
  ext i; simp only [monotoneShift_zpow_apply, switch_apply, decide_eq_decide]; omega

/-! ### Classification of points -/

/-- Every nondecreasing two-sided binary sequence is `constFalse`, `constTrue`, or a single switch
sequence `switch k`. -/
theorem eq_constFalse_or_eq_constTrue_or_exists_switch (x : monotoneShiftSet) :
    x = constFalse ∨ x = constTrue ∨ ∃ k : ℤ, x = switch k := by
  classical
  by_cases ht : ∃ j : ℤ, (x : ℤ → Bool) j = true
  · by_cases hf : ∃ i : ℤ, (x : ℤ → Bool) i = false
    · obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := ht
      have hab : a ≤ b := by
        by_contra h
        have hba := x.property (le_of_not_ge h)
        rw [ha, hb] at hba
        exact absurd hba (by decide)
      have hex : ∃ m : ℕ, (x : ℤ → Bool) (a + m) = true :=
        ⟨(b - a).toNat, by
          have : a + ((b - a).toNat : ℤ) = b := by omega
          rwa [this]⟩
      let m := Nat.find hex
      refine .inr (.inr ⟨a + m, Subtype.ext (funext fun i ↦ ?_)⟩)
      by_cases hi : a + m ≤ i
      · have hle := x.property hi
        have hm : (x : ℤ → Bool) (a + m) = true := Nat.find_spec hex
        simp only [hm, Bool.le_iff_imp, true_implies] at hle
        simp [switch_apply, hi, hle]
      · simp only [switch_apply, hi, decide_false]
        by_cases hia : i ≤ a
        · have hle := x.property hia
          rw [ha] at hle
          exact eq_bot_iff.mpr hle
        · have hnat : (i - a).toNat < m := by omega
          have hfalse : (x : ℤ → Bool) (a + (i - a).toNat) ≠ true := Nat.find_min hex hnat
          have heq : a + (i - a).toNat = i := by omega
          rw [heq] at hfalse
          exact Bool.eq_false_of_not_eq_true hfalse
    · refine .inr (.inl (Subtype.ext (funext fun i ↦ ?_)))
      push Not at hf
      exact Bool.eq_true_of_not_eq_false (hf i)
  · refine .inl (Subtype.ext (funext fun i ↦ ?_))
    push Not at ht
    exact Bool.eq_false_of_not_eq_true (ht i)

/-! ### Hyperbolic local product structure -/

private theorem val_iterate_monotoneShift (n : ℕ) (x : monotoneShiftSet) :
    (monotoneShift^[n] x : ℤ → Bool) = (shiftHomeomorph (A := Bool) (1 : ℤ))^[n] x.val := by
  ext i
  rw [monotoneShift_iterate_apply, coe_shiftHomeomorph, shift_iterate, shift_apply,
    nsmul_eq_mul, mul_one, add_comm]

private theorem val_symm_iterate_monotoneShift (n : ℕ) (x : monotoneShiftSet) :
    (monotoneShift.symm^[n] x : ℤ → Bool) =
      (shiftHomeomorph (A := Bool) (1 : ℤ)).symm^[n] x.val := by
  ext i
  rw [monotoneShift_symm_iterate_apply, shiftHomeomorph_symm, coe_shiftHomeomorph,
    shift_iterate, shift_apply, nsmul_eq_mul, mul_neg, mul_one, sub_eq_neg_add]

/-- The monotone shift has hyperbolic local product structure, inheriting the metric and
contraction constants from the full two-sided shift. -/
theorem hasHyperbolicLocalProductStructure_monotoneShift :
    monotoneShift.HasHyperbolicLocalProductStructure where
  inter_nonempty δ hδ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(1 / 2) ^ n, by positivity, fun x z hxz ↦ ?_⟩
    have hag : ∀ i : ℤ, i.natAbs ≤ n → (x : ℤ → Bool) i = (z : ℤ → Bool) i :=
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
    refine ⟨⟨y, hymono⟩, localStableSet_mono hn.le ?_, Homeomorph.localUnstableSet_mono hn.le ?_⟩
    · refine mem_localStableSet_iff.2 fun k ↦ dist_twoSided_le_iff.2 fun i hi ↦ ?_
      rw [monotoneShift_iterate_apply, monotoneShift_iterate_apply]
      dsimp only
      by_cases hi0 : 0 ≤ i + k
      · simp [y, hi0]
      · simpa [y, hi0] using hag (i + k) (by omega)
    · refine Homeomorph.mem_localUnstableSet_iff.2 fun k ↦ dist_twoSided_le_iff.2 fun i hi ↦ ?_
      rw [monotoneShift_symm_iterate_apply, monotoneShift_symm_iterate_apply]
      by_cases hi0 : 0 ≤ i - k
      · simp only [y, hi0, ↓reduceIte]
        exact (hag (i - k) (by omega)).symm
      · simp only [y, hi0, ↓reduceIte]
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
    ⟨⟨monotoneShift ^ (-k), Subgroup.zpow_mem_zpowers _ _⟩, by
      dsimp only
      rw [Subgroup.mk_smul, Homeomorph.smul_def, monotoneShift_zpow_switch]
      simp⟩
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
  rw [periodicPts_monotoneShift_eq] at hd
  obtain ⟨x, hx, hmem⟩ := hd.inter_open_nonempty {switch 0} (isOpen_singleton_switch 0)
    (singleton_nonempty _)
  rw [mem_singleton_iff.1 hx] at hmem
  rcases hmem with h | h
  · exact switch_ne_constFalse 0 h
  · exact switch_ne_constTrue 0 h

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

/-- At every scale `(1 / 2) ^ m`, the cover entropy entourage of the monotone shift is at most
`0`. -/
private theorem coverEntropyEntourage_monotoneShift_nonpos (m : ℕ) :
    coverEntropyEntourage monotoneShift univ {p | dist p.1 p.2 < (1 / 2) ^ m} ≤ 0 := by
  dsimp only [coverEntropyEntourage]
  rw [ExpGrowth.expGrowthSup_le_iff]
  intro b hb
  rcases eq_or_ne b ⊤ with rfl | hbtop
  · refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    rw [← EReal.coe_natCast, EReal.top_mul_coe_of_pos (by exact_mod_cast (show 0 < n by omega)),
      EReal.exp_top]
    exact le_top
  have hb0 : 0 < b.toReal := EReal.toReal_pos hb hbtop
  have hbcoe : (b.toReal : EReal) = b := EReal.coe_toReal hbtop (EReal.bot_lt_zero.trans hb).ne'
  rw [← hbcoe]
  set c : ℝ := 2 * (1 + (2 * m + 3 : ℝ)) / b.toReal ^ 2
  refine eventually_atTop.2 ⟨Nat.ceil c + 1, fun n hn ↦ ?_⟩
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcn : c ≤ n := (Nat.le_ceil c).trans (by exact_mod_cast (show Nat.ceil c ≤ n by omega))
  have hquad : (n : ℝ) + (2 * m + 3) ≤ (b.toReal * n) ^ 2 / 2 := by
    have hmul : 2 * (1 + (2 * m + 3 : ℝ)) ≤ b.toReal ^ 2 * n :=
      (div_le_iff₀ (sq_pos_of_pos hb0)).1 hcn |>.trans_eq (mul_comm _ _)
    nlinarith [sq_nonneg b.toReal]
  have hsum : (b.toReal * n) ^ 2 / 2 ≤ Real.exp (b.toReal * n) := by
    have h3 := Real.sum_le_exp_of_nonneg (x := b.toReal * n) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      zero_add, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_mul] at h3
    nlinarith [mul_nonneg hb0.le (show (0 : ℝ) ≤ n by positivity)]
  calc ((coverMincard monotoneShift univ {p | dist p.1 p.2 < (1 / 2) ^ m} n : ℕ∞) : ℝ≥0∞)
      ≤ ((n + (2 * m + 3) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast coverMincard_monotoneShift_le m n
    _ = ENNReal.ofReal ((n : ℝ) + (2 * m + 3)) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    _ ≤ ENNReal.ofReal (Real.exp (b.toReal * n)) :=
        ENNReal.ofReal_le_ofReal (hquad.trans hsum)
    _ = EReal.exp ((b.toReal : EReal) * (n : EReal)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]

/-- The monotone shift has topological entropy `0`. -/
theorem coverEntropy_monotoneShift_eq_zero : coverEntropy monotoneShift univ = 0 := by
  have hbasis : (𝓤 monotoneShiftSet).HasBasis (fun S : Set ℤ ↦ S.Finite)
      (fun S ↦ {p : monotoneShiftSet × monotoneShiftSet |
        ∀ i ∈ S, (p.1 : ℤ → Bool) i = (p.2 : ℤ → Bool) i}) := by
    rw [uniformity_subtype]
    exact (Pi.hasBasis_uniformity_of_discreteUniformity (α := fun _ : ℤ ↦ Bool)).comap
      (fun q : monotoneShiftSet × monotoneShiftSet ↦ (q.1.val, q.2.val))
  refine le_antisymm ?_ (coverEntropy_nonneg monotoneShift univ_nonempty)
  refine (coverEntropy_eq_iSup_basis hbasis monotoneShift univ).le.trans ?_
  refine iSup₂_le fun S hS ↦ ?_
  let m : ℕ := hS.toFinset.sup Int.natAbs
  have hsub : {p : monotoneShiftSet × monotoneShiftSet | dist p.1 p.2 < (1 / 2) ^ m} ⊆
      {p | ∀ i ∈ S, (p.1 : ℤ → Bool) i = (p.2 : ℤ → Bool) i} := fun p hp i hi ↦
    dist_twoSided_lt_iff.1 hp i (Finset.le_sup (f := Int.natAbs) (hS.mem_toFinset.2 hi))
  exact (coverEntropyEntourage_antitone monotoneShift univ hsub).trans
    (coverEntropyEntourage_monotoneShift_nonpos m)

/-! ### Invariant probabilities and measures of maximal entropy -/

/-- Every invariant probability of the monotone shift assigns mass `0` to every switch sequence. -/
theorem measure_singleton_switch_eq_zero {μ : ProbabilityMeasure monotoneShiftSet}
    (hμ : μ ∈ invariantProbabilities monotoneShift) (k : ℤ) :
    (μ : Measure monotoneShiftSet) {switch k} = 0 := by
  have hpres := mem_invariantProbabilities.1 hμ
  have hpre (n : ℕ) : monotoneShift^[n] ⁻¹' {switch (k - n)} = {switch k} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      have hinj := (monotoneShift.injective.iterate n)
      exact hinj (by rw [hx, monotoneShift_iterate_switch])
    · rintro rfl
      exact monotoneShift_iterate_switch n k
  have hmeas (n : ℕ) : (μ : Measure monotoneShiftSet) {switch (k - n)} =
      (μ : Measure monotoneShiftSet) {switch k} := by
    rw [← (hpres.iterate n).measure_preimage (measurableSet_singleton _).nullMeasurableSet, hpre n]
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({switch (k - n)} : Set monotoneShiftSet)) := by
    intro m n hmn
    refine Set.disjoint_singleton.2 fun h ↦ hmn ?_
    have := switch_injective h
    omega
  have hsum : ∑' _ : ℕ, (μ : Measure monotoneShiftSet) {switch k} ≤ 1 := by
    calc ∑' _ : ℕ, (μ : Measure monotoneShiftSet) {switch k}
        = ∑' n : ℕ, (μ : Measure monotoneShiftSet) {switch (k - n)} := by simp_rw [hmeas]
      _ = (μ : Measure monotoneShiftSet) (⋃ n : ℕ, {switch (k - n)}) :=
          (measure_iUnion hdisj fun _ ↦ measurableSet_singleton _).symm
      _ ≤ (μ : Measure monotoneShiftSet) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  by_contra hne
  have htop := ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne
  rw [htop] at hsum
  simp at hsum

/-- Every invariant probability of the monotone shift is supported on `{constFalse, constTrue}`. -/
theorem measure_eq_add_dirac_of_mem_invariantProbabilities {μ : ProbabilityMeasure monotoneShiftSet}
    (hμ : μ ∈ invariantProbabilities monotoneShift) :
    (μ : Measure monotoneShiftSet) =
      (μ : Measure monotoneShiftSet) {constFalse} • Measure.dirac constFalse +
      (μ : Measure monotoneShiftSet) {constTrue} • Measure.dirac constTrue := by
  ext s hs
  have hnull : (μ : Measure monotoneShiftSet) (⋃ k : ℤ, {switch k}) = 0 :=
    measure_iUnion_null (measure_singleton_switch_eq_zero hμ)
  have hsplit : s = (s ∩ {constFalse}) ∪ (s ∩ {constTrue}) ∪ (s ∩ ⋃ k : ℤ, {switch k}) := by
    ext x
    constructor
    · intro hx
      rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨k, rfl⟩
      · exact .inl (.inl ⟨hx, rfl⟩)
      · exact .inl (.inr ⟨hx, rfl⟩)
      · exact .inr ⟨hx, mem_iUnion.2 ⟨k, rfl⟩⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd12 : Disjoint (s ∩ {constFalse}) (s ∩ {constTrue}) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_singleton.2 constFalse_ne_constTrue)
  have hd123 : Disjoint ((s ∩ {constFalse}) ∪ (s ∩ {constTrue})) (s ∩ ⋃ k : ℤ, {switch k}) := by
    refine Disjoint.mono (union_subset (inter_subset_right.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)) inter_subset_right ?_
    simp only [Set.disjoint_left, mem_union, mem_singleton_iff, mem_iUnion]
    rintro x (rfl | rfl) ⟨k, hk⟩
    · exact switch_ne_constFalse k hk.symm
    · exact switch_ne_constTrue k hk.symm
  conv_lhs => rw [hsplit]
  rw [measure_union hd123 (hs.inter (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _)),
    measure_union hd12 (hs.inter (measurableSet_singleton _)),
    measure_mono_null inter_subset_right hnull, add_zero]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  congr 1
  · by_cases h : constFalse ∈ s <;> simp [h, inter_singleton_eq_empty.2]
  · by_cases h : constTrue ∈ s <;> simp [h, inter_singleton_eq_empty.2]

/-- Every invariant probability of the monotone shift is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_iff_mem_invariantProbabilities
    {μ : ProbabilityMeasure monotoneShiftSet} :
    IsEquilibriumState monotoneShift 0 μ ↔ μ ∈ invariantProbabilities monotoneShift := by
  refine ⟨IsEquilibriumState.mem_invariantProbabilities, fun hμ ↦ ?_⟩
  rw [← isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero]
  refine IsMeasureOfMaximalEntropy.of_mem_invariantProbabilities hμ ?_
  have hle := measureEntropy_le_coverEntropy (mem_invariantProbabilities.1 hμ)
    monotoneShift.continuous
  rw [coverEntropy_monotoneShift_eq_zero] at hle ⊢
  exact le_antisymm hle (EReal.coe_ennreal_nonneg _)

/-- The point mass at `constFalse` is invariant under the monotone shift. -/
theorem dirac_constFalse_mem_invariantProbabilities :
    (⟨Measure.dirac constFalse, inferInstance⟩ : ProbabilityMeasure monotoneShiftSet) ∈
      invariantProbabilities monotoneShift :=
  (mem_invariantProbabilities (T := monotoneShift)).2
    ⟨monotoneShift.continuous.measurable,
      by simp [Measure.map_dirac' monotoneShift.continuous.measurable]⟩

/-- The point mass at `constTrue` is invariant under the monotone shift. -/
theorem dirac_constTrue_mem_invariantProbabilities :
    (⟨Measure.dirac constTrue, inferInstance⟩ : ProbabilityMeasure monotoneShiftSet) ∈
      invariantProbabilities monotoneShift :=
  (mem_invariantProbabilities (T := monotoneShift)).2
    ⟨monotoneShift.continuous.measurable,
      by simp [Measure.map_dirac' monotoneShift.continuous.measurable]⟩

/-- The point mass at `constFalse` is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_dirac_constFalse :
    IsEquilibriumState monotoneShift 0 ⟨Measure.dirac constFalse, inferInstance⟩ :=
  isEquilibriumState_zero_iff_mem_invariantProbabilities.2
    dirac_constFalse_mem_invariantProbabilities

/-- The point mass at `constTrue` is an equilibrium state of `0`. -/
theorem isEquilibriumState_zero_dirac_constTrue :
    IsEquilibriumState monotoneShift 0 ⟨Measure.dirac constTrue, inferInstance⟩ :=
  isEquilibriumState_zero_iff_mem_invariantProbabilities.2
    dirac_constTrue_mem_invariantProbabilities

/-- The zero potential of the monotone shift has infinitely many equilibrium states: every convex
combination of the point masses at `constFalse` and `constTrue`. -/
theorem infinite_setOf_isEquilibriumState_zero :
    {μ : ProbabilityMeasure monotoneShiftSet | IsEquilibriumState monotoneShift 0 μ}.Infinite := by
  let t (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have ht_le (n : ℕ) : (t n : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.2
    (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 n) (by positivity))
  let mix (n : ℕ) : Measure monotoneShiftSet :=
    (t n : ℝ≥0∞) • Measure.dirac constFalse + (1 - (t n : ℝ≥0∞)) • Measure.dirac constTrue
  have hprob (n : ℕ) : IsProbabilityMeasure (mix n) := by
    refine ⟨?_⟩
    simp only [mix, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact add_tsub_cancel_of_le (ht_le n)
  let f (n : ℕ) : ProbabilityMeasure monotoneShiftSet := ⟨mix n, hprob n⟩
  refine Set.infinite_of_injective_forall_mem (f := f) (fun m n h ↦ ?_) fun n ↦ ?_
  · have heval := congrArg (fun μ : ProbabilityMeasure monotoneShiftSet ↦
      (μ : Measure monotoneShiftSet) {constFalse}) h
    have hval (k : ℕ) : (f k : Measure monotoneShiftSet) {constFalse} = t k := by
      simp [f, mix, Measure.dirac_apply' _ (measurableSet_singleton _),
        constFalse_ne_constTrue.symm]
    rw [hval m, hval n] at heval
    have hinv : (m : ℝ≥0) + 1 = (n : ℝ≥0) + 1 := by
      simpa [t, one_div] using congrArg Inv.inv (ENNReal.coe_inj.1 heval)
    exact_mod_cast add_right_cancel hinv
  · refine isEquilibriumState_zero_iff_mem_invariantProbabilities.2 ?_
    have hf := mem_invariantProbabilities.1 dirac_constFalse_mem_invariantProbabilities
    have ht := mem_invariantProbabilities.1 dirac_constTrue_mem_invariantProbabilities
    exact (mem_invariantProbabilities (T := monotoneShift)).2
      ((hf.smul_measure _).add_measure (ht.smul_measure _))

end TauCeti.Examples.MonotoneShift
