/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Int.ConditionallyCompleteOrder
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import TauCeti.Dynamics.Entropy.FiniteType.TwoSided
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.LocalProduct.FiniteType
import TauCeti.Dynamics.LocalProduct.PeriodicPts
import TauCeti.Dynamics.Transitive
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Order.UpperLower
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# The monotone shift: signed transitivity without unique equilibrium states

The *monotone shift* is the left shift on the closed, shift-invariant subspace of nondecreasing
two-sided binary sequences `monotoneShiftSet = sftTwoSided (fun i j : Bool ↦ decide (i ≤ j))`,
endowed with the two-sided sequence metric `SymbolicDynamics.FullShift.twoSidedMetricSpace`.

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
* its topological entropy is `0` (`coverEntropy_monotoneShift_eq_zero`), every conservative
  measure (in particular every finite invariant measure) is supported on `{constFalse, constTrue}`
  (`measure_eq_add_dirac_of_conservative`), and the equilibrium states of the zero
  potential are precisely the invariant probabilities
  (`isEquilibriumState_zero_iff_mem_invariantProbabilities`), of which there are infinitely many
  (`infinite_setOf_isEquilibriumState_zero`).

This shows that forward transitivity cannot be weakened to signed-time transitivity in the
characterization of unique equilibrium states and density of periodic points for homeomorphisms
with hyperbolic local product structure.
-/

public section

open Dynamics Filter Function MeasureTheory Set SymbolicDynamics.FullShift TauCeti
open scoped Topology

namespace TauCeti.Examples.MonotoneShift

attribute [local instance] twoSidedMetricSpace

/-! ### The space and the shift homeomorphism -/

/-- The set of nondecreasing two-sided binary sequences, realized as the two-sided subshift of
finite type with transition relation `i ≤ j`. -/
abbrev monotoneShiftSet : Set (ℤ → Bool) :=
  sftTwoSided fun i j : Bool ↦ decide (i ≤ j)

/-- A two-sided binary sequence lies in `monotoneShiftSet` if and only if it is monotone. -/
theorem mem_monotoneShiftSet {x : ℤ → Bool} : x ∈ monotoneShiftSet ↔ Monotone x :=
  ⟨fun hx ↦ monotone_int_of_le_succ fun k ↦ of_decide_eq_true (mem_sftTwoSided.1 hx k),
    fun hx ↦ mem_sftTwoSided.2 fun _ ↦ decide_eq_true (hx (Int.le_add_one le_rfl))⟩

/-- The constant-`false` sequence in `monotoneShiftSet`. -/
def constFalse : monotoneShiftSet :=
  ⟨fun _ ↦ false, mem_monotoneShiftSet.2 monotone_const⟩

/-- The constant-`true` sequence in `monotoneShiftSet`. -/
def constTrue : monotoneShiftSet :=
  ⟨fun _ ↦ true, mem_monotoneShiftSet.2 monotone_const⟩

/-- The switch sequence that is `false` on `i < k` and `true` on `k ≤ i`. -/
def switch (k : ℤ) : monotoneShiftSet :=
  ⟨fun i ↦ decide (k ≤ i), mem_sftTwoSided.2 fun i ↦ by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    omega⟩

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

/-- The monotone shift: the left shift restricted to `monotoneShiftSet`. -/
def monotoneShift : monotoneShiftSet ≃ₜ monotoneShiftSet :=
  sftTwoSidedShiftHomeomorph fun i j : Bool ↦ decide (i ≤ j)

/-- `monotoneShift` is the two-sided subshift of finite type homeomorphism for the transition
relation `i ≤ j`. -/
theorem monotoneShift_def :
    monotoneShift = sftTwoSidedShiftHomeomorph (fun i j : Bool ↦ decide (i ≤ j)) :=
  (rfl)

@[simp]
theorem monotoneShift_apply (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift x : ℤ → Bool) i = (x : ℤ → Bool) (i + 1) := by
  rw [monotoneShift, coe_sftTwoSidedShiftHomeomorph, sftTwoSidedShift_apply]

@[simp]
theorem monotoneShift_symm_apply (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift.symm x : ℤ → Bool) i = (x : ℤ → Bool) (i - 1) := by
  rw [monotoneShift, coe_sftTwoSidedShiftHomeomorph_symm, sftTwoSidedShift_symm_apply]

@[simp]
theorem monotoneShift_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  rw [monotoneShift, coe_sftTwoSidedShiftHomeomorph, sftTwoSidedShift_iterate_apply]

@[simp]
theorem monotoneShift_symm_iterate_apply (n : ℕ) (x : monotoneShiftSet) (i : ℤ) :
    (monotoneShift.symm^[n] x : ℤ → Bool) i = (x : ℤ → Bool) (i - n) := by
  rw [monotoneShift, coe_sftTwoSidedShiftHomeomorph_symm, sftTwoSidedShift_symm_iterate_apply]

@[simp]
theorem monotoneShift_zpow_apply (n : ℤ) (x : monotoneShiftSet) (i : ℤ) :
    ((monotoneShift ^ n) x : ℤ → Bool) i = (x : ℤ → Bool) (i + n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp [zpow_natCast]
  · rw [Homeomorph.coe_zpow_neg_natCast, monotoneShift_symm_iterate_apply, sub_eq_add_neg]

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
theorem monotoneShift_zpow_switch (n : ℤ) (k : ℤ) :
    (monotoneShift ^ n) (switch k) = switch (k - n) := by
  ext i; simp only [monotoneShift_zpow_apply, switch_apply, decide_eq_decide]; omega

@[simp]
theorem monotoneShift_switch (k : ℤ) : monotoneShift (switch k) = switch (k - 1) := by
  simpa using monotoneShift_zpow_switch 1 k

@[simp]
theorem monotoneShift_symm_switch (k : ℤ) : monotoneShift.symm (switch k) = switch (k + 1) := by
  simpa [sub_neg_eq_add] using monotoneShift_zpow_switch (-1) k

@[simp]
theorem monotoneShift_iterate_switch (n : ℕ) (k : ℤ) :
    monotoneShift^[n] (switch k) = switch (k - n) := by
  simpa [zpow_natCast] using monotoneShift_zpow_switch (n : ℤ) k

@[simp]
theorem monotoneShift_symm_iterate_switch (n : ℕ) (k : ℤ) :
    monotoneShift.symm^[n] (switch k) = switch (k + n) := by
  simpa [Homeomorph.coe_zpow_neg_natCast, sub_neg_eq_add] using
    monotoneShift_zpow_switch (-(n : ℤ)) k

/-! ### Classification of points -/

/-- Every nondecreasing two-sided binary sequence is `constFalse`, `constTrue`, or a single switch
sequence `switch k`. -/
theorem eq_constFalse_or_eq_constTrue_or_exists_switch (x : monotoneShiftSet) :
    x = constFalse ∨ x = constTrue ∨ ∃ k : ℤ, x = switch k := by
  let mx : {f : ℤ → Bool // Monotone f} := ⟨x.val, mem_monotoneShiftSet.1 x.property⟩
  have hmem (i : ℤ) :
      (x : ℤ → Bool) i = true ↔ i ∈ (monotoneBoolEquivUpperSet ℤ mx : Set ℤ) :=
    (SetLike.mem_coe.trans (mem_monotoneBoolEquivUpperSet mx i)).symm
  rcases (monotoneBoolEquivUpperSet ℤ mx).upper.eq_empty_or_univ_or_Ioi_or_Ici with
    h | h | ⟨k, h | h⟩
  · left; ext i; simp [Bool.eq_false_iff, hmem, h]
  · right; left; ext i; simp [hmem, h]
  · right; right; refine ⟨k + 1, ?_⟩
    rw [← Set.Ici_add_one_eq_Ioi] at h
    ext i; rw [Bool.eq_iff_iff]; simp [hmem, h]
  · right; right; refine ⟨k, ?_⟩
    ext i; rw [Bool.eq_iff_iff]; simp [hmem, h]

/-! ### Hyperbolic local product structure -/

/-- The monotone shift has hyperbolic local product structure as a two-sided one-step subshift of
finite type. -/
theorem hasHyperbolicLocalProductStructure_monotoneShift :
    monotoneShift.HasHyperbolicLocalProductStructure :=
  hasHyperbolicLocalProductStructure_sftTwoSidedShiftHomeomorph _

/-! ### Signed transitivity, forward non-transitivity, and periodic points -/

/-- As `k → +∞`, the switch sequence `switch k` converges to `constFalse`. -/
theorem tendsto_switch_atTop : Tendsto switch atTop (𝓝 constFalse) :=
  tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun i ↦
    tendsto_nhds_of_eventually_eq <| (eventually_gt_atTop i).mono fun k hk ↦ by
      simp [switch_apply, hk.not_ge]

/-- As `k → -∞`, the switch sequence `switch k` converges to `constTrue`. -/
theorem tendsto_switch_atBot : Tendsto switch atBot (𝓝 constTrue) :=
  tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun i ↦
    tendsto_nhds_of_eventually_eq <| (eventually_le_atBot i).mono fun k hk ↦ by
      simp [switch_apply, hk]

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
      Subtype.val ⁻¹' cylinder {k - 1, k} (switch k).val := by
    ext x
    simp only [mem_singleton_iff, mem_preimage, mem_cylinder, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      rcases eq_constFalse_or_eq_constTrue_or_exists_switch x with rfl | rfl | ⟨j, rfl⟩
      · simp at h2
      · simp at h1
      · simp only [switch_apply, decide_eq_decide] at h1 h2
        congr 1
        omega
  rw [h]
  exact (isOpen_cylinder {k - 1, k} (switch k).val).preimage continuous_subtypeVal

/-- The periodic points of the monotone shift are not dense. -/
theorem not_dense_periodicPts_monotoneShift : ¬ Dense (periodicPts monotoneShift) := by
  intro hd
  have hmem := hd.mem_of_isOpen_singleton (isOpen_singleton_switch 0)
  rw [periodicPts_monotoneShift_eq] at hmem
  simp at hmem

/-- The monotone shift is not topologically transitive in forward time, since forward transitivity
with hyperbolic local product structure forces dense periodic points. -/
theorem not_isTopologicallyTransitive_monotoneShift :
    ¬ MulAction.IsTopologicallyTransitive (IterateMulAct ⇑monotoneShift) monotoneShiftSet :=
  fun _ ↦ not_dense_periodicPts_monotoneShift
    hasHyperbolicLocalProductStructure_monotoneShift.dense_periodicPts

/-! ### Zero topological entropy -/

/-- The monotone shift has topological entropy `0`. -/
theorem coverEntropy_monotoneShift_eq_zero : coverEntropy monotoneShift univ = 0 := by
  have htri : (sftTransitionMatrix ℝ fun i j : Bool ↦ decide (i ≤ j)).IsUpperTriangular :=
    fun _ _ hij ↦ by simpa [sftTransitionMatrix_apply] using hij
  rw [monotoneShift, coe_sftTwoSidedShiftHomeomorph, coe_sftTwoSidedShift,
    Dynamics.coverEntropy_restrict, coverEntropy_shift_sftTwoSided,
    htri.isEigenvalueEnumeration_diag.spectralRadius_eq_iSup]
  simp [Matrix.diag, sftTransitionMatrix_apply]

/-! ### Invariant probabilities and measures of maximal entropy -/

/-- Every conservative measure of the monotone shift assigns mass `0` to every switch
sequence. -/
theorem measure_singleton_switch_eq_zero {μ : Measure monotoneShiftSet}
    (hμ : Conservative monotoneShift μ) (k : ℤ) : μ {switch k} = 0 := by
  by_contra hne
  obtain ⟨x, hx, m, hm, hmx⟩ := hμ.exists_mem_iterate_mem' (measurableSet_singleton _) hne
  rw [mem_singleton_iff] at hx hmx
  have hper : switch k ∈ periodicPts monotoneShift :=
    ⟨m, Nat.pos_of_ne_zero hm, by simpa only [IsPeriodicPt, IsFixedPt, hx] using hmx⟩
  rw [periodicPts_monotoneShift_eq] at hper
  simp at hper

/-- Every conservative measure of the monotone shift (in particular every finite invariant measure,
via `MeasurePreserving.conservative`) is supported on `{constFalse, constTrue}`. -/
theorem measure_eq_add_dirac_of_conservative {μ : Measure monotoneShiftSet}
    (hμ : Conservative monotoneShift μ) :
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
    coverEntropy_monotoneShift_eq_zero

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
  simp_rw [isEquilibriumState_zero_iff_mem_invariantProbabilities]
  exact infinite_invariantProbabilities_of_isFixedPt monotoneShift.continuous.measurable
    constFalse_ne_constTrue monotoneShift_constFalse monotoneShift_constTrue

end TauCeti.Examples.MonotoneShift
