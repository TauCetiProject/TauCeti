/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Analysis.Normed.Group.AddCircle
public import TauCeti.Dynamics.BowenBall.Basic
public import TauCeti.Dynamics.BowenBall.Flow
public import TauCeti.Topology.Instances.AddCircle.Flow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Checks: dynamical distances, Bowen balls, and two-sided sets

Concrete sanity checks and boundary examples for `TauCeti.Dynamics.BowenBall.Basic` and
`TauCeti.Dynamics.BowenBall.Flow`:

1. Circle translation `x ↦ x + α` on `UnitAddCircle`: an isometry, so for `n ≥ 1` every Bowen
   ball equals the metric ball `Metric.ball x ε`.
2. Doubling map `z ↦ 2 • z` on `UnitAddCircle`: for `ε = 1 / 8` and `n ≥ 1`, the `(n, ε)`-Bowen
   ball around `0` is `{z | ‖z‖ < 1 / 2 ^ (n + 2)}`, shrinking exponentially with `n`.
3. Horizon `n = 0`: `bowenBall T 0 x ε = univ` and
   `coverMincard T univ {p | dist p.1 p.2 < ε} 0 = 1`.
4. Full two-sided shift on `ℤ → Bool` with `d(x, y) = 2 ^ (-N(x, y))`: a point `y` equal to `true`
   only at `-1` stays in `closedBowenBall σ n 0 (1 / 2)` for every `n`, yet lies outside
   `twoSidedBowenSet σEquiv 0 (1 / 2)` (already excluded at `n = 1`), whereas the wrong-sign
   intersection contains `y` for all `n`.
5. Non-compact `twoSidedBowenSet`: for `id` on `ℚ`, `twoSidedBowenSet 1 0 1` is closed but not
   compact (unlike on `ℝ`).
6. Constant semiconjugacy `ℝ → Unit` with `LipschitzWith 0`: open Bowen balls require `0 < L`.
7. Continuous flow vs time-`1` map on `UnitAddCircle`: `bowenBall (ϕ 1) 0 0 (1 / 4) = univ`
   differs from `ϕ.bowenBall 0 0 (1 / 4) = Metric.ball 0 (1 / 4)`, whereas for `n ≥ 1` and
   `δ ≤ 1 / 4`, `bowenBall (ϕ 1) n x δ ⊆ ϕ.bowenBall n x (1 / 4)`.
-/

public section

open Dynamics Set Filter Metric
open scoped NNReal

namespace TauCeti.Examples.BowenBall

/-! ### 1. Circle translation is an isometry -/

/-- **Check 1.** Translation by `α` on `UnitAddCircle` is an isometry, so for `n ≥ 1` its
`(n, ε)`-Bowen balls coincide with metric balls. -/
theorem rotation_bowenBall (α x : UnitAddCircle) {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    TauCeti.bowenBall (· + α) n x ε = Metric.ball x ε :=
  (isometry_add_right α).bowenBall_eq hn x ε

/-! ### 2. Doubling map on the unit circle -/

private theorem doubling_iterate (k : ℕ) (z : UnitAddCircle) :
    (fun w : UnitAddCircle ↦ (2 : ℕ) • w)^[k] z = 2 ^ k • z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ← mul_nsmul', pow_succ]

/-- **Check 2.** For the doubling map `z ↦ 2 • z` on `UnitAddCircle`, `ε = 1 / 8`, and `n ≥ 1`,
the `(n, 1 / 8)`-Bowen ball around `0` is `{z | ‖z‖ < 1 / 2 ^ (n + 2)}`. -/
theorem doubling_bowenBall {n : ℕ} (hn : 0 < n) :
    TauCeti.bowenBall (fun z : UnitAddCircle ↦ (2 : ℕ) • z) n 0 (1 / 8) =
      {z : UnitAddCircle | ‖z‖ < 1 / 2 ^ (n + 2)} := by
  ext z
  simp only [TauCeti.mem_bowenBall_iff, doubling_iterate, nsmul_zero, dist_zero_left,
    mem_ofPred_eq]
  constructor
  · intro hz
    have hnorm : ∀ k < n, ‖(2 ^ k : ℕ) • z‖ = (2 ^ k : ℝ) * ‖z‖ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < n := Nat.lt_of_succ_lt hk
        have hlt : ‖(2 ^ k : ℕ) • z‖ < 1 / 8 := hz k hk'
        rw [ih hk'] at hlt
        have hmul : (((2 ^ (k + 1) : ℕ) : ℝ) * ‖z‖) ≤ |(1 : ℝ)| / 2 := by
          push_cast
          rw [abs_one, pow_succ]
          linarith
        simpa using AddCircle.norm_nsmul_of_mul_norm_le hmul
    have hlast : (2 : ℝ) ^ (n - 1) * ‖z‖ < 1 / 8 := by
      have h := hz (n - 1) (Nat.sub_lt hn zero_lt_one)
      rwa [hnorm (n - 1) (Nat.sub_lt hn zero_lt_one)] at h
    have hpow : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n - 1) * 8 := by
      have hidx : n + 2 = (n - 1) + 3 := by omega
      rw [hidx, pow_add]
      norm_num
    rw [hpow, lt_div_iff₀ (by positivity)]
    linarith
  · intro hz k hk
    have hpow : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n - 1) * 8 := by
      have hidx : n + 2 = (n - 1) + 3 := by omega
      rw [hidx, pow_add]
      norm_num
    have hlt : (2 : ℝ) ^ k * ‖z‖ < 1 / 8 := by
      have hle : (2 : ℝ) ^ k ≤ 2 ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt hk)
      calc (2 : ℝ) ^ k * ‖z‖
          ≤ 2 ^ (n - 1) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < 2 ^ (n - 1) * (1 / 2 ^ (n + 2)) := mul_lt_mul_of_pos_left hz (by positivity)
        _ = 1 / 8 := by rw [hpow]; field_simp
    have hmul : (((2 ^ k : ℕ) : ℝ) * ‖z‖) ≤ |(1 : ℝ)| / 2 := by
      push_cast
      rw [abs_one]
      linarith
    have hnorm_eq : ‖(2 ^ k : ℕ) • z‖ = ((2 ^ k : ℕ) : ℝ) * ‖z‖ :=
      AddCircle.norm_nsmul_of_mul_norm_le hmul
    rw [hnorm_eq]
    push_cast
    exact hlt

/-! ### 3. Zero-step horizon -/

/-- **Check 3.** At horizon `n = 0`, the Bowen ball is `univ` and on any nonempty space the minimal
cover cardinality of `univ` is `1`. -/
theorem bowenBall_zero_and_coverMincard {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (T : X → X) (x : X) (ε : ℝ) :
    TauCeti.bowenBall T 0 x ε = univ ∧
      Dynamics.coverMincard T univ {p | dist p.1 p.2 < ε} 0 = 1 :=
  ⟨TauCeti.bowenBall_zero T x ε,
    Dynamics.coverMincard_zero T Set.univ_nonempty {p | dist p.1 p.2 < ε}⟩

/-! ### 4. Full two-sided shift on `ℤ → Bool` -/

section FullShift

/-- Embed `ℤ → Bool` into `ℕ → Bool × Bool` by pairing coordinates `n` and `-n`, so `PiNat.dist`
equals `2 ^ (-min {|i| : x i ≠ y i})`. -/
def toTwoSidedPair (x : ℤ → Bool) (n : ℕ) : Bool × Bool :=
  (x n, x (-n))

theorem toTwoSidedPair_injective : Function.Injective toTwoSidedPair := by
  intro x y h
  ext k
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact congrArg Prod.fst (congrFun h n)
  · exact congrArg Prod.snd (congrFun h n)

/-- The combinatorial metric `d(x, y) = 2 ^ (-min {|i| : x i ≠ y i})` on `ℤ → Bool`. -/
@[instance_reducible]
noncomputable def twoSidedShiftMetric : MetricSpace (ℤ → Bool) :=
  MetricSpace.induced toTwoSidedPair toTwoSidedPair_injective PiNat.metricSpace

attribute [local instance] PiNat.dist twoSidedShiftMetric

private theorem twoSidedShiftMetric_dist_eq (x y : ℤ → Bool) :
    dist x y = dist (toTwoSidedPair x) (toTwoSidedPair y) :=
  (rfl)

/-- The left shift `σ(x)(i) = x(i + 1)` on `ℤ → Bool` as a permutation. -/
def boolShiftEquiv : Equiv.Perm (ℤ → Bool) where
  toFun := SymbolicDynamics.FullShift.shift (1 : ℤ)
  invFun := SymbolicDynamics.FullShift.shift (-1 : ℤ)
  left_inv x := by
    ext k
    simp [SymbolicDynamics.FullShift.shift_apply]
  right_inv x := by
    ext k
    simp [SymbolicDynamics.FullShift.shift_apply]

private theorem boolShiftEquiv_apply (x : ℤ → Bool) :
    boolShiftEquiv x = SymbolicDynamics.FullShift.shift (1 : ℤ) x :=
  rfl

private theorem boolShiftEquiv_inv_apply (x : ℤ → Bool) :
    boolShiftEquiv⁻¹ x = SymbolicDynamics.FullShift.shift (-1 : ℤ) x :=
  rfl

private theorem boolShiftEquiv_zpow_apply (m : ℤ) (x : ℤ → Bool) (i : ℤ) :
    (boolShiftEquiv ^ m) x i = x (m + i) := by
  induction m using Int.induction_on generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    simp only [boolShiftEquiv_apply, SymbolicDynamics.FullShift.shift_apply, ih]
    ring_nf
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-n : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    simp only [boolShiftEquiv_inv_apply, SymbolicDynamics.FullShift.shift_apply, ih]
    ring_nf

/-- The all-`false` bi-infinite binary sequence. -/
def zeroSeq : ℤ → Bool := fun _ ↦ false

/-- The bi-infinite binary sequence equal to `true` only at index `-1`. -/
def negOneBump : ℤ → Bool := fun i ↦ decide (i = -1)

private theorem dist_zeroSeq_shift_negOneBump (m : ℤ) (hm : 0 ≤ m) :
    dist ((boolShiftEquiv ^ m) zeroSeq) ((boolShiftEquiv ^ m) negOneBump) ≤ 1 / 2 := by
  rw [twoSidedShiftMetric_dist_eq, PiNat.dist_comm, ← pow_one (1 / 2 : ℝ),
    ← PiNat.mem_cylinder_iff_dist_le]
  intro i hi
  obtain rfl := Nat.lt_one_iff.1 hi
  ext <;> simp only [toTwoSidedPair, Nat.cast_zero, neg_zero, boolShiftEquiv_zpow_apply,
    zeroSeq, negOneBump, add_zero, decide_eq_false_iff_not]
  · omega
  · omega

private theorem dist_negOneShift_eq_one :
    dist ((boolShiftEquiv ^ (-1 : ℤ)) zeroSeq) ((boolShiftEquiv ^ (-1 : ℤ)) negOneBump) = 1 := by
  have hne : toTwoSidedPair ((boolShiftEquiv ^ (-1 : ℤ)) zeroSeq) ≠
      toTwoSidedPair ((boolShiftEquiv ^ (-1 : ℤ)) negOneBump) := by
    intro heq
    have h0' := congrArg Prod.fst (congrFun heq 0)
    simp only [toTwoSidedPair, Nat.cast_zero, neg_zero, boolShiftEquiv_zpow_apply, zeroSeq,
      negOneBump, add_zero, decide_true] at h0'
    cases h0'
  have hfd : PiNat.firstDiff (toTwoSidedPair ((boolShiftEquiv ^ (-1 : ℤ)) zeroSeq))
      (toTwoSidedPair ((boolShiftEquiv ^ (-1 : ℤ)) negOneBump)) = 0 := by
    rw [← Nat.le_zero]
    by_contra! hgt
    have h0' := congrArg Prod.fst (PiNat.apply_eq_of_lt_firstDiff hgt)
    simp only [toTwoSidedPair, Nat.cast_zero, neg_zero, boolShiftEquiv_zpow_apply, zeroSeq,
      negOneBump, add_zero, decide_true] at h0'
    cases h0'
  rw [twoSidedShiftMetric_dist_eq, PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- **Check 4.** On the full two-shift `(ℤ → Bool)` with metric `d(x, y) = 2 ^ (-N(x, y))`,
the point `negOneBump` (equal to `true` only at `-1`):
1. lies in every forward closed `(n, 1 / 2)`-Bowen ball around `zeroSeq`,
2. does not lie in `twoSidedBowenSet boolShiftEquiv zeroSeq (1 / 2)`,
3. is excluded already at `n = 1` in `twoSidedBowenSet_eq_iInter_image_closedBowenBall`, and
4. lies in every set of the reversed-sign intersection. -/
theorem fullShift_twoSided_check :
    (∀ n : ℕ, negOneBump ∈ TauCeti.closedBowenBall boolShiftEquiv n zeroSeq (1 / 2)) ∧
      negOneBump ∉ TauCeti.twoSidedBowenSet boolShiftEquiv zeroSeq (1 / 2) ∧
      negOneBump ∉ (boolShiftEquiv ^ (1 : ℤ)) ''
        TauCeti.closedBowenBall boolShiftEquiv (2 * 1 + 1)
          ((boolShiftEquiv ^ (-(1 : ℤ))) zeroSeq) (1 / 2) ∧
      (∀ n : ℕ, negOneBump ∈ (boolShiftEquiv ^ (-(n : ℤ))) ''
        TauCeti.closedBowenBall boolShiftEquiv (2 * n + 1)
          ((boolShiftEquiv ^ (n : ℤ)) zeroSeq) (1 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rw [TauCeti.mem_closedBowenBall_iff]
    intro k _
    rw [Equiv.Perm.iterate_eq_pow, ← zpow_natCast]
    exact dist_zeroSeq_shift_negOneBump k (Nat.cast_nonneg k)
  · intro h
    rw [TauCeti.mem_twoSidedBowenSet_iff] at h
    have h1 := h (-1)
    rw [dist_negOneShift_eq_one] at h1
    norm_num at h1
  · rintro ⟨z, hz, hz_eq⟩
    have hz' : z = (boolShiftEquiv ^ (-1 : ℤ)) negOneBump := by
      rw [← hz_eq, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    subst hz'
    rw [TauCeti.mem_closedBowenBall_iff] at hz
    have h0 := hz 0 (by omega)
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, dist_negOneShift_eq_one] at h0
    norm_num at h0
  · intro n
    refine ⟨(boolShiftEquiv ^ (n : ℤ)) negOneBump, ?_, ?_⟩
    · rw [TauCeti.mem_closedBowenBall_iff]
      intro k _
      rw [Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_natCast, ← zpow_add]
      exact dist_zeroSeq_shift_negOneBump (k + n) (by positivity)
    · rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

end FullShift

/-! ### 5. Closedness vs compactness of `twoSidedBowenSet` on `ℚ` vs `ℝ` -/

/-- **Check 5.** On `ℚ`, `twoSidedBowenSet 1 0 1` is closed (`Icc (-1 : ℚ) 1`) but not compact,
contrasting with `ℝ` where `twoSidedBowenSet 1 0 1` is compact. -/
theorem twoSidedBowenSet_rat_closed_not_compact :
    IsClosed (TauCeti.twoSidedBowenSet (1 : Equiv.Perm ℚ) 0 1) ∧
      ¬ IsCompact (TauCeti.twoSidedBowenSet (1 : Equiv.Perm ℚ) 0 1) ∧
      IsCompact (TauCeti.twoSidedBowenSet (1 : Equiv.Perm ℝ) 0 1) := by
  have hq : TauCeti.twoSidedBowenSet (1 : Equiv.Perm ℚ) 0 1 = Icc (-1 : ℚ) 1 := by
    ext y
    simp only [TauCeti.mem_twoSidedBowenSet_iff, one_zpow, Equiv.Perm.one_apply,
      Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg, abs_le, mem_Icc]
    exact ⟨fun h ↦ ⟨by exact_mod_cast (h 0).1, by exact_mod_cast (h 0).2⟩,
      fun ⟨h1, h2⟩ _ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  have hr : TauCeti.twoSidedBowenSet (1 : Equiv.Perm ℝ) 0 1 = Icc (-1 : ℝ) 1 := by
    ext y
    simp [abs_le]
  have hcont : Continuous ⇑(1 : Equiv.Perm ℚ) := by
    simpa only [Equiv.Perm.coe_one] using continuous_id
  have hcont' : Continuous ⇑((1 : Equiv.Perm ℚ).symm) := by
    simpa [Equiv.Perm.one_def] using continuous_id
  refine ⟨TauCeti.isClosed_twoSidedBowenSet hcont hcont' 0 1, ?_, ?_⟩
  · intro hc
    rw [hq] at hc
    have him : IsClosed ((Rat.cast : ℚ → ℝ) '' Icc (-1 : ℚ) 1) :=
      (hc.image Rat.continuous_coe_real).isClosed
    let z : ℝ := √2 - 1
    have hsqrt1 : 1 < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsqrt2 : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hz_mem : z ∈ closure ((Rat.cast : ℚ → ℝ) '' Icc (-1 : ℚ) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hlt : max (0 : ℝ) (z - ε / 2) < min (1 : ℝ) (z + ε / 2) := by
        simp only [lt_min_iff, max_lt_iff, z]
        refine ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hqIcc : q ∈ Icc (-1 : ℚ) 1 := by
        have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
        have hq1' : (q : ℝ) ≤ 1 := hq2.le.trans (min_le_left _ _)
        exact ⟨by exact_mod_cast (by linarith : (-1 : ℝ) ≤ q), by exact_mod_cast hq1'⟩
      refine ⟨(q : ℝ), ⟨q, hqIcc, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have hlo : z - ε / 2 < q := (le_max_right _ _).trans_lt hq1
      have hhi : (q : ℝ) < z + ε / 2 := hq2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    rw [him.closure_eq] at hz_mem
    obtain ⟨q, _, hqz⟩ := hz_mem
    have hirr : √2 = ((q + 1 : ℚ) : ℝ) := by
      push_cast
      linarith [hqz]
    exact irrational_sqrt_two.ne_rat (q + 1) hirr
  · rw [hr]
    exact isCompact_Icc

/-! ### 6. Positivity of Lipschitz constant for open Bowen balls -/

/-- **Check 6.** A constant semiconjugacy `h : ℝ → Unit` has `LipschitzWith 0 h`, yet fails
to map `bowenBall id 1 0 1` into `bowenBall id 1 () ((0 : ℝ≥0) * 1) = ∅`; weakening to
`L = 1` restores the inclusion. -/
theorem lipschitz_zero_bowenBall_counterexample :
    Function.Semiconj (fun _ : ℝ ↦ ()) id id ∧
      LipschitzWith 0 (fun _ : ℝ ↦ ()) ∧
      ¬ MapsTo (fun _ : ℝ ↦ ()) (TauCeti.bowenBall id 1 0 1)
          (TauCeti.bowenBall id 1 () (((0 : ℝ≥0) : ℝ) * 1)) ∧
      MapsTo (fun _ : ℝ ↦ ()) (TauCeti.bowenBall id 1 0 1)
          (TauCeti.bowenBall id 1 () (((1 : ℝ≥0) : ℝ) * 1)) := by
  have hconj : Function.Semiconj (fun _ : ℝ ↦ ()) id id := fun _ ↦ rfl
  have hLip0 : LipschitzWith 0 (fun _ : ℝ ↦ ()) := fun _ _ ↦ by simp
  refine ⟨hconj, hLip0, ?_, ?_⟩
  · intro hmap
    have hmem := hmap (TauCeti.self_mem_bowenBall zero_lt_one)
    simp at hmem
  · exact hconj.mapsTo_bowenBall_of_lipschitzWith (L := 1) (by norm_num)
      (hLip0.weaken zero_le_one) 1 0 1

/-! ### 7. Continuous flow vs time-`1` map on `UnitAddCircle` -/

/-- **Check 7.** For the unit-speed flow `ϕ = AddCircle.translationFlow 1` on `UnitAddCircle`,
the time-`1` map is `id`, so `bowenBall (ϕ 1) 0 0 (1 / 4) = univ ≠ ϕ.bowenBall 0 0 (1 / 4)`,
whereas for all `n ≥ 1`, `δ ≤ 1 / 4`, and `x`, `bowenBall (ϕ 1) n x δ ⊆ ϕ.bowenBall n x (1 / 4)`. -/
theorem translationFlow_bowenBall_comparison :
    let ϕ := AddCircle.translationFlow (1 : ℝ)
    ϕ 1 = id ∧
      TauCeti.bowenBall (ϕ 1) 0 0 (1 / 4) ≠ ϕ.bowenBall 0 0 (1 / 4) ∧
      ∀ {n : ℕ} {δ : ℝ}, 0 < n → δ ≤ 1 / 4 → ∀ x : UnitAddCircle,
        TauCeti.bowenBall (ϕ 1) n x δ ⊆ ϕ.bowenBall n x (1 / 4) := by
  let ϕ := AddCircle.translationFlow (1 : ℝ)
  refine ⟨(AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1), ?_, ?_⟩
  · intro h
    have hp : ((1 / 2 : ℝ) : UnitAddCircle) ∈ TauCeti.bowenBall (ϕ 1) 0 0 (1 / 4) := by
      simp
    rw [h, Flow.bowenBall_zero, Metric.mem_ball, dist_zero_right] at hp
    have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = |(1 / 2 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num)
    rw [hnorm] at hp
    norm_num at hp
  · intro n δ hn hδ x
    rw [← mul_one (n : ℝ)]
    refine ϕ.bowenBall_apply_subset_bowenBall_mul zero_le_one (fun y z hyz u _ ↦ ?_) hn x
    have hdist : dist (ϕ u y) (ϕ u z) = dist y z := by
      simp [ϕ, AddCircle.translationFlow_apply]
    linarith

end TauCeti.Examples.BowenBall
