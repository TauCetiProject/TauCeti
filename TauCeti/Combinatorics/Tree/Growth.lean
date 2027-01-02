/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Combinatorics.Tree.BranchingNumber

/-!
# Branching number and lower growth of locally finite trees

The lower exponential growth rate `T.lowerGrowth` measures the sizes of whole generations.
Since each positive generation is a cutset, `branchingNumber_le_lowerGrowth` bounds the
branching number by this rate. On a spherically symmetric tree the bound is sharp:
`IsSphericallySymmetric.branchingNumber_eq_lowerGrowth` uses the flow that distributes its
strength uniformly over each generation. In particular, both invariants of the complete
`b`-ary tree equal `b`, including when `b = 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2, (1.1) and Exercise 1.2.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.LocallyFiniteTree

/-- The lower exponential growth rate of a tree, the liminf of the `n`th roots of its
generation sizes. -/
noncomputable def lowerGrowth (T : LocallyFiniteTree) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop

variable {T : LocallyFiniteTree}

/-- Expression for the lower growth rate in terms of the generation sizes. -/
theorem lowerGrowth_def : T.lowerGrowth =
    liminf (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop := (rfl)

/-- The branching number is at most the lower growth rate (Lyons–Peres (1.1)). -/
theorem branchingNumber_le_lowerGrowth (T : LocallyFiniteTree) :
    T.branchingNumber ≤ T.lowerGrowth := by
  rw [branchingNumber_def, lowerGrowth_def]
  refine sSup_le fun t ht ↦ ?_
  simp only [Set.mem_ofPred_eq] at ht
  by_contra! hlt
  obtain ⟨μ, hgμ, hμt⟩ := exists_between hlt
  have hr : μ * t⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_lt_of_lt_mul (by rwa [one_mul])
  -- At arbitrarily large depths the level cut costs at most `(μ / t) ^ n`.
  have hsmall := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).eventually (gt_mem_nhds ht)
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hgμ
  obtain ⟨n, hn, hcost, hn0⟩ := (hfreq.and_eventually (hsmall.and (eventually_gt_atTop 0))).exists
  rw [ENNReal.rpow_inv_lt_iff (Nat.cast_pos.2 hn0), ENNReal.rpow_natCast] at hn
  refine hcost.not_ge ?_
  calc
    _ ≤ ∑' x : {x | T.IsVertex x ∧ x.length = n}, t⁻¹ ^ (x : List ℕ).length :=
      iInf₂_le _ (T.isCutset_setOf_isVertex_length hn0.ne')
    _ = (T.generationSize n : ℝ≥0∞) * t⁻¹ ^ n :=
      tsum_setOf_isVertex_length_comp_length (t⁻¹ ^ ·) n
    _ ≤ (μ * t⁻¹) ^ n := by rw [mul_pow]; exact mul_le_mul_left hn.le _

/-- On a finite tree the `n`th roots of the generation sizes tend to `0`. -/
theorem tendsto_generationSize_rpow_inv_of_isFinite (h : T.IsFinite) :
    Tendsto (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := isFinite_iff_exists_generationSize_eq_zero.1 h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  rw [generationSize_eq_zero_of_le hn hN, Nat.cast_zero, ENNReal.zero_rpow_of_pos (by positivity)]

/-- The lower growth rate vanishes exactly for finite trees. -/
@[simp] theorem lowerGrowth_eq_zero_iff : T.lowerGrowth = 0 ↔ T.IsFinite := by
  constructor
  · intro h
    exact branchingNumber_eq_zero_iff.1
      (nonpos_iff_eq_zero.1 (T.branchingNumber_le_lowerGrowth.trans_eq h))
  · exact fun h ↦ lowerGrowth_def.trans (tendsto_generationSize_rpow_inv_of_isFinite h).liminf_eq

/-- Below the lower growth rate, a positive multiple of `t ^ n` bounds every generation size
from below, not just those of sufficiently large depth. -/
theorem exists_pos_mul_pow_le_generationSize {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T.lowerGrowth) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ n : ℕ, c * t ^ n ≤ T.generationSize n := by
  have hinf : ¬T.IsFinite := mt lowerGrowth_eq_zero_iff.2 (ne_bot_of_gt ht)
  rw [lowerGrowth_def] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf ht)
  -- The factor `max t 1 ^ N` covers all the exceptional generations at once.
  have hM : 1 ≤ max t 1 ^ N := one_le_pow₀ (le_max_right _ _)
  have hpos := zero_lt_one.trans_le hM
  refine ⟨_, inv_pos.2 hpos, fun n ↦ (inv_mul_le_iff₀ hpos).2 ?_⟩
  rcases le_or_gt n N with hn | hn
  · have hne : T.generationSize n ≠ 0 := fun h ↦
      hinf (isFinite_iff_exists_generationSize_eq_zero.2 ⟨n, h⟩)
    have hsize : 1 ≤ (T.generationSize n : ℝ≥0) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hne)
    refine le_trans ?_ (le_mul_of_one_le_right zero_le hsize)
    exact (pow_le_pow_left₀ zero_le (le_max_left t 1) n).trans
      (pow_le_pow_right₀ (le_max_right _ _) hn)
  · have h := hN n hn.le
    rw [ENNReal.lt_rpow_inv_iff (Nat.cast_pos.2 (Nat.zero_lt_of_lt hn)), ENNReal.rpow_natCast] at h
    refine le_trans ?_ (le_mul_of_one_le_left zero_le hM)
    exact_mod_cast h.le

/-! ### Spherically symmetric trees -/

/-- A tree is spherically symmetric if the number of children of a vertex depends only on
its depth. -/
def IsSphericallySymmetric (T : LocallyFiniteTree) : Prop :=
  ∀ u v, T.IsVertex u → T.IsVertex v → u.length = v.length → T.val u = T.val v

/-- Spherical symmetry expressed using the degree field. -/
theorem isSphericallySymmetric_iff : T.IsSphericallySymmetric ↔
    ∀ u v, T.IsVertex u → T.IsVertex v → u.length = v.length → T.val u = T.val v := (Iff.rfl)

/-- In a spherically symmetric tree the degree of any vertex is the factor by which the size
of its generation changes at the next step. -/
theorem IsSphericallySymmetric.generationSize_succ_eq_mul (hs : T.IsSphericallySymmetric)
    {x : List ℕ} (hx : T.IsVertex x) :
    T.generationSize (x.length + 1) = T.generationSize x.length * T.val x := by
  have hlevel := T.finite_setOf_isVertex_length x.length
  rw [generationSize_succ_eq_sum_val]
  calc
    _ = ∑ _y ∈ hlevel.toFinset, T.val x := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyv, hlen⟩ := hlevel.mem_toFinset.1 hy
      exact isSphericallySymmetric_iff.1 hs y x hyv hx hlen
    _ = _ := by simp [generationSize_eq_ncard, Set.ncard_eq_toFinset_card _ hlevel]

/-- On an infinite spherically symmetric tree, assigning equal shares of `c` to the vertices
of each generation gives a flow. -/
theorem IsSphericallySymmetric.isFlow_div_generationSize (hs : T.IsSphericallySymmetric)
    (hinf : ¬T.IsFinite) (c : ℝ≥0) : T.IsFlow fun x ↦ c / T.generationSize x.length := by
  refine isFlow_iff.2 fun x hx _ ↦ ?_
  have hd : T.val x ≠ 0 := by
    intro h
    exact hinf (isFinite_iff_exists_generationSize_eq_zero.2
      ⟨x.length + 1, by rw [hs.generationSize_succ_eq_mul hx, h, mul_zero]⟩)
  simp only [List.length_append, List.length_singleton, hs.generationSize_succ_eq_mul hx,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_div_assoc, mul_comm _ c, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hd)]

/-- If the root has a child, the function that assigns equal shares of `c` to the vertices of each
generation has strength `c`. -/
theorem strength_div_generationSize (hd : T.rootDegree ≠ 0) (c : ℝ≥0) :
    T.strength (fun x ↦ c / T.generationSize x.length) = c := by
  simp [strength_eq, mul_div_cancel₀ c (Nat.cast_ne_zero.2 hd)]

/-- **Branching number of a spherically symmetric tree** (Lyons–Peres, Exercise 1.2).
The lower growth bound is sharp for such trees, with no bound on their degrees. -/
theorem IsSphericallySymmetric.branchingNumber_eq_lowerGrowth (hs : T.IsSphericallySymmetric) :
    T.branchingNumber = T.lowerGrowth := by
  refine T.branchingNumber_le_lowerGrowth.antisymm ?_
  by_contra! hlt
  obtain ⟨t, hbt, htg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have ht := ENNReal.coe_pos.1 (zero_le.trans_lt hbt)
  have hinf : ¬T.IsFinite := mt lowerGrowth_eq_zero_iff.2 (ne_bot_of_gt htg)
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_pow_le_generationSize htg
  have hflow := hs.isFlow_div_generationSize hinf c
  refine hbt.not_ge (hflow.le_branchingNumber ?_ fun x hx _ ↦ ?_)
  · rwa [strength_div_generationSize fun h ↦
      hinf (isFinite_iff_exists_generationSize_eq_zero.2 ⟨1, by rwa [generationSize_one]⟩)]
  · have hn : T.generationSize x.length ≠ 0 := fun h ↦ generationSize_eq_zero_iff.1 h x hx rfl
    rw [← one_div, div_le_div_iff₀ (by positivity) (pow_pos ht _), one_mul]
    exact hbound _

/-- Pruning a degree function that depends only on depth gives a spherically symmetric tree. -/
theorem isSphericallySymmetric_prune_comp_length (f : ℕ → ℕ) :
    (prune fun u ↦ f u.length).IsSphericallySymmetric := by
  refine isSphericallySymmetric_iff.2 fun u v hu hv hlen ↦ ?_
  simp [isVertex_prune.1 hu, isVertex_prune.1 hv, hlen]

/-- If every vertex of depth `i` has `f i` children, the generation `n` has `∏ f i` vertices, the
product over `i < n`. -/
theorem generationSize_prune_comp_length (f : ℕ → ℕ) (n : ℕ) :
    (prune fun u ↦ f u.length).generationSize n = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, generationSize_succ_eq_sum_val,
      generationSize_eq_ncard, Set.ncard_eq_toFinset_card _ (finite_setOf_isVertex_length _ n),
      ← smul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun u hu ↦ ?_
    obtain ⟨hv, rfl⟩ := (finite_setOf_isVertex_length _ n).mem_toFinset.1 hu
    simp [isVertex_prune.1 hv]

/-- The complete `b`-ary tree is spherically symmetric. -/
@[simp] theorem isSphericallySymmetric_prune_const (b : ℕ) :
    (prune fun _ ↦ b).IsSphericallySymmetric :=
  isSphericallySymmetric_prune_comp_length fun _ ↦ b

/-- The complete `b`-ary tree has lower growth rate `b`. -/
@[simp] theorem lowerGrowth_prune_const (b : ℕ) : (prune fun _ ↦ b).lowerGrowth = b := by
  rw [lowerGrowth_def]
  refine (liminf_congr ?_).trans (liminf_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [ENNReal.pow_rpow_inv_natCast hn.ne']

/-- The complete `b`-ary tree has branching number `b`. -/
@[simp] theorem branchingNumber_prune_const (b : ℕ) : (prune fun _ ↦ b).branchingNumber = b := by
  rw [(isSphericallySymmetric_prune_const b).branchingNumber_eq_lowerGrowth,
    lowerGrowth_prune_const]

end TauCeti.LocallyFiniteTree
