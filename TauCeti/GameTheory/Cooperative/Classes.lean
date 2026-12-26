/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classes of cooperative games and convexity characterizations

This file develops the elementary hierarchy of cooperative-game set functions `v : Finset ι → ℝ`
on an arbitrary player type `ι`: superadditive, monotone, additive, and convex (supermodular,
expressed as `TauCeti.IsSubmodular (-v)`).

## Main statements

* `TauCeti.isSubmodular_neg_iff_forall_insert`: a set function is convex if and only if its
  marginal contributions increase with the coalition.
* `TauCeti.add_le_union_of_isSubmodular_neg`: every normalized convex game (`v ∅ = 0`) is
  superadditive.
* `TauCeti.empty_nonpos_of_superadditive`, `TauCeti.monotone_of_superadditive_of_nonneg`:
  superadditive set functions have `v ∅ ≤ 0`, and nonnegative superadditive set functions are
  monotone.
* `TauCeti.isSubmodular_neg_smul`, `TauCeti.isSubmodular_neg_add`,
  `TauCeti.isSubmodular_neg_finsetSum`, `TauCeti.isSubmodular_neg_add_finsetSum`: closure of
  convex set functions under nonnegative scaling, sums, and additive shifts.
* `TauCeti.isSubmodular_neg_comp_sum`: **measure games** — composing a function convex on
  `Set.Ici 0` with a nonnegative additive set function yields a convex set function.

## References

* L. S. Shapley, *Notes on n-person games VII: cores of convex games*, RAND RM-4571-PR (1965),
  Section 1 (1)–(4); published in *Internat. J. Game Theory* **1** (1971), 11–26.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Increasing marginal contributions.** A set function `v : Finset ι → ℝ` is convex
(`IsSubmodular (-v)`) if and only if every player's marginal contribution is nondecreasing as
the coalition grows. No finiteness of `ι` or normalization `v ∅ = 0` is required. -/
theorem isSubmodular_neg_iff_forall_insert (v : Finset ι → ℝ) :
    IsSubmodular (-v) ↔
      ∀ S T : Finset ι, S ⊆ T → ∀ i, i ∉ T → v (insert i S) - v S ≤ v (insert i T) - v T := by
  constructor
  · intro hv S T hST i hiT
    have h := hv.apply (insert i S) T
    have hunion : insert i S ⊔ T = insert i T := by grind
    have hinter : insert i S ⊓ T = S := by grind
    simp only [Pi.neg_apply, hunion, hinter] at h
    linarith
  · intro h
    refine isSubmodular_iff_insert_insert_add_le.mpr fun S a b ha _hb hab ↦ ?_
    have hstep := h S (insert b S) (subset_insert b S) a (by simp [ha, hab])
    simp only [Pi.neg_apply]
    linarith

/-- Every normalized convex game (`v ∅ = 0`) is superadditive. -/
theorem add_le_union_of_isSubmodular_neg {v : Finset ι → ℝ} (hv : IsSubmodular (-v))
    (h0 : v ∅ = 0) {S T : Finset ι} (hdisj : Disjoint S T) :
    v S + v T ≤ v (S ∪ T) := by
  have h := hv.apply S T
  have hinter : S ⊓ T = ∅ := disjoint_iff_inter_eq_empty.mp hdisj
  simp only [Pi.neg_apply, hinter, h0] at h
  linarith

/-- Every superadditive set function has nonpositive empty-coalition worth. -/
theorem empty_nonpos_of_superadditive {v : Finset ι → ℝ}
    (hv : ∀ S T : Finset ι, Disjoint S T → v S + v T ≤ v (S ∪ T)) :
    v ∅ ≤ 0 := by
  have h := hv ∅ ∅ (disjoint_empty_left ∅)
  simp only [union_empty] at h
  linarith

/-- A nonnegative superadditive set function is monotone. -/
theorem monotone_of_superadditive_of_nonneg {v : Finset ι → ℝ}
    (hv : ∀ S T : Finset ι, Disjoint S T → v S + v T ≤ v (S ∪ T))
    (hnn : ∀ S : Finset ι, 0 ≤ v S) : Monotone v := by
  intro S T hST
  have h := hv S (T \ S) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset hST] at h
  linarith [hnn (T \ S)]

/-- A nonnegative multiple of a convex set function is convex. -/
theorem isSubmodular_neg_smul {v : Finset ι → ℝ} (hv : IsSubmodular (-v)) {c : ℝ} (hc : 0 ≤ c) :
    IsSubmodular (-(c • v)) := by
  have heq : -(c • v) = fun S ↦ c * (-v) S := by
    ext S
    simp [mul_neg]
  rw [heq]
  exact hv.const_mul hc

/-- The sum of two convex set functions is convex. -/
theorem isSubmodular_neg_add {v w : Finset ι → ℝ} (hv : IsSubmodular (-v))
    (hw : IsSubmodular (-w)) : IsSubmodular (-(v + w)) := by
  have heq : -(v + w) = fun S ↦ (-v) S + (-w) S := by
    ext S
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  rw [heq]
  exact hv.add hw

/-- Every additive set function is convex. -/
@[simp]
theorem isSubmodular_neg_finsetSum (a : ι → ℝ) :
    IsSubmodular (-(fun S : Finset ι ↦ ∑ i ∈ S, a i)) := by
  have heq : -(fun S : Finset ι ↦ ∑ i ∈ S, a i) = fun S ↦ ∑ i ∈ S, -a i := by
    ext S
    simp [sum_neg_distrib]
  rw [heq]
  exact isSubmodular_finsetSum (-a)

/-- Adding an additive set function preserves convexity. -/
theorem isSubmodular_neg_add_finsetSum {v : Finset ι → ℝ} (hv : IsSubmodular (-v)) (a : ι → ℝ) :
    IsSubmodular (-(fun S : Finset ι ↦ v S + ∑ i ∈ S, a i)) :=
  isSubmodular_neg_add hv (isSubmodular_neg_finsetSum a)

private theorem convexOn_Ici_sub_le_sub {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    f (a + c) - f a ≤ f (b + c) - f b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  have hden : 0 < b + c - a := by linarith
  let t : ℝ := (b - a) / (b + c - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : 0 ≤ 1 - t := by
    have : 1 - t = c / (b + c - a) := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    rw [this]
    exact div_nonneg hc hden.le
  have hbc : 0 ≤ b + c := by linarith
  have h1 := hf.2 ha hbc ht1 ht0 (by ring)
  have h2 := hf.2 ha hbc ht0 ht1 (by ring)
  have hb_eq : (1 - t) • a + t • (b + c) = b := by
    simp only [smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  have hac_eq : t • a + (1 - t) • (b + c) = a + c := by
    simp only [smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  rw [hb_eq] at h1
  rw [hac_eq] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- **Measure games.** For nonnegative player weights `m : ι → ℝ` and a function `f : ℝ → ℝ`
convex on `[0, ∞)`, the set function `S ↦ f (∑ i ∈ S, m i)` is convex. -/
theorem isSubmodular_neg_comp_sum {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) :
    IsSubmodular (-(fun S : Finset ι ↦ f (∑ i ∈ S, m i))) := by
  refine (isSubmodular_neg_iff_forall_insert _).mpr fun S T hST i hiT ↦ ?_
  have hiS : i ∉ S := fun h ↦ hiT (hST h)
  rw [sum_insert hiS, sum_insert hiT, add_comm (m i), add_comm (m i)]
  exact convexOn_Ici_sub_le_sub hf (sum_nonneg fun j _ ↦ hm j)
    (sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ hm j) (hm i)

/-! ### Examples and sharpness checks -/

-- `v S = |S| ^ 2` is a measure game with unit weights and `f x = x ^ 2`, hence convex.
example : IsSubmodular (-(fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2)) := by
  have heq : (fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2) =
      fun S ↦ (∑ _i ∈ S, (1 : ℝ)) ^ 2 := by
    ext S
    simp
  have hsq : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) :=
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  rw [heq]
  exact isSubmodular_neg_comp_sum (fun _ ↦ zero_le_one) hsq

-- The three-player majority game is monotone and superadditive, yet not convex.
example :
    let v : Finset (Fin 3) → ℝ := fun S ↦ if 2 ≤ S.card then 1 else 0
    Monotone v ∧ (∀ S T, Disjoint S T → v S + v T ≤ v (S ∪ T)) ∧ ¬ IsSubmodular (-v) := by
  intro v
  have hsuper : ∀ S T : Finset (Fin 3), Disjoint S T → v S + v T ≤ v (S ∪ T) := by
    intro S T hdisj
    have hcard : S.card + T.card ≤ 3 := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_univ (S ∪ T)
    simp only [v, card_union_of_disjoint hdisj]
    split_ifs <;> first | omega | norm_num
  refine ⟨monotone_of_superadditive_of_nonneg hsuper
      (fun S ↦ by simp only [v]; split_ifs <;> norm_num),
    hsuper, fun h ↦ ?_⟩
  have hp := h.apply {0, 1} {1, 2}
  norm_num [v, Finset.union_insert, Finset.insert_comm] at hp

-- The constant set function `1` is convex yet not superadditive: `v ∅ = 0` is necessary.
example :
    let v : Finset (Fin 1) → ℝ := fun _ ↦ 1
    IsSubmodular (-v) ∧ ¬ (∀ S T, Disjoint S T → v S + v T ≤ v (S ∪ T)) := by
  intro v
  refine ⟨isSubmodular_const (-1), fun h ↦ ?_⟩
  have h0 := empty_nonpos_of_superadditive h
  norm_num [v] at h0

-- Convexity of `f` on `[0, ∞)` is necessary in `isSubmodular_neg_comp_sum`: `f x = min x 1`
-- gives `v S = min |S| 1`, which fails supermodularity on two players.
example : ¬ IsSubmodular (-(fun S : Finset (Fin 2) ↦ min (S.card : ℝ) 1)) := by
  intro h
  have hp := h.apply {0} {1}
  norm_num [Finset.union_insert, Finset.inter_singleton_of_notMem] at hp

end TauCeti
