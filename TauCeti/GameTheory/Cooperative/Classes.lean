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
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Classes of cooperative games and convexity characterizations

This file develops the elementary hierarchy of cooperative-game set functions `v : Finset ι → ℝ`
on an arbitrary player type `ι`: superadditive, monotone, additive, and convex (supermodular,
expressed as `TauCeti.IsSubmodular (-v)`).

## Main statements

* `TauCeti.isSubmodular_neg_iff_forall_insert`: a set function is convex if and only if its
  marginal contributions increase with the coalition.
* `TauCeti.add_le_union_of_isSubmodular_neg`: every convex set function with `v ∅ ≤ 0` (in
  particular, every normalized convex game) is superadditive.
* `TauCeti.empty_nonpos_of_superadditive`,
  `TauCeti.monotone_of_superadditive_of_singleton_nonneg`: superadditive set functions have
  `v ∅ ≤ 0`, and superadditive set functions with nonnegative singleton worths are monotone.
* `TauCeti.isSubmodular_neg_smul`, `TauCeti.isSubmodular_neg_add`,
  `TauCeti.isSubmodular_neg_finsetSum`, `TauCeti.isSubmodular_neg_add_finsetSum_iff`: closure of
  convex set functions under nonnegative scaling, sums, and additive shifts.
* `TauCeti.isSubmodular_neg_comp_sum`: **measure games** — composing a function convex on
  `Set.Ici 0` with a nonnegative additive set function yields a convex set function.

## References

* L. S. Shapley, *Notes on n-person games VII: cores of convex games*, RAND RM-4571-PR (1965),
  Section 1, (1)–(3), the unnumbered display on increasing marginal utility, and Section 1.1, (4);
  published in *Internat. J. Game Theory* **1** (1971), 11–26. Shapley assumes `v ∅ = 0` for
  games; the statements here drop normalization or weaken it to `v ∅ ≤ 0` where possible, and the
  elementary superadditivity and closure properties are proved here.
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

/-- Every convex set function with nonpositive empty-coalition worth (in particular, every
normalized convex game) is superadditive. -/
theorem add_le_union_of_isSubmodular_neg {v : Finset ι → ℝ} (hv : IsSubmodular (-v))
    (h0 : v ∅ ≤ 0) {S T : Finset ι} (hdisj : Disjoint S T) :
    v S + v T ≤ v (S ∪ T) := by
  have h := hv.apply S T
  have hinter : S ⊓ T = ∅ := disjoint_iff_inter_eq_empty.mp hdisj
  simp only [Pi.neg_apply, hinter] at h
  linarith

/-- Every superadditive set function has nonpositive empty-coalition worth. -/
theorem empty_nonpos_of_superadditive {v : Finset ι → ℝ}
    (hv : ∀ S T : Finset ι, Disjoint S T → v S + v T ≤ v (S ∪ T)) :
    v ∅ ≤ 0 := by
  have h := hv ∅ ∅ (disjoint_empty_left ∅)
  simp only [union_empty] at h
  linarith

/-- A superadditive set function with nonnegative singleton worths is monotone. In particular,
every nonnegative superadditive set function is monotone, without requiring `v ∅ = 0`. -/
theorem monotone_of_superadditive_of_singleton_nonneg {v : Finset ι → ℝ}
    (hv : ∀ S T : Finset ι, Disjoint S T → v S + v T ≤ v (S ∪ T))
    (hnn : ∀ i : ι, 0 ≤ v {i}) : Monotone v := by
  refine monotone_iff_forall_le_insert.mpr fun S a ha ↦ ?_
  have h := hv S {a} (disjoint_singleton_right.mpr ha)
  rw [union_singleton] at h
  linarith [hnn a]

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
    simp only [Pi.neg_apply, Pi.add_apply, neg_add]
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

/-- Adding an additive set function preserves convexity, and conversely. -/
@[simp]
theorem isSubmodular_neg_add_finsetSum_iff (v : Finset ι → ℝ) (a : ι → ℝ) :
    IsSubmodular (-(fun S : Finset ι ↦ v S + ∑ i ∈ S, a i)) ↔ IsSubmodular (-v) := by
  refine ⟨fun h ↦ ?_, fun hv ↦ isSubmodular_neg_add hv (isSubmodular_neg_finsetSum a)⟩
  have h' := isSubmodular_neg_add h (isSubmodular_neg_finsetSum (-a))
  have heq : (fun S : Finset ι ↦ v S + ∑ i ∈ S, a i) + (fun S ↦ ∑ i ∈ S, (-a) i) = v := by
    ext S
    simp [sum_neg_distrib]
  rwa [heq] at h'

/-- **Measure games.** For nonnegative player weights `m : ι → ℝ` and a function `f : ℝ → ℝ`
convex on `[0, ∞)`, the set function `S ↦ f (∑ i ∈ S, m i)` is convex. -/
theorem isSubmodular_neg_comp_sum {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) :
    IsSubmodular (-(fun S : Finset ι ↦ f (∑ i ∈ S, m i))) := by
  refine (isSubmodular_neg_iff_forall_insert _).mpr fun S T hST i hiT ↦ ?_
  have hiS : i ∉ S := notMem_mono hST hiT
  have hS : 0 ≤ ∑ j ∈ S, m j := sum_nonneg fun j _ ↦ hm j
  have hT : 0 ≤ ∑ j ∈ T, m j := sum_nonneg fun j _ ↦ hm j
  rw [sum_insert hiS, sum_insert hiT, add_comm (m i), add_comm (m i)]
  exact hf.sub_le_sub_of_le (Set.mem_Ici.mpr hS) (Set.mem_Ici.mpr (add_nonneg hT (hm i)))
    (hm i) (sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ hm j)

/-! ### Examples and sharpness checks -/

-- `v S = |S| ^ 2` is a measure game with unit weights and `f x = x ^ 2`, hence convex.
example : IsSubmodular (-(fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2)) := by
  have heq : (fun S : Finset (Fin 3) ↦ (S.card : ℝ) ^ 2) =
      fun S ↦ (∑ _i ∈ S, (1 : ℝ)) ^ 2 := by
    ext S
    simp
  rw [heq]
  exact isSubmodular_neg_comp_sum (fun _ ↦ zero_le_one) (convexOn_pow 2)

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
  refine ⟨monotone_of_superadditive_of_singleton_nonneg hsuper (fun i ↦ by simp [v]),
    hsuper, fun h ↦ ?_⟩
  have hp := h.apply {0, 1} {1, 2}
  norm_num [v, Finset.union_insert, Finset.insert_comm] at hp

-- The constant set function `1` is convex yet not superadditive: `v ∅ ≤ 0` is necessary
-- in `add_le_union_of_isSubmodular_neg`.
example :
    let v : Finset (Fin 1) → ℝ := fun _ ↦ 1
    IsSubmodular (-v) ∧ ¬ (∀ S T, Disjoint S T → v S + v T ≤ v (S ∪ T)) := by
  intro v
  refine ⟨isSubmodular_const (-1), fun h ↦ ?_⟩
  have h0 := empty_nonpos_of_superadditive h
  norm_num [v] at h0

-- Convexity of `f` on `[0, ∞)` is necessary in `isSubmodular_neg_comp_sum`: with unit weights
-- and `f x = min x 1`, `f` is not convex on `[0, ∞)` and `v S = min |S| 1` is not convex.
example :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ min x 1
    (∀ i, 0 ≤ m i) ∧ ¬ ConvexOn ℝ (Set.Ici 0) f ∧
      ¬ IsSubmodular (-(fun S : Finset (Fin 2) ↦ f (∑ i ∈ S, m i))) := by
  intro m f
  have hnot : ¬ IsSubmodular (-(fun S : Finset (Fin 2) ↦ f (∑ i ∈ S, m i))) := by
    intro h
    have hp := h.apply {0} {1}
    norm_num [f, m, Finset.union_insert, Finset.inter_singleton_of_notMem] at hp
  exact ⟨fun _ ↦ zero_le_one, fun hf ↦ hnot (isSubmodular_neg_comp_sum (fun _ ↦ zero_le_one) hf),
    hnot⟩

-- Nonnegativity of `m` is necessary in `isSubmodular_neg_comp_sum`: with weights `(1, -1)` and
-- `f x = x ^ 2`, `f` is convex on `[0, ∞)` yet `S ↦ f (∑ i ∈ S, m i)` is not convex.
example :
    let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) ∧
      ¬ IsSubmodular (-(fun S : Finset (Fin 2) ↦ (∑ i ∈ S, m i) ^ 2)) := by
  intro m
  refine ⟨convexOn_pow 2, fun h ↦ ?_⟩
  have hp := h.apply {0} {1}
  norm_num [m, Finset.union_insert, Finset.inter_singleton_of_notMem] at hp

end TauCeti
