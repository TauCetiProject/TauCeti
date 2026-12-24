/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.GroupTheory.FreeAbelianGroup.FiberCancels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Preorder.Finite
import TauCeti.LinearAlgebra.Submodule.Basic
import TauCeti.LinearAlgebra.Submodule.QPochhammer

/-!
# Alternating sums over the subspaces with a given sum with a fixed subspace

Let `K` be a finite division ring with `q` elements, `V` a `K`-vector space with finitely many
subspaces and `W ≠ 0` a subspace. For every subspace `B`,
`∑ (-1) ^ dim A * q ^ (dim A).choose 2 = 0`, the sum over the subspaces `A` with `A + W = B`
(`TauCeti.sum_submodule_sup_eq_neg_one_pow_mul_pow_choose`). The sum over the `A` with `A + W ≤ B`
is empty unless `W ≤ B`, and is then the sum over all `A ≤ B`, which is the finite `q`-Pochhammer
product `(1; q)_{dim B} = 0`; the claim follows by induction on `B`.

Equivalently, the weights `(-1) ^ dim A * q ^ (dim A).choose 2` cancel on the fibres of every map
on subspaces for which the image of `A` depends only on `A + W`
(`TauCeti.fiberCancels_neg_one_pow_mul_pow_choose`). These are the weights of the congruence
relation between the Hecke correspondences and the Frobenius at a split place of a unitary group.

## Main results

* `TauCeti.sum_submodule_sup_eq_neg_one_pow_mul_pow_choose`: the sum over `A + W = B` vanishes.
* `TauCeti.fiberCancels_neg_one_pow_mul_pow_choose`: the weights cancel along every map that
  factors through `A ↦ A + W`.

## Attribution

Adapted from `New.Variety.sum_moebius_sup_eq_zero` and
`New.Variety.cancels_moebius_of_factorsThrough_sup` in
`src/Lib/Shimura/IntegralModel/TowerExistence.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). Stated here for
any vector space with finitely many subspaces over a finite division ring, and for coefficients in
any commutative ring.
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [Fintype (Submodule K V)] {W : Submodule K V}

open scoped Classical in
/-- **The alternating sum over the subspaces `A` with `A + W = B` vanishes** for `W ≠ 0`: over a
finite division ring `K` with `q = Nat.card K` elements,
`∑ (-1) ^ dim A * q ^ (dim A).choose 2 = 0`, the sum over the subspaces `A` of `V` with
`A ⊔ W = B`. -/
theorem sum_submodule_sup_eq_neg_one_pow_mul_pow_choose {R : Type*} [CommRing R] (hW : W ≠ ⊥)
    (B : Submodule K V) :
    ∑ A : Submodule K V with A ⊔ W = B,
      (-1 : R) ^ finrank K A * (Nat.card K : R) ^ (finrank K A).choose 2 = 0 := by
  have : Finite V := finite_of_finite_submodule (K := K)
  set m : Submodule K V → R := fun A ↦
    (-1 : R) ^ finrank K A * (Nat.card K : R) ^ (finrank K A).choose 2
  induction B using WellFoundedLT.induction with
  | ind B ih =>
    by_cases hB : W ≤ B
    · -- the sum over all `A ≤ B` is `(1; q)_{dim B} = 0`
      have h₀ : ∑ A with A ≤ B, m A = 0 := by
        have hpos : 0 < finrank K B :=
          finrank_pos_iff.2 ((Submodule.nontrivial_iff_ne_bot).2 (ne_bot_of_le_ne_bot hW hB))
        rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ,
          sum_submodule_le_neg_pow_mul_pow_choose (R := R) (W := B) 1, qPochhammer_def]
        exact prod_eq_zero (mem_range.2 hpos) (by simp)
      -- group these `A` by `A + W ≤ B`; only `A + W = B` contributes, by induction
      have hmaps : ∀ A ∈ univ.filter (· ≤ B), A ⊔ W ∈ univ.filter (· ≤ B) := fun A hA ↦ by
        simpa [hB] using hA
      rw [← sum_fiberwise_of_maps_to hmaps, sum_eq_single_of_mem B (by simp)] at h₀
      · rw [← h₀, filter_filter]
        exact sum_congr (filter_congr fun A _ ↦ ⟨fun h ↦ ⟨h ▸ le_sup_left, h⟩, And.right⟩)
          fun _ _ ↦ rfl
      · intro B' hB' hne
        rw [filter_filter, ← ih B' ((mem_filter.1 hB').2.lt_of_ne hne)]
        exact sum_congr (filter_congr fun A _ ↦
          ⟨And.right, fun h ↦ ⟨(h ▸ le_sup_left).trans (mem_filter.1 hB').2, h⟩⟩) fun _ _ ↦ rfl
    · -- `A + W` contains `W`, so it is never `B`
      rw [filter_false_of_mem fun A _ (h : A ⊔ W = B) ↦ hB (h ▸ le_sup_right), sum_empty]

/-- **The weights `(-1) ^ dim A * q ^ (dim A).choose 2` cancel along `A ↦ A + W`** for `W ≠ 0`:
over a finite division ring `K` with `q = Nat.card K` elements, they sum to `0` on the fibres of
every map `v` on the subspaces of `V` for which `v A` depends only on `A ⊔ W`. -/
theorem fiberCancels_neg_one_pow_mul_pow_choose {X : Type*} (hW : W ≠ ⊥)
    {v : Submodule K V → X} (hv : v.FactorsThrough (· ⊔ W)) :
    FiberCancels (fun A : Submodule K V ↦
      (-1 : ℤ) ^ finrank K A * (Nat.card K : ℤ) ^ (finrank K A).choose 2) v := by
  classical
  refine FiberCancels.mono (fiberCancels_iff_sum_fiber_eq_zero.2 fun B ↦ ?_) hv
  convert sum_submodule_sup_eq_neg_one_pow_mul_pow_choose (R := ℤ) hW B

end TauCeti
