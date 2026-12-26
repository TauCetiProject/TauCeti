/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.GroupTheory.FreeAbelianGroup.FiberCancels
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Submodule

/-!
# Alternating sums over the subspaces with a given sum with a fixed subspace

Let `K` be a field, `q = Nat.card K`, `V` a `K`-vector space with finitely many subspaces and
`W ≠ 0` a subspace. For every subspace `B`, `∑ (-1) ^ dim A * q ^ (dim A).choose 2 = 0`, the sum
over the subspaces `A` with `A + W = B` (`TauCeti.sum_submodule_sup_eq_neg_one_pow_mul_pow_choose`).
This is Weisner's theorem (`IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero`) for the lattice of
subspaces, whose Möbius function is `μ(0, A) = (-1) ^ dim A * q ^ (dim A).choose 2`
(`Submodule.mu_bot_top`).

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
any vector space with finitely many subspaces over any field, and for coefficients in any ring.
-/

public section

open Finset Module IncidenceAlgebra

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype (Submodule K V)]
  {W : Submodule K V}

open scoped Classical in
/-- **The alternating sum over the subspaces `A` with `A + W = B` vanishes** for `W ≠ 0`: with
`q = Nat.card K`, `∑ (-1) ^ dim A * q ^ (dim A).choose 2 = 0`, the sum over the subspaces `A` of
`V` with `A ⊔ W = B`. This is Weisner's theorem for the lattice of subspaces. -/
theorem sum_submodule_sup_eq_neg_one_pow_mul_pow_choose {R : Type*} [Ring R] (hW : W ≠ ⊥)
    (B : Submodule K V) :
    ∑ A : Submodule K V with A ⊔ W = B,
      (-1 : R) ^ finrank K A * (Nat.card K : R) ^ (finrank K A).choose 2 = 0 := by
  let : LocallyFiniteOrder (Submodule K V) := .ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [← sum_filter_sup_eq_mu_eq_zero (𝕜 := R) (a := W) (c := ⊥) (d := B) (by simpa using hW)]
  -- `A ⊔ W = B` forces `A ≤ B`, and `μ(0, A)` is the weight of `A`
  refine sum_congr (ext fun A ↦ ?_) fun A _ ↦ ?_
  · simpa using fun h : A ⊔ W = B ↦ h ▸ le_sup_left
  · have : Finite (Submodule K A) :=
      Finite.of_injective _ (Submodule.MapSubtype.orderEmbedding A).injective
    let : LocallyFiniteOrder (Submodule K A) := .ofFiniteIcc fun _ _ ↦ Set.toFinite _
    rw [Submodule.mu_bot_eq_mu_bot_top, Submodule.mu_bot_top]

/-- **The weights `(-1) ^ dim A * q ^ (dim A).choose 2` cancel along `A ↦ A + W`** for `W ≠ 0`:
with `q = Nat.card K`, they sum to `0` on the fibres of every map `v` on the subspaces of `V` for
which `v A` depends only on `A ⊔ W`. -/
theorem fiberCancels_neg_one_pow_mul_pow_choose {X : Type*} (hW : W ≠ ⊥)
    {v : Submodule K V → X} (hv : v.FactorsThrough (· ⊔ W)) :
    FiberCancels (fun A : Submodule K V ↦
      (-1 : ℤ) ^ finrank K A * (Nat.card K : ℤ) ^ (finrank K A).choose 2) v := by
  classical
  refine FiberCancels.mono (fiberCancels_iff_sum_fiber_eq_zero.2 fun B ↦ ?_) hv
  convert sum_submodule_sup_eq_neg_one_pow_mul_pow_choose (R := ℤ) hW B

end TauCeti
