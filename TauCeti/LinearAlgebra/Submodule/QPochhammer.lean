/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank

/-!
# The q-binomial theorem over the subspaces of a finite vector space

Let `K` be a division ring, let `q = Nat.card K`, and let `V` be a `K`-vector space with finitely
many subspaces. Grouping the subspaces `U : Submodule K V` by dimension
(`TauCeti.sum_submodule_apply_finrank_eq_sum_mul`) and applying Cauchy's `q`-binomial theorem
`TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial` gives, over every commutative semiring `R`,
`∑ U : Submodule K V, q ^ (dim U).choose 2 * z ^ dim U = ∏ i < dim V, (1 + q ^ i * z)`
(`TauCeti.sum_submodule_pow_choose_mul_pow`).

Over any commutative ring `R`, specializing `z = -x` expresses the alternating sum over subspaces
as the finite `q`-Pochhammer product `TauCeti.qPochhammer x q (Module.finrank K V)`
(`TauCeti.sum_submodule_neg_pow_mul_pow_choose`). Transporting along the order isomorphism
`Submodule.mapIic W` yields the corresponding identities summed over the subspaces
`U ≤ W` of any subspace `W` with finitely many submodules
(`TauCeti.sum_submodule_le_pow_choose_mul_pow` and
`TauCeti.sum_submodule_le_neg_pow_mul_pow_choose`).

## Main results

* `TauCeti.sum_submodule_pow_choose_mul_pow`: the `q`-binomial identity summed over all subspaces
  of `V`, over any commutative semiring `R`.
* `TauCeti.sum_submodule_neg_pow_mul_pow_choose`: the alternating `q`-Pochhammer form over any
  commutative ring `R`.
* `TauCeti.sum_submodule_le_pow_choose_mul_pow` and
  `TauCeti.sum_submodule_le_neg_pow_mul_pow_choose`: the corresponding sums over
  `{U : Submodule K V // U ≤ W}` for any submodule `W` with finitely many submodules.

## Provenance

Adapted and generalized (from `ℂ`, `[Field k]`, and `n → k` to arbitrary `[CommSemiring R]` /
`[CommRing R]`, `[DivisionRing K]`, and arbitrary vector spaces `V` or submodules `W`
with finitely many submodules, using `TauCeti.sum_submodule_apply_finrank_eq_sum_mul` and
Cauchy's `q`-binomial theorem) from `New.q_binomial_submodule` in
`grh/src/Lib/General/Combinatorics.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **The `q`-binomial theorem over subspaces.** For a vector space `V` with finitely many subspaces
over a division ring `K`, with `q = Nat.card K`, and any element `z` of a commutative semiring `R`,
`∑ U : Submodule K V, q ^ (dim U).choose 2 * z ^ dim U = ∏ i < dim V, (1 + q ^ i * z)`. -/
theorem sum_submodule_pow_choose_mul_pow {R : Type*} [CommSemiring R]
    [Fintype (Submodule K V)] (z : R) :
    ∑ U : Submodule K V,
        (Nat.card K : R) ^ (finrank K U).choose 2 * z ^ finrank K U =
      ∏ i ∈ range (finrank K V), (1 + (Nat.card K : R) ^ i * z) := by
  rw [sum_submodule_apply_finrank_eq_sum_mul fun k ↦ (Nat.card K : R) ^ k.choose 2 * z ^ k,
    prod_one_add_pow_mul_eq_sum_gaussianBinomial]
  exact sum_congr rfl fun k _ ↦ by ring

/-- **The `q`-Pochhammer identity over subspaces.** For a vector space `V` with finitely many
subspaces over a division ring `K`, with `q = Nat.card K`, and any element `x` of a commutative
ring `R`,
`∑ U : Submodule K V, (-x) ^ dim U * q ^ (dim U).choose 2 = qPochhammer x q (dim V)`. -/
theorem sum_submodule_neg_pow_mul_pow_choose {R : Type*} [CommRing R]
    [Fintype (Submodule K V)] (x : R) :
    ∑ U : Submodule K V,
        (-x) ^ finrank K U * (Nat.card K : R) ^ (finrank K U).choose 2 =
      qPochhammer x (Nat.card K : R) (finrank K V) := by
  have h := sum_submodule_pow_choose_mul_pow (K := K) (V := V) (-x)
  rw [qPochhammer_def]
  refine (sum_congr rfl fun U _ ↦ mul_comm _ _).trans (h.trans (prod_congr rfl fun i _ ↦ ?_))
  ring

/-- Submodule-bounded version of `TauCeti.sum_submodule_pow_choose_mul_pow` for any submodule
`W : Submodule K V` with finitely many submodules (without requiring the ambient space `V` to be
finite). -/
theorem sum_submodule_le_pow_choose_mul_pow {R : Type*} [CommSemiring R] {W : Submodule K V}
    [Fintype {U : Submodule K V // U ≤ W}] (z : R) :
    ∑ U : {U : Submodule K V // U ≤ W},
        (Nat.card K : R) ^ (finrank K U.val).choose 2 * z ^ finrank K U.val =
      ∏ i ∈ range (finrank K W), (1 + (Nat.card K : R) ^ i * z) := by
  let e : Submodule K W ≃ {U : Submodule K V // U ≤ W} :=
    (Submodule.mapIic W).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_Iic)
  have : Fintype (Submodule K W) := Fintype.ofEquiv _ e.symm
  rw [← sum_submodule_pow_choose_mul_pow (K := K) (V := W) z]
  refine (Fintype.sum_equiv e _ _ fun U ↦ ?_).symm
  have hval : (e U).val = U.map W.subtype := by
    simp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv, Equiv.subtypeEquivRight_apply_coe,
      Submodule.coe_mapIic_apply]
  rw [hval, Submodule.finrank_map_subtype_eq]

/-- Submodule-bounded `q`-Pochhammer identity: for any submodule `W : Submodule K V` with finitely
many submodules over a division ring `K`, with `q = Nat.card K`, and `x` in a commutative
ring `R`,
`∑ U : {U : Submodule K V // U ≤ W}, (-x) ^ dim U * q ^ (dim U).choose 2 = qPochhammer x q (dim W)`.
-/
theorem sum_submodule_le_neg_pow_mul_pow_choose {R : Type*} [CommRing R] {W : Submodule K V}
    [Fintype {U : Submodule K V // U ≤ W}] (x : R) :
    ∑ U : {U : Submodule K V // U ≤ W},
        (-x) ^ finrank K U.val * (Nat.card K : R) ^ (finrank K U.val).choose 2 =
      qPochhammer x (Nat.card K : R) (finrank K W) := by
  have h := sum_submodule_le_pow_choose_mul_pow (K := K) (V := V) (W := W) (-x)
  rw [qPochhammer_def]
  refine (sum_congr rfl fun U _ ↦ mul_comm _ _).trans (h.trans (prod_congr rfl fun i _ ↦ ?_))
  ring

end TauCeti
