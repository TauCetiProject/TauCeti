/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Submodule.CardFinrank

/-!
# The q-binomial theorem over the subspaces of a finite vector space

Let `K` be a finite division ring with `q = Nat.card K` elements and `V` a `K`-vector space with
finitely many subspaces. Grouping the subspaces `U : Submodule K V` by dimension
`d = Module.finrank K U`, counting the `d`-dimensional subspaces by the Gaussian binomial
coefficient `TauCeti.card_submodule_finrank_eq_gaussianBinomial`, and applying Cauchy's `q`-binomial
theorem `TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial` gives, over every commutative
semiring `R`,
`∑ U : Submodule K V, q ^ (dim U).choose 2 * z ^ dim U = ∏ i < dim V, (1 + q ^ i * z)`
(`TauCeti.sum_submodule_pow_choose_mul_pow`).

Over any commutative ring `R`, specializing `z = -x` expresses the alternating sum over subspaces
as the finite `q`-Pochhammer product `TauCeti.qPochhammer x q (Module.finrank K V)`
(`TauCeti.sum_submodule_neg_pow_mul_pow_choose`). Transporting along the order isomorphism
`Submodule.MapSubtype.orderIso W` yields the corresponding identities summed over the subspaces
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
`[CommRing R]`, `[DivisionRing K] [Finite K]`, and arbitrary vector spaces `V` or submodules `W`
with finitely many submodules, using `TauCeti.card_submodule_finrank_eq_gaussianBinomial` and
Cauchy's `q`-binomial theorem) from `New.q_binomial_submodule` in
`grh/src/Lib/General/Combinatorics.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

private theorem finite_of_finite_submodule [Finite (Submodule K V)] : Finite V := by
  have hfin : (Set.univ : Set V).Finite := by
    refine (Set.finite_iUnion (f := fun U : Set.range (fun v : V ↦ Submodule.span K {v}) ↦
        (U.val : Set V)) fun U ↦ ?_).subset fun v _ ↦
      Set.mem_iUnion.2 ⟨⟨Submodule.span K {v}, v, rfl⟩, Submodule.subset_span (Set.mem_singleton v)⟩
    rcases U.property with ⟨v, hv⟩
    rw [← hv]
    exact (Set.finite_range fun c : K ↦ c • v).subset fun x hx ↦
      Submodule.mem_span_singleton.1 hx
  exact Set.finite_univ_iff.1 hfin

/-- **The `q`-binomial theorem over subspaces.** For a vector space `V` with finitely many subspaces
over a finite division ring `K` with `q = Nat.card K` elements and any element `z` of a commutative
semiring `R`,
`∑ U : Submodule K V, q ^ (dim U).choose 2 * z ^ dim U = ∏ i < dim V, (1 + q ^ i * z)`. -/
theorem sum_submodule_pow_choose_mul_pow {R : Type*} [CommSemiring R]
    [Fintype (Submodule K V)] (z : R) :
    ∑ U : Submodule K V,
        (Nat.card K : R) ^ (finrank K U).choose 2 * z ^ finrank K U =
      ∏ i ∈ range (finrank K V), (1 + (Nat.card K : R) ^ i * z) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Finite V := finite_of_finite_submodule (K := K)
  have hmaps : ∀ U ∈ (univ : Finset (Submodule K V)), finrank K U ∈ range (finrank K V + 1) :=
    fun U _ ↦ mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_le U))
  rw [← sum_fiberwise_of_maps_to hmaps,
    prod_one_add_pow_mul_eq_sum_gaussianBinomial (Nat.card K : R) z (finrank K V)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hsum :
      ∑ U ∈ univ.filter (fun U : Submodule K V ↦ finrank K U = k),
          ((Nat.card K : R) ^ (finrank K U).choose 2 * z ^ finrank K U) =
        #(univ.filter (fun U : Submodule K V ↦ finrank K U = k)) •
          ((Nat.card K : R) ^ k.choose 2 * z ^ k) := by
    rw [← sum_const]
    exact sum_congr rfl fun U hU ↦ by rw [(mem_filter.1 hU).2]
  have hcard :
      (#(univ.filter (fun U : Submodule K V ↦ finrank K U = k)) : R) =
        gaussianBinomial (Nat.card K : R) (finrank K V) k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_submodule_finrank_eq_gaussianBinomial k, ← Nat.card_eq_fintype_card]
    simpa only [eq_natCast] using
      map_gaussianBinomial (Nat.castRingHom R) (Nat.card K) (finrank K V) k
  rw [hsum, nsmul_eq_mul, hcard]
  ring

/-- **The `q`-Pochhammer identity over subspaces.** For a vector space `V` with finitely many
subspaces over a finite division ring `K` with `q = Nat.card K` elements and any element `x` of a
commutative ring `R`,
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
  have : Fintype (Submodule K W) := Fintype.ofEquiv _ (Submodule.MapSubtype.orderIso W).symm.toEquiv
  rw [← sum_submodule_pow_choose_mul_pow (K := K) (V := W) z]
  refine (Fintype.sum_equiv (Submodule.MapSubtype.orderIso W).toEquiv _ _ fun U ↦ ?_).symm
  have hrank : finrank K (U.map W.subtype) = finrank K U :=
    (Submodule.equivMapOfInjective W.subtype W.injective_subtype U).finrank_eq.symm
  rw [show ((Submodule.MapSubtype.orderIso W).toEquiv U).val = U.map W.subtype from rfl, hrank]

/-- Submodule-bounded `q`-Pochhammer identity: for any submodule `W : Submodule K V` with finitely
many submodules over a finite division ring `K` with `q = Nat.card K` elements and `x` in a
commutative ring `R`,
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
