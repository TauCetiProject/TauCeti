/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Dimensions of products of modules

Mathlib's `Module.finrank_prod` and `Module.finrank_pi_fintype` compute the `finrank` of binary
and finite dependent products of finite free modules. This file records six results:

* For the square `M × M` of a free module over a semiring with the strong rank condition, no
  finiteness is needed: if `M` is not finite then neither is `M × M`, and both dimensions are `0`
  by convention (`Module.finrank_prod_self`).
* A free module of positive dimension is finite, so the dimensions of factors of dimensions
  `m + 1` and `n + 1` add without a separate finiteness hypothesis
  (`Module.finrank_prod_eq_succ`). The sum is written `d + 1` together with a proof of
  `(m + 1) + (n + 1) = d + 1`, the form used for products of local orientations.
* Dimensions cancel: a finite module `M` isomorphic to `M × M'` forces `finrank M' = 0`
  (`LinearEquiv.finrank_eq_zero_of_self_prod`).
* Without freeness, rank is still additive on products over any ring with the rank-nullity
  property, for instance any commutative domain: the first projection `M × N → M` is onto with
  kernel `N` (`Module.rank_prod_of_hasRankNullity`). For modules of finite rank this gives the same
  formula for `finrank` (`Module.finrank_prod_of_hasRankNullity`).
* Over a ring satisfying rank--nullity (`HasRankNullity`), the `finrank` of a finite dependent
  product of modules of finite rank (`Module.rank R (M i) < Cardinal.aleph0`) is the sum of
  their `finrank`s (`Module.finrank_pi_fintype_of_hasRankNullity`), covering
  non-finitely-generated modules of finite rank (such as `ℚ` over `ℤ`) as well as finitely
  generated modules with torsion (such as finite abelian groups).
* For a finite-dimensional vector space `V` over a field `K`, the space `V × V^* × K`, the linear
  model of the one-jet space of `V`, has dimension `2 * finrank K V + 1`
  (`Module.finrank_prod_dual_prod_self`).
-/

public section

universe u v w

namespace Module

section Free

variable (R M : Type*) [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [Module.Free R M]

/-- The dimension of `M × M` is twice that of `M`, whether or not `M` is finite. -/
theorem finrank_prod_self : finrank R (M × M) = 2 * finrank R M := by
  by_cases hM : Module.Finite R M
  · rw [Module.finrank_prod, two_mul]
  · have : ¬ Module.Finite R (M × M) := fun h =>
      hM (Module.Finite.of_surjective (LinearMap.fst R M M) Prod.fst_surjective)
    rw [finrank_of_not_finite hM, finrank_of_not_finite this, mul_zero]

variable {R M} {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module.Free R M'] {m n d : ℕ}

/-- If `M` and `M'` have dimensions `m + 1` and `n + 1`, where `(m + 1) + (n + 1) = d + 1`, then
`M × M'` has dimension `d + 1`. Both factors are finite because their dimensions are positive. -/
theorem finrank_prod_eq_succ (hM : finrank R M = m + 1) (hM' : finrank R M' = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) : finrank R (M × M') = d + 1 := by
  have := finite_of_finrank_eq_succ hM
  have := finite_of_finrank_eq_succ hM'
  rw [Module.finrank_prod, hM, hM', hd]

/-- If a finite module `M` is isomorphic to `M × M'`, then `M'` has dimension `0`. -/
theorem _root_.LinearEquiv.finrank_eq_zero_of_self_prod [Module.Finite R M] (e : M ≃ₗ[R] M × M') :
    finrank R M' = 0 := by
  have : Module.Finite R M' :=
    .of_surjective ((LinearMap.snd R M M').comp e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have h := e.finrank_eq
  rw [Module.finrank_prod] at h
  omega

end Free

section RankNullity

variable {R : Type*} [Ring R] (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [HasRankNullity.{u} R]

/-- Over a ring with the rank-nullity property, rank is additive on products: the first
projection `M × N → M` is onto with kernel `N`. No freeness or finiteness is needed. -/
theorem rank_prod_of_hasRankNullity :
    Module.rank R (M × N) = Module.rank R M + Module.rank R N := by
  rw [← (LinearMap.fst R M N).rank_range_add_rank_ker, LinearMap.range_eq_top.2 Prod.fst_surjective,
    rank_top, LinearMap.ker_fst, rank_range_of_injective _ LinearMap.inr_injective]

variable {M N} in
/-- Over a ring with the rank-nullity property, `finrank` is additive on products of modules of
finite rank. -/
theorem finrank_prod_of_hasRankNullity (hM : Module.rank R M < Cardinal.aleph0)
    (hN : Module.rank R N < Cardinal.aleph0) :
    finrank R (M × N) = finrank R M + finrank R N := by
  simp only [finrank, rank_prod_of_hasRankNullity, Cardinal.toNat_add hM hN]

end RankNullity

section HasRankNullity

/-- Over a ring satisfying rank--nullity, a finite dependent product of modules of finite rank
(`Module.rank R (M i) < Cardinal.aleph0`) has finite rank (without assuming freeness, finite
generation, or the strong rank condition). -/
theorem rank_pi_fintype_lt_aleph0_of_hasRankNullity {R : Type u} {ι : Type w} [Finite ι]
    {M : ι → Type v} [Ring R] [HasRankNullity.{v} R]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.rank R (M i) < Cardinal.aleph0) :
    Module.rank R (∀ i, M i) < Cardinal.aleph0 := by
  suffices hfin : ∀ (n : ℕ) (N : Fin n → Type v) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      (∀ i, Module.rank R (N i) < Cardinal.aleph0) →
      Module.rank R (∀ i, N i) < Cardinal.aleph0 by
    let _ := Fintype.ofFinite ι
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    suffices Cardinal.lift.{v} (Module.rank R (∀ i, M i)) < Cardinal.lift.{v} Cardinal.aleph0 from
      Cardinal.lift_lt.1 this
    rw [(LinearEquiv.piCongrLeft R M e).symm.lift_rank_eq, Cardinal.lift_aleph0]
    have h := Cardinal.lift_lt.{v, max v w}.2
      (hfin (Fintype.card ι) (fun j ↦ M (e j)) fun j ↦ hM (e j))
    rwa [Cardinal.lift_aleph0] at h
  intro n
  induction n with
  | zero =>
    intro N _ _ _
    simp [Cardinal.aleph0_pos]
  | succ n ih =>
    intro N _ _ hN
    rw [(Fin.consLinearEquiv R N).symm.rank_eq, rank_prod_of_hasRankNullity]
    exact Cardinal.add_lt_aleph0 (hN 0) (ih (fun i ↦ N i.succ) fun i ↦ hN i.succ)

/-- Over a ring satisfying rank--nullity, the `finrank` of a finite dependent product of modules
of finite rank (`Module.rank R (M i) < Cardinal.aleph0`) is the sum of their `finrank`s (without
assuming freeness, finite generation, or the strong rank condition). The index type `ι` may lie
in any universe `w`; only `HasRankNullity.{v} R` is required in the universe `v` of the modules
`M i`. -/
theorem finrank_pi_fintype_of_hasRankNullity {R : Type u} {ι : Type w} [Fintype ι]
    {M : ι → Type v} [Ring R] [HasRankNullity.{v} R]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.rank R (M i) < Cardinal.aleph0) :
    finrank R (∀ i, M i) = ∑ i, finrank R (M i) := by
  suffices hfin : ∀ (n : ℕ) (N : Fin n → Type v) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      (∀ i, Module.rank R (N i) < Cardinal.aleph0) →
      finrank R (∀ i, N i) = ∑ i, finrank R (N i) by
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    rw [(LinearEquiv.piCongrLeft R M e).symm.finrank_eq,
      hfin (Fintype.card ι) (fun j ↦ M (e j)) fun j ↦ hM (e j)]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  intro n
  induction n with
  | zero =>
    intro N _ _ _
    simp [finrank_zero_of_subsingleton]
  | succ n ih =>
    intro N _ _ hN
    have hrank := rank_pi_fintype_lt_aleph0_of_hasRankNullity (fun i : Fin n ↦ hN i.succ)
    rw [(Fin.consLinearEquiv R N).symm.finrank_eq,
      finrank_prod_of_hasRankNullity (hN 0) hrank, ih (fun i ↦ N i.succ) fun i ↦ hN i.succ,
      Fin.sum_univ_succ]

end HasRankNullity

/-- The dimension of `V × V^* × K` is `2 * finrank K V + 1` for a finite-dimensional vector space
`V` over a field `K`. -/
theorem finrank_prod_dual_prod_self (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] : finrank K (V × Dual K V × K) = 2 * finrank K V + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq, finrank_self]
  omega

end Module
