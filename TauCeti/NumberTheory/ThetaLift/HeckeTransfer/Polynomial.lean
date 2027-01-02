/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Inverse.Smul

/-!
# Hecke transfers from an identity of Hecke polynomials

Let `R` be a commutative ring, `Θ x : V → V'` be `R`-linear maps indexed by `x`, and `T i`, `T' i`
`R`-linear operators on `V` and `V'`, where `V'` is also a torsion-free module over an infinite
integral domain `K` with `Algebra R K` (for instance a vector space over an infinite field), whose
scalars are compatible with those of `R` (`IsScalarTower R K V'`). Let `s, q ∈ R`. Suppose that one
polynomial `Q` over `R` with a unit constant coefficient satisfies,
for all `x`, all `φ ∈ V` and all `U ∈ K`, the identity in `V'`
`∑_{i ≤ n'} ((-U) ^ i q ^ (i choose 2)) • T' i (Θ x φ) =
  Q(U) • ∑_{i ≤ n} ((-(s U)) ^ i q ^ (i choose 2)) • Θ x (T i φ)`,
where the scalars in `K` act on `V'`; `Θ x` and `T i` need not be `K`-linear. This is the identity
of Hecke polynomials `P_{T'}(U) ∘ Θ x = Q(U) • Θ x ∘ P_T(s U)` with `Θ x` moved inside `P_T`.
Dividing by `Q` in power series over `R` and reading the coefficient of `U ^ i` gives, for every
`i ≤ n`, coefficients `c k ∈ R` independent of `x` with
`∑_{k ≤ i} c k • T' k ∘ Θ x = (s ^ i q ^ (i choose 2)) • Θ x ∘ T i`.

For `s = (p ^ h) ^ (t + 1)` and `q = (p ^ h) ^ 2` this is the triangular single-step transfer taken
as the hypothesis `hL` of `TauCeti.exists_sum_heckeTransfer_eq_pow_smul`, with coefficients in the
same ring `R`.

## Main results

* `TauCeti.exists_sum_heckeTransfer_of_heckePoly_eq`: the transfer at index `i ≤ n`.
* `TauCeti.forall_exists_sum_heckeTransfer_of_heckePoly_eq`: for a chain of maps `L j x`, the
  hypothesis `hL` of `TauCeti.exists_sum_heckeTransfer_eq_pow_smul`.

## References

The argument follows `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul` in
`grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), where `Θ x` are theta lifts, `T i`, `T' i` Hecke
operators at a split prime and the identity of Hecke polynomials is proved for them. Here that
identity is a hypothesis on arbitrary linear maps and operators.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [CommRing K] [IsDomain K] [Infinite K] [Algebra R K]

/-- **A Hecke transfer from an identity of Hecke polynomials.** Let `Θ x : V → V'` be `R`-linear
maps and `T i`, `T' i` operators on `V` and `V'`, where `V'` is also a torsion-free module over an
infinite integral domain `K` with `Algebra R K` and `IsScalarTower R K V'`. Suppose that one
polynomial `Q` over `R` with a unit constant coefficient `u` satisfies, for all `x`, `φ` and
`U ∈ K`,
`∑_{i ≤ n'} ((-U) ^ i q ^ (i choose 2)) • T' i (Θ x φ) =
  Q(U) • ∑_{i ≤ n} ((-(s U)) ^ i q ^ (i choose 2)) • Θ x (T i φ)`.
Then for `i ≤ n` there are coefficients `c k ∈ R`, independent of `x`, with
`∑_{k ≤ i} c k • T' k ∘ Θ x = (s ^ i q ^ (i choose 2)) • Θ x ∘ T i`. -/
theorem exists_sum_heckeTransfer_of_heckePoly_eq {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] [Module K V'] [Module.IsTorsionFree K V'] [IsScalarTower R K V']
    {n n' i : ℕ}
    {s q : R} (Θ : ι → V →ₗ[R] V') (T : ℕ → Module.End R V) (T' : ℕ → Module.End R V')
    {Q : R[X]} {u : Rˣ} (hQ : Q.coeff 0 = u)
    (hpoly : ∀ x φ (U : K), ∑ k ∈ range (n' + 1),
        ((-U) ^ k * algebraMap R K (q ^ k.choose 2)) • T' k (Θ x φ) =
      Q.aeval U • ∑ k ∈ range (n + 1),
        ((-(algebraMap R K s * U)) ^ k * algebraMap R K (q ^ k.choose 2)) • Θ x (T k φ))
    (hi : i ≤ n) :
    ∃ c : Fin (i + 1) → R, ∀ x,
      (∑ k, c k • (T' k).comp (Θ x)) = (s ^ i * q ^ i.choose 2) • (Θ x).comp (T i) := by
  -- `β k` is the coefficient of `X ^ i` in `Q⁻¹ X ^ k`; it vanishes for `k > i`.
  let β (k : ℕ) : R := PowerSeries.coeff i (PowerSeries.invOfUnit (Q : R⟦X⟧) u * PowerSeries.X ^ k)
  have hβ (k : ℕ) (hk : i < k) : β k = 0 := by
    simp [β, PowerSeries.coeff_mul_X_pow', hk.not_ge]
  let c (k : ℕ) : R := if k ≤ n' then (-1) ^ i * (β k * ((-1) ^ k * q ^ k.choose 2)) else 0
  refine ⟨fun k ↦ c k, fun x ↦ LinearMap.ext fun φ ↦ ?_⟩
  -- Dividing `hpoly` by `Q` gives `∑_{k ≤ n'} β k (-1) ^ k q ^ (k choose 2) • T' k (Θ x φ)`
  -- `= (-s) ^ i q ^ (i choose 2) • Θ x (T i φ)`.
  have hcoeff := sum_coeff_invOfUnit_smul_eq (K := K) (r := i)
    (a := fun k ↦ algebraMap R K ((-s) ^ k * q ^ k.choose 2) • Θ x (T k φ))
    (b := fun k ↦ algebraMap R K ((-1) ^ k * q ^ k.choose 2) • T' k (Θ x φ)) hQ
    (mem_range_succ_iff.2 hi) fun U ↦ by
      refine ((sum_congr rfl fun k _ ↦ ?_).trans (hpoly x φ U)).trans
        (congrArg _ (sum_congr rfl fun k _ ↦ ?_)) <;>
      · rw [smul_smul]
        congr 1
        simp only [map_mul, map_pow, map_neg, map_one]
        ring
  simp only [algebraMap_smul, smul_smul] at hcoeff
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Fin.sum_univ_eq_sum_range (fun k ↦ c k • T' k (Θ x φ))]
  -- Both sides are sums over `k ≤ min i n'`, since `c k = 0` for `k > n'` and `β k = 0` for
  -- `k > i`.
  have key : ∑ k ∈ range (i + 1), c k • T' k (Θ x φ) =
      ∑ k ∈ range (n' + 1), ((-1) ^ i : R) • (β k * ((-1) ^ k * q ^ k.choose 2)) • T' k (Θ x φ) :=
    sum_congr_of_eq_on_inter (fun k _ hk ↦ by simp_all [c]) (fun k _ hk ↦ by
      rw [hβ k (by simp only [mem_range, not_lt] at hk; omega)]
      simp) fun k _ hk ↦ by simp_all [c, smul_smul]
  rw [key, ← smul_sum, hcoeff, smul_smul, neg_pow s]
  congr 1
  have h1 : ((-1 : R) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  linear_combination (s ^ i * q ^ i.choose 2) * h1

/-- **The single-step transfers of a chain from identities of Hecke polynomials.** Let
`L j x : V j → V (j + 1)` be `R`-linear maps and `T j i` operators on `V j`, with `r ≤ n j`.
Suppose that for each `j < N` one polynomial `Q j` over `R` with a unit constant coefficient
`u j` satisfies the identity of `TauCeti.exists_sum_heckeTransfer_of_heckePoly_eq` for `Θ = L j`,
`s = (p ^ h) ^ (t + 1)` and `q = (p ^ h) ^ 2`. Then the hypothesis `hL` of
`TauCeti.exists_sum_heckeTransfer_eq_pow_smul` holds over `R`. -/
theorem forall_exists_sum_heckeTransfer_of_heckePoly_eq {V : ℕ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)] [∀ j, Module K (V (j + 1))]
    [∀ j, Module.IsTorsionFree K (V (j + 1))] [∀ j, IsScalarTower R K (V (j + 1))]
    {N h r t : ℕ} (p : R) (n : ℕ → ℕ)
    (L : ∀ j, ι → V j →ₗ[R] V (j + 1)) (T : ∀ j, ℕ → Module.End R (V j)) (Q : ℕ → R[X])
    {u : ℕ → Rˣ} (hQ : ∀ j < N, (Q j).coeff 0 = u j) (hr : ∀ j < N, r ≤ n j)
    (hpoly : ∀ j < N, ∀ x φ (U : K), ∑ k ∈ range (n (j + 1) + 1),
        ((-U) ^ k * algebraMap R K (((p ^ h) ^ 2) ^ k.choose 2)) • T (j + 1) k (L j x φ) =
      (Q j).aeval U • ∑ k ∈ range (n j + 1), ((-(algebraMap R K ((p ^ h) ^ (t + 1)) * U)) ^ k *
        algebraMap R K (((p ^ h) ^ 2) ^ k.choose 2)) • L j x (T j k φ)) :
    ∀ j < N, ∀ i ≤ r, ∃ c : Fin (i + 1) → R, ∀ x,
      (∑ k, c k • (T (j + 1) k).comp (L j x)) =
        ((p ^ h) ^ ((t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2) • (L j x).comp (T j i) := by
  intro j hj i hi
  rw [pow_mul (p ^ h) (t + 1) i]
  exact exists_sum_heckeTransfer_of_heckePoly_eq (L j) (T j) (T (j + 1)) (hQ j hj) (hpoly j hj)
    (hi.trans (hr j hj))

end TauCeti
