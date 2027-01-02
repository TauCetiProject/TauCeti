/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Orthogonal idempotents in the convolution algebra of a coalgebra

Let `C` be a coalgebra over a commutative ring `R`. The linear forms on `C` are an algebra under
convolution. This file shows that a family `(eᵢ)` of orthogonal idempotents of this algebra is
locally finite if `R` has finitely many minimal primes and a nilpotent nilradical, for example if
`R` is Noetherian or an integral domain: for each `c` in `C`, only finitely many of the values
`eᵢ(c)` are nonzero. No finiteness or flatness of `C` is needed.

## Main results

* `OrthogonalIdempotents.finite_setOfPred_apply_notMem_of_isPrime`: local finiteness modulo a prime
  ideal, over any commutative ring.
* `OrthogonalIdempotents.finite_setOfPred_apply_ne_zero_of_finite_minimalPrimes`: local finiteness
  over a ring with finitely many minimal primes and a nilpotent nilradical.
* `OrthogonalIdempotents.finite_setOfPred_apply_ne_zero`: the Noetherian case.
-/

public section

open Coalgebra WithConv

namespace OrthogonalIdempotents

variable {R C ι : Type*} [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {e : ι → WithConv (C →ₗ[R] R)}

private theorem sum_mul_eq_ite [DecidableEq ι] (he : OrthogonalIdempotents e) {c : C}
    {κ : Type*} (𝓡 : Coalgebra.Repr R c κ) (i j : ι) :
    ∑ k ∈ 𝓡.index, e i (𝓡.left k) * e j (𝓡.right k) = if i = j then e i c else 0 := by
  rw [← 𝓡.convMul_apply, he.mul_eq]
  split_ifs <;> simp

/-- Modulo a prime ideal, only finitely many of a family of orthogonal idempotents have a nonzero
value at `c`. -/
theorem finite_setOfPred_apply_notMem_of_isPrime (he : OrthogonalIdempotents e) (c : C)
    (p : Ideal R) [p.IsPrime] : {i | e i c ∉ p}.Finite := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary R c
  let π : R →+* p.ResidueField := algebraMap R p.ResidueField
  let v (i : {i | e i c ∉ p}) (k : 𝓡.index) : p.ResidueField := π (e i (𝓡.left k))
  let w (i : {i | e i c ∉ p}) : Module.Dual p.ResidueField (𝓡.index → p.ResidueField) :=
    Fintype.linearCombination p.ResidueField fun k : 𝓡.index ↦ π (e i (𝓡.right k))
  have hw (i j) : w i (v j) = π (if j.val = i.val then e j c else 0) := by
    simp only [w, v, Fintype.linearCombination_apply, smul_eq_mul,
      Finset.sum_coe_sort 𝓡.index fun k ↦ π (e j (𝓡.left k)) * π (e i (𝓡.right k)),
      ← he.sum_mul_eq_ite 𝓡, map_sum, map_mul]
  have hv : LinearIndependent p.ResidueField v :=
    .of_pairwise_dual_eq_zero_ne_zero v w
      (fun i j hij ↦ by simp [hw, Subtype.val_injective.ne hij.symm])
      fun i ↦ by
        have hi : e i c ∉ p := i.property
        simpa [hw, π] using hi
  have := hv.finite
  exact Set.toFinite _

/-- **Orthogonal idempotents in the convolution algebra are locally finite** if the ring has
finitely many minimal primes and a nilpotent nilradical. For instance, this holds for every
integral domain. -/
theorem finite_setOfPred_apply_ne_zero_of_finite_minimalPrimes (hfin : (minimalPrimes R).Finite)
    (hnil : IsNilpotent (nilradical R)) (he : OrthogonalIdempotents e) (c : C) :
    {i | e i c ≠ 0}.Finite := by
  classical
  have hrad (c : C) : {i | e i c ∉ nilradical R}.Finite := by
    refine (hfin.biUnion' (t := fun p _ ↦
      {i | e i c ∉ p}) fun p hp ↦ ?_).subset fun i hi ↦ ?_
    · have := hp.isPrime
      exact he.finite_setOfPred_apply_notMem_of_isPrime c p
    · by_contra h₀
      refine hi ?_
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h₀ ⊢
      rw [nilradical, Ideal.zero_eq_bot, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      exact fun {p} hp ↦ h₀ p hp
  have hpow (n : ℕ) : ∀ c : C, {i | e i c ∉ nilradical R ^ n}.Finite := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro c
      let 𝓡 := Coalgebra.Repr.arbitrary R c
      refine (𝓡.index.finite_toSet.biUnion fun k _ ↦
        (ih (𝓡.left k)).union (hrad (𝓡.right k))).subset fun i hi ↦ ?_
      by_contra h₀
      refine hi ?_
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
        not_not] at h₀ ⊢
      have h := he.sum_mul_eq_ite 𝓡 i i
      rw [ite_eq_left rfl] at h
      rw [← h, pow_succ]
      exact sum_mem fun k hk ↦ Ideal.mul_mem_mul (h₀ k hk).1 (h₀ k hk).2
  obtain ⟨n, hn⟩ := hnil
  simpa [hn] using hpow n c

/-- **Orthogonal idempotents in the convolution algebra are locally finite over a Noetherian
ring.** -/
theorem finite_setOfPred_apply_ne_zero [IsNoetherianRing R] (he : OrthogonalIdempotents e) (c : C) :
    {i | e i c ≠ 0}.Finite :=
  he.finite_setOfPred_apply_ne_zero_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing R) (IsNoetherianRing.isNilpotent_nilradical R) c

end OrthogonalIdempotents
