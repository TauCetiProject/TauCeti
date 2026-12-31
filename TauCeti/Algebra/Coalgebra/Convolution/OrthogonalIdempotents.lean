/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Orthogonal idempotents in the convolution algebra of a coalgebra

Let `C` be a coalgebra over a commutative ring `R`. The linear forms on `C` are an algebra under
convolution. This file shows that, over a Noetherian ring `R`, a family `(eᵢ)` of orthogonal
idempotents of this algebra is locally finite: for each `c` in `C`, only finitely many of the values
`eᵢ(c)` are nonzero. No finiteness or flatness of `C` is needed.
-/

public section

open Coalgebra WithConv

namespace OrthogonalIdempotents

variable {R C ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  {e : ι → WithConv (C →ₗ[R] R)}

private theorem sum_mul_eq_ite [DecidableEq ι] (he : OrthogonalIdempotents e) {c : C}
    {κ : Type*} (𝓡 : Coalgebra.Repr R c κ) (i j : ι) :
    ∑ k ∈ 𝓡.index, e i (𝓡.left k) * e j (𝓡.right k) = if i = j then e i c else 0 := by
  rw [← 𝓡.convMul_apply, he.mul_eq]
  split_ifs <;> rfl

/-- Modulo a prime ideal, only finitely many of the idempotents have a nonzero value at `c`. -/
private theorem finite_setOf_apply_notMem_of_isPrime (he : OrthogonalIdempotents e) (c : C)
    (p : Ideal R) [p.IsPrime] : {i | e i c ∉ p}.Finite := by
  classical
  let 𝓡 := Coalgebra.Repr.arbitrary R c
  let π : R →+* p.ResidueField := algebraMap R p.ResidueField
  let v (i : {i | e i c ∉ p}) (k : 𝓡.index) : p.ResidueField := π (e i (𝓡.left k))
  let w (i : {i | e i c ∉ p}) : Module.Dual p.ResidueField (𝓡.index → p.ResidueField) :=
    (π (e i c))⁻¹ • Fintype.linearCombination p.ResidueField fun k : 𝓡.index ↦ π (e i (𝓡.right k))
  have hw (i j) : w i (v j) = if j = i then 1 else 0 := by
    have h := congrArg π (he.sum_mul_eq_ite 𝓡 j i)
    have hi : π (e i c) ≠ 0 := by
      have hi : e i c ∉ p := i.property
      simpa [π] using hi
    simp only [map_sum, map_mul] at h
    simp only [w, v, LinearMap.smul_apply, Fintype.linearCombination_apply, smul_eq_mul,
      Finset.sum_coe_sort 𝓡.index fun k ↦ π (e j (𝓡.left k)) * π (e i (𝓡.right k)), h,
      Subtype.ext_iff]
    split_ifs with hij
    · rw [hij, inv_mul_cancel₀ hi]
    · rw [map_zero, mul_zero]
  have hv : LinearIndependent p.ResidueField v :=
    .of_pairwise_dual_eq_zero_one v w (fun i j hij ↦ by simp [hw, hij.symm]) fun i ↦ by simp [hw]
  have := hv.finite
  exact Set.toFinite _

/-- **Orthogonal idempotents in the convolution algebra are locally finite over a Noetherian
ring.** -/
theorem finite_setOf_apply_ne_zero [IsNoetherianRing R] (he : OrthogonalIdempotents e) (c : C) :
    {i | e i c ≠ 0}.Finite := by
  classical
  have hrad (c : C) : {i | e i c ∉ nilradical R}.Finite := by
    refine ((minimalPrimes.finite_of_isNoetherianRing R).biUnion' (t := fun p _ ↦
      {i | e i c ∉ p}) fun p hp ↦ ?_).subset fun i hi ↦ ?_
    · have := hp.isPrime
      exact he.finite_setOf_apply_notMem_of_isPrime c p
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
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical R
  simpa [hn] using hpow n c

end OrthogonalIdempotents
