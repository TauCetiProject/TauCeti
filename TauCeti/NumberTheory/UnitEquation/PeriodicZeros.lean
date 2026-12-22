/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.Separable

import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.GroupTheory.OrderOfElement.PowInjective
import TauCeti.NumberTheory.UnitEquation.SkolemMahlerLech

/-!
# Periodic zero sets of simple exponential sums

The zeros of a simple exponential sum over a characteristic-zero field form a finite set
together with finitely many residue classes of one positive modulus. The proof takes a common
multiple of the orders of the finite-order quotients of the bases. On each residue class,
grouping terms with the same powered base gives a nondegenerate sum or the zero sequence.
This also describes the natural-number zero sets of solutions of simple linear recurrences.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
* J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables which lie
  in a multiplicative group*, Ann. of Math. 155 (2002), 807–836, §1, discussion preceding
  Theorem 1.2.
-/

public section

open Finset

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] [CharZero K]

/-- Along an arithmetic progression, grouping terms with the same powered base gives either
an identically zero sum or a sum with finitely many zeros in the progression parameter. -/
private theorem zero_or_finite_on_progression (a : ι → K) (α : ι → Kˣ) {d : ℕ}
    (hd : ∀ n : ℕ, 0 < n → Set.InjOn (fun b : Kˣ ↦ b ^ n) (Set.range (α · ^ d))) (r : ℤ) :
    (∀ k : ℤ, ∑ i, a i * (α i : K) ^ (r + d * k) = 0) ∨
      {k : ℤ | ∑ i, a i * (α i : K) ^ (r + d * k) = 0}.Finite := by
  classical
  let β (i : ι) := α i ^ d
  let B := univ.image β
  let c (b : Kˣ) := ∑ i ∈ univ.filter (fun i ↦ β i = b), a i * (α i : K) ^ r
  have hB : (B : Set Kˣ) ⊆ Set.range β := coe_image_subset_range
  have hβ (n : ℕ) (hn : 0 < n) : Function.Injective fun b : B ↦ (b : Kˣ) ^ n :=
    fun b b' heq ↦ Subtype.ext (hd n hn (hB b.property) (hB b'.property) heq)
  have hsum (k : ℤ) :
      ∑ i, a i * (α i : K) ^ (r + d * k) = ∑ b : B, c b * ((b : Kˣ) : K) ^ k := by
    rw [sum_coe_sort B (fun b ↦ c b * (b : K) ^ k), ← sum_fiberwise_of_maps_to
      (fun i (_ : i ∈ (univ : Finset ι)) ↦ mem_image_of_mem β (mem_univ i))]
    -- The inner sum is over one fiber of the powered bases.
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [c, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have h : α i ^ d = b := by simpa only [β] using (mem_filter.mp hi).2
    simp only [zpow_add₀ (α i).ne_zero, zpow_mul, zpow_natCast, mul_assoc]
    rw [← Units.val_pow_eq_pow_val, h]
  by_cases hc : (fun b : B ↦ c b) = 0
  · refine Or.inl fun k ↦ ?_
    rw [hsum k]
    simp only [congrFun hc, Pi.zero_apply, zero_mul, sum_const_zero]
  · refine Or.inr ((finite_setOf_sum_mul_zpow_eq_zero hβ hc).subset fun k hk ↦ ?_)
    exact (hsum k).symm.trans hk

/-- The integer zero set of a simple exponential sum over a characteristic-zero field is the
union of a finite exceptional set and full residue classes of one positive modulus. The
exceptional zeros lie outside those classes. -/
theorem exists_finset_setOf_sum_mul_zpow_eq_zero_eq_union_biUnion_modEq (a : ι → K) (α : ι → Kˣ) :
    ∃ (d : ℕ) (S : Finset ℤ) (R : Finset (Fin d)), 0 < d ∧
      (∀ m ∈ S, ∀ r ∈ R, ¬ m ≡ (r : ℕ) [ZMOD d]) ∧
      {m : ℤ | ∑ i, a i * (α i : K) ^ m = 0} =
        (S : Set ℤ) ∪ ⋃ r ∈ R, {m : ℤ | m ≡ (r : ℕ) [ZMOD d]} := by
  classical
  obtain ⟨d, hd, hpow⟩ := exists_pos_injOn_pow_range_pow α
  let Z : Set ℤ := {m : ℤ | ∑ i, a i * (α i : K) ^ m = 0}
  let C (r : Fin d) : Set ℤ := {m | m ≡ (r : ℕ) [ZMOD d]}
  let R := univ.filter fun r ↦ C r ⊆ Z
  let S := Z \ (⋃ r ∈ R, C r)
  have hfinite (r : Fin d) (hr : r ∉ R) : (Z ∩ C r).Finite := by
    rcases zero_or_finite_on_progression a α hpow (r : ℕ) with h | h
    · exfalso
      apply hr
      refine mem_filter.mpr ⟨mem_univ r, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp (Int.ModEq.symm hm)
      exact h k
    · refine (h.image (fun k : ℤ ↦ (r : ℕ) + (d : ℤ) * k)).subset ?_
      rintro m ⟨hm, hmr⟩
      obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp (Int.ModEq.symm hmr)
      exact ⟨k, hm, rfl⟩
  have hS : S.Finite := by
    refine (Set.finite_iUnion fun r : {r : Fin d // r ∉ R} ↦ hfinite r r.property).subset ?_
    rintro m ⟨hm, hmR⟩
    have hnonneg := Int.emod_nonneg m (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos m (by exact_mod_cast hd : (0 : ℤ) < d)
    let r : Fin d := ⟨(m % d).toNat, by omega⟩
    have hrval : ((r : ℕ) : ℤ) = m % d := Int.toNat_of_nonneg hnonneg
    have hmr : m ∈ C r := by
      simpa only [C, Set.mem_ofPred_eq, hrval] using (Int.mod_modEq m d).symm
    exact Set.mem_iUnion.mpr ⟨⟨r, fun h ↦ hmR (Set.mem_biUnion h hmr)⟩, hm, hmr⟩
  refine ⟨d, hS.toFinset, R, hd, ?_, ?_⟩
  · intro m hm r hr hmr
    exact (hS.mem_toFinset.mp hm).2 (Set.mem_biUnion hr hmr)
  have hR : (⋃ r ∈ R, C r) ⊆ Z := Set.iUnion₂_subset fun r hr ↦ (mem_filter.mp hr).2
  rw [hS.coe_toFinset]
  exact (Set.sdiff_union_of_subset hR).symm

end TauCeti

namespace LinearRecurrence

/-- A solution of a recurrence with separable characteristic polynomial and nonzero constant
term has a zero set consisting of finitely many exceptional indices and full residue classes
of one positive modulus. -/
theorem IsSolution.exists_finset_setOf_eq_zero_eq_union_biUnion_modEq {K : Type*} [Field K]
    [CharZero K] {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0) :
    ∃ (d : ℕ) (S : Finset ℕ) (R : Finset (Fin d)), 0 < d ∧
      (∀ m ∈ S, ∀ r ∈ R, ¬ m ≡ (r : ℕ) [MOD d]) ∧
      {m : ℕ | u m = 0} = (S : Set ℕ) ∪ ⋃ r ∈ R, {m : ℕ | m ≡ (r : ℕ) [MOD d]} := by
  classical
  let L := AlgebraicClosure K
  obtain ⟨a, α, -, hsum⟩ := hu.exists_eq_sum_mul_zpow (L := L) (IsAlgClosed.splits _) hsep h0
  obtain ⟨d, S, R, hd, hdisj, hzero⟩ :=
    TauCeti.exists_finset_setOf_sum_mul_zpow_eq_zero_eq_union_biUnion_modEq a α
  let F := S.preimage ((↑) : ℕ → ℤ) (Nat.cast_injective (R := ℤ)).injOn
  have hF (m : ℕ) : m ∈ F ↔ (m : ℤ) ∈ S := mem_preimage
  refine ⟨d, F, R, hd, fun m hm r hr hmr ↦
    hdisj m ((hF m).mp hm) r hr (Int.natCast_modEq_iff.mpr hmr), ?_⟩
  ext m
  have hm := Set.ext_iff.mp hzero (m : ℤ)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Set.mem_iUnion,
    Int.natCast_modEq_iff, ← hsum m, map_eq_zero (algebraMap K L), hF] at hm ⊢
  exact hm

end LinearRecurrence
