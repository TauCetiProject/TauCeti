/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.NumberTheory.UnitEquation.SkolemMahlerLech

/-!
# Periodic zero sets of simple exponential sums

The zeros of a simple exponential sum over a characteristic-zero field form a finite set
together with finitely many residue classes of one positive modulus. One can take a common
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

variable {K ι : Type*} [Field K]

/-- After raising the bases to a common multiple of the orders of their torsion quotients,
distinct powered bases stay distinct under every further positive power. -/
private theorem exists_pow_separating [Finite ι] (α : ι → Kˣ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j : ι, ∀ n : ℕ, 0 < n →
      (α i ^ d) ^ n = (α j ^ d) ^ n → α i ^ d = α j ^ d := by
  classical
  let _ := Fintype.ofFinite ι
  let orders (p : ι × ι) := max 1 (orderOf (α p.1 / α p.2))
  let d := univ.lcm orders
  have hd : 0 < d := Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun p _ ↦ by
    exact Nat.ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨d, hd, fun i j n hn heq ↦ ?_⟩
  have hpow : (α i / α j) ^ (d * n) = 1 := by
    rw [pow_mul, div_pow, div_pow, heq, div_self']
  have horder : 0 < orderOf (α i / α j) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨d * n, mul_pos hd hn, hpow⟩).orderOf_pos
  have hdvd : orderOf (α i / α j) ∣ d := by
    simpa only [orders, max_eq_right (Nat.one_le_iff_ne_zero.mpr horder.ne')] using
      (Finset.dvd_lcm (f := orders) (mem_univ (i, j)))
  have h := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rwa [div_pow, div_eq_one] at h

variable [Fintype ι] [CharZero K]

/-- Along an arithmetic progression, grouping terms with the same powered base gives either
an identically zero sum or a sum with finitely many zeros in the progression parameter. -/
private theorem zero_or_finite_on_progression (a : ι → K) (α : ι → Kˣ) {d : ℕ}
    (hd : ∀ i j : ι, ∀ n : ℕ, 0 < n →
      (α i ^ d) ^ n = (α j ^ d) ^ n → α i ^ d = α j ^ d) (r : ℤ) :
    (∀ k : ℤ, ∑ i, a i * (α i : K) ^ (r + d * k) = 0) ∨
      {k : ℤ | ∑ i, a i * (α i : K) ^ (r + d * k) = 0}.Finite := by
  classical
  let β (i : ι) := α i ^ d
  let B := univ.image β
  let c (b : Kˣ) := ∑ i ∈ univ.filter (fun i ↦ β i = b), a i * (α i : K) ^ r
  have hβ (n : ℕ) (hn : 0 < n) : Function.Injective fun b : B ↦ (b : Kˣ) ^ n := by
    intro b b' heq
    obtain ⟨i, -, hi⟩ := mem_image.mp b.property
    obtain ⟨j, -, hj⟩ := mem_image.mp b'.property
    have hij : (β i) ^ n = (β j) ^ n := by simpa only [hi, hj] using heq
    exact Subtype.ext (hi.symm.trans ((hd i j n hn hij).trans hj))
  have hsum (k : ℤ) :
      ∑ i, a i * (α i : K) ^ (r + d * k) = ∑ b : B, c b * ((b : Kˣ) : K) ^ k := by
    rw [sum_coe_sort B (fun b ↦ c b * (b : K) ^ k), ← sum_fiberwise_of_maps_to
      (fun i (_ : i ∈ (univ : Finset ι)) ↦ mem_image_of_mem β (mem_univ i))]
    -- The inner sum is over one fiber of the powered bases.
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have h : α i ^ d = b := (mem_filter.mp hi).2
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
exceptional zeros lie outside those classes. The modulus can be taken as the least common
multiple of the orders of all finite-order quotients of the bases. -/
theorem exists_finset_setOf_sum_mul_zpow_eq_zero_eq_union_modEq (a : ι → K) (α : ι → Kˣ) :
    ∃ (d : ℕ) (S : Finset ℤ) (R : Finset (Fin d)), 0 < d ∧
      (∀ m ∈ S, ∀ r ∈ R, ¬ m ≡ (r : ℕ) [ZMOD d]) ∧
      {m : ℤ | ∑ i, a i * (α i : K) ^ m = 0} =
        (S : Set ℤ) ∪ ⋃ r ∈ R, {m : ℤ | m ≡ (r : ℕ) [ZMOD d]} := by
  classical
  obtain ⟨d, hd, hpow⟩ := exists_pow_separating α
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

open Polynomial

/-- A solution of a recurrence with separable characteristic polynomial and nonzero constant
term has a zero set consisting of finitely many exceptional indices and full residue classes
of one positive modulus. -/
theorem IsSolution.exists_finset_setOf_eq_zero_eq_union_modEq {K : Type*} [Field K] [CharZero K]
    {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u) (hsep : E.charPoly.Separable)
    (h0 : E.charPoly.coeff 0 ≠ 0) :
    ∃ (d : ℕ) (S : Finset ℕ) (R : Finset (Fin d)), 0 < d ∧
      (∀ m ∈ S, ∀ r ∈ R, ¬ m ≡ (r : ℕ) [MOD d]) ∧
      {m : ℕ | u m = 0} = (S : Set ℕ) ∪ ⋃ r ∈ R, {m : ℕ | m ≡ (r : ℕ) [MOD d]} := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let E' := E.map f
  have hc : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  obtain ⟨a, -, heq⟩ := E'.exists_eq_sum_mul_pow (IsAlgClosed.splits _)
    (nodup_roots (hc ▸ hsep.map (f := f))) (hu.map f)
  have h0' : E'.charPoly.coeff 0 ≠ 0 := by rw [hc, coeff_map]; exact (map_ne_zero f).mpr h0
  let B := E'.charPoly.roots.toFinset
  let α (b : B) : Lˣ := Units.mk0 b <| ne_zero_of_dvd_ne_zero h0'
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp b.property)).dvd_coeff_zero
  obtain ⟨d, S, R, hd, hdisj, hzero⟩ :=
    TauCeti.exists_finset_setOf_sum_mul_zpow_eq_zero_eq_union_modEq
      (fun b : B ↦ a b) α
  let F := S.preimage Int.ofNat Int.ofNat_injective.injOn
  have hF (m : ℕ) : m ∈ F ↔ (m : ℤ) ∈ S := mem_preimage
  refine ⟨d, F, R, hd, fun m hm r hr hmr ↦
    hdisj m ((hF m).mp hm) r hr (Int.natCast_modEq_iff.mpr hmr), ?_⟩
  ext m
  have hs : f (u m) = ∑ b : B, a b * (α b : L) ^ (m : ℤ) := by
    calc
      _ = ∑ b ∈ B, a b * b ^ m := heq m
      _ = ∑ b : B, a b * (b : L) ^ m := (sum_coe_sort B (fun b ↦ a b * b ^ m)).symm
      _ = _ := by simp only [α, Units.val_mk0, zpow_natCast]
  have hm := Set.ext_iff.mp hzero (m : ℤ)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Set.mem_iUnion,
    Int.natCast_modEq_iff, ← hs, map_eq_zero f, hF] at hm ⊢
  exact hm

end LinearRecurrence
