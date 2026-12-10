/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# Zeros of simple recurrences of order at most two

If a nonzero simple recurrence solution of order at most two vanishes at some index, its
closed form has two active terms. The other zeros occur precisely where the quotient of the
two roots has the same power. Thus the zero set is empty or a single residue class.
If the recurrence is nondegenerate, that class is a singleton.
-/

public section

open Finset Polynomial

namespace LinearRecurrence

variable {K : Type*} [Field K] {E : LinearRecurrence K} {u : ℕ → K}

/-- A nonzero solution of a simple recurrence of order at most two that vanishes somewhere
has exactly two active characteristic roots in its closed form. -/
private theorem exists_eq_mul_pow_add_mul_pow_of_order_le_two (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0) (hd : E.order ≤ 2)
    {c : ℕ} (hc : u c = 0) :
    ∃ x y a b : AlgebraicClosure K,
      x ∈ E.charPoly.rootSet (AlgebraicClosure K) ∧
      y ∈ E.charPoly.rootSet (AlgebraicClosure K) ∧ x ≠ y ∧
      x ≠ 0 ∧ y ≠ 0 ∧ a ≠ 0 ∧
      ∀ n : ℕ, algebraMap K (AlgebraicClosure K) (u n) = a * x ^ n + b * y ^ n := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let E' := E.map f
  have hpoly : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  have h0' : E'.charPoly.coeff 0 ≠ 0 := by simpa [hpoly] using h0
  have hnodup := nodup_roots (hpoly ▸ hsep.map (f := f))
  obtain ⟨a, -, heq⟩ := E'.exists_eq_sum_mul_pow (IsAlgClosed.splits _) hnodup (hu.map f)
  let s := E'.charPoly.roots.toFinset.filter fun x ↦ a x ≠ 0
  have hsum (n : ℕ) : f (u n) = ∑ x ∈ s, a x * x ^ n :=
    (heq n).trans (sum_filter_of_ne fun _ _ hx ↦ left_ne_zero_of_mul hx).symm
  have hroot {x : L} (hx : x ∈ s) : x ∈ E'.charPoly.roots :=
    Multiset.mem_toFinset.mp (mem_filter.mp hx).1
  have hne {x : L} (hx : x ∈ s) : x ≠ 0 :=
    ne_zero_of_dvd_ne_zero h0' (isRoot_of_mem_roots (hroot hx)).dvd_coeff_zero
  have hmem {x : L} (hx : x ∈ s) : x ∈ E.charPoly.rootSet L := by
    rw [rootSet_def, aroots_def, ← hpoly]
    exact mem_coe.mpr (Multiset.mem_toFinset.mpr (hroot hx))
  have hle : s.card ≤ 2 := calc
    s.card ≤ E'.charPoly.roots.toFinset.card := card_filter_le _ _
    _ ≤ E'.charPoly.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ = E.order := by rw [← E'.finrank_solSpace_eq_natDegree_charPoly, finrank_solSpace, map_order]
    _ ≤ 2 := hd
  have hsumc : ∑ x ∈ s, a x * x ^ c = 0 := by rw [← hsum, hc, map_zero]
  have hcard : s.card = 2 := by
    by_contra h
    obtain hzero | hone : s.card = 0 ∨ s.card = 1 := by omega
    · have hs := card_eq_zero.mp hzero
      exact hu0 (funext fun n ↦ f.injective (by simpa [hs] using hsum n))
    · obtain ⟨x, hs⟩ := card_eq_one.mp hone
      have hx : x ∈ s := by simp [hs]
      have ha : a x ≠ 0 := (mem_filter.mp hx).2
      exact (mul_ne_zero ha (pow_ne_zero _ (hne hx))) (by simpa [hs] using hsumc)
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.mp hcard
  have hx : x ∈ s := by simp [hs]
  have hy : y ∈ s := by simp [hs]
  refine ⟨x, y, a x, a y, hmem hx, hmem hy, hxy, hne hx, hne hy, (mem_filter.mp hx).2, ?_⟩
  intro n
  simpa [hs, hxy] using hsum n

/-- Once a zero is fixed, all other zeros occur at the same residue modulo the order of
the quotient of the two active roots. In the nondegenerate case the modulus is zero. -/
private theorem exists_eq_zero_iff_modEq_of_order_le_two (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0) (hd : E.order ≤ 2)
    {c : ℕ} (hc : u c = 0) :
    ∃ d : ℕ, (∀ n, u n = 0 ↔ n ≡ c [MOD d]) ∧ (E.IsNondegenerate → d = 0) := by
  obtain ⟨x, y, a, b, hrx, hry, hxy, hx, hy, ha, hsum⟩ :=
    exists_eq_mul_pow_add_mul_pow_of_order_le_two hu hu0 hsep h0 hd hc
  let q := Units.mk0 (x / y) (div_ne_zero hx hy)
  have hratio (n : ℕ) : u n = 0 ↔ (q : AlgebraicClosure K) ^ n = -b / a := by
    rw [← map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective, hsum]
    simp only [q, Units.val_mk0, div_pow, div_eq_div_iff (pow_ne_zero _ hy) ha,
      neg_mul, mul_comm (x ^ n) a, ← add_eq_zero_iff_eq_neg]
  refine ⟨orderOf q, fun n ↦ ?_, fun hnd ↦ orderOf_eq_zero_iff.mpr ?_⟩
  · rw [← pow_eq_pow_iff_modEq, ← Units.val_inj, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hratio, (hratio c).mp hc]
  · exact fun h ↦ hnd.not_isOfFinOrder_div hrx hry hxy (Units.isOfFinOrder_val.mpr h)

/-- For a recurrence of order at most two with separable characteristic polynomial and
nonzero constant term, the zero set of any solution is empty or a single residue class.
Modulus zero denotes a singleton. -/
theorem IsSolution.setOf_eq_zero_eq_empty_or_modEq_of_order_le_two (hu : E.IsSolution u)
    (hsep : E.charPoly.Separable) (h0 : E.charPoly.coeff 0 ≠ 0) (hd : E.order ≤ 2) :
    {n : ℕ | u n = 0} = ∅ ∨ ∃ c d : ℕ, {n : ℕ | u n = 0} = {n : ℕ | n ≡ c [MOD d]} := by
  by_cases hu0 : u = 0
  · subst u
    exact Or.inr ⟨0, 1, by ext n; simp [Nat.ModEq, Nat.mod_one]⟩
  rcases Set.eq_empty_or_nonempty {n : ℕ | u n = 0} with h | ⟨c, hc⟩
  · exact Or.inl h
  obtain ⟨d, h, -⟩ := exists_eq_zero_iff_modEq_of_order_le_two hu hu0 hsep h0 hd hc
  exact Or.inr ⟨c, d, Set.ext h⟩

/-- A nonzero solution of a nondegenerate recurrence of order at most two with separable
characteristic polynomial has at most one zero. -/
theorem IsNondegenerate.encard_setOf_eq_zero_le_one_of_order_le_two (hnd : E.IsNondegenerate)
    (hsep : E.charPoly.Separable) (hu : E.IsSolution u) (hu0 : u ≠ 0) (hd : E.order ≤ 2) :
    {n : ℕ | u n = 0}.encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun c n hc hn ↦ ?_
  obtain ⟨d, h, hd0⟩ :=
    exists_eq_zero_iff_modEq_of_order_le_two hu hu0 hsep hnd.coeff_zero_ne_zero hd hc
  have hmod := (h n).mp hn
  rw [hd0 hnd, Nat.modEq_zero_iff] at hmod
  exact hmod.symm

end LinearRecurrence
