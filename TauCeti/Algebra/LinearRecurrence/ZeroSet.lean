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
# Zeros of linear recurrences of order at most two

Suppose the characteristic polynomial has nonzero constant term. If it is separable, a nonzero
solution with a zero has two active roots by `LinearRecurrence.exists_eq_sum_mul_pow`. Its zeros
are determined by the order of the quotient of the roots. For a double root, an affine function
times a geometric sequence matches the first two terms and solves the recurrence by
`LinearRecurrence.isSolution_eval_mul_pow`. In this case the modulus is the characteristic of
the coefficient field. Modulus zero denotes a singleton.

The simple case is the two-term recurrence-to-unit-equation reduction of J.-H. Evertse,
H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative
group*, Ann. of Math. 155 (2002), 807–836, §5.
-/

public section

open Finset Polynomial

namespace LinearRecurrence

variable {K : Type*} [Field K] {E : LinearRecurrence K} {u : ℕ → K}

/-- If a nonzero sum over at most two nonzero characteristic roots has a zero, both coefficients
are active. Its zeros form a residue class, with modulus zero when the recurrence is
nondegenerate. -/
private theorem exists_eq_zero_iff_modEq_of_sum_mul_pow (hu0 : u ≠ 0) {c : ℕ} (hc : u c = 0)
    {s : Finset (AlgebraicClosure K)} {a : AlgebraicClosure K → AlgebraicClosure K}
    (hcard : s.card ≤ 2) (hroot : ∀ x ∈ s, x ∈ E.charPoly.rootSet (AlgebraicClosure K))
    (hne : ∀ x ∈ s, x ≠ 0)
    (hsum : ∀ n : ℕ, algebraMap K (AlgebraicClosure K) (u n) = ∑ x ∈ s, a x * x ^ n) :
    ∃ d : ℕ, (∀ n, u n = 0 ↔ n ≡ c [MOD d]) ∧ (E.IsNondegenerate → d = 0) := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  let t := s.filter fun x ↦ a x ≠ 0
  have hsum' (n : ℕ) : f (u n) = ∑ x ∈ t, a x * x ^ n :=
    (hsum n).trans (sum_filter_of_ne fun _ _ hx ↦ left_ne_zero_of_mul hx).symm
  have ht : t.card = 2 := by
    have hle : t.card ≤ 2 := (card_filter_le _ _).trans hcard
    by_contra h
    obtain hzero | hone : t.card = 0 ∨ t.card = 1 := by omega
    · have ht0 := card_eq_zero.mp hzero
      exact hu0 (funext fun n ↦ f.injective (by simpa [ht0] using hsum' n))
    · obtain ⟨x, htx⟩ := card_eq_one.mp hone
      have hx : x ∈ t := by simp [htx]
      obtain ⟨hxs, ha⟩ := mem_filter.mp hx
      exact mul_ne_zero ha (pow_ne_zero _ (hne x hxs)) (by
        simpa [hc, htx] using (hsum' c).symm)
  obtain ⟨x, y, hxy, htxy⟩ := card_eq_two.mp ht
  have hx : x ∈ t := by simp [htxy]
  have hy : y ∈ t := by simp [htxy]
  obtain ⟨hxs, ha⟩ := mem_filter.mp hx
  have hys := (mem_filter.mp hy).1
  let X := Units.mk0 x (hne x hxs)
  let Y := Units.mk0 y (hne y hys)
  have hsum'' (n : ℕ) : f (u n) = a x * (X : AlgebraicClosure K) ^ (n : ℤ) +
      a y * (Y : AlgebraicClosure K) ^ (n : ℤ) := by
    simpa [htxy, hxy, X, Y] using hsum' n
  refine ⟨orderOf (X / Y), fun n ↦ ?_, fun hnd ↦ orderOf_eq_zero_iff.mpr ?_⟩
  · rw [← Int.natCast_modEq_iff, ← TauCeti.mul_zpow_add_mul_zpow_eq_zero_iff_modEq ha
      (by rw [← hsum'', hc, map_zero] :
        a x * (X : AlgebraicClosure K) ^ (c : ℤ) + a y * (Y : AlgebraicClosure K) ^ (c : ℤ) = 0),
      ← hsum'', map_eq_zero f]
  · exact fun h ↦ hnd.not_isOfFinOrder_div (hroot x hxs) (hroot y hys) hxy
      (by simpa [X, Y, Units.val_div_eq_div_val] using Units.isOfFinOrder_val.mpr h)

/-- At a nonzero double root the affine times geometric solution is determined by its first two
terms. For a nonzero such solution with a zero, its zeros have the same image in the field. -/
private theorem eq_zero_iff_cast_eq_of_double_root {L : Type*} [Field L]
    {F : LinearRecurrence L} {v : ℕ → L} (hv : F.IsSolution v) (hv0 : v ≠ 0)
    (hd : F.order ≤ 2) {x : L} (hx : x ≠ 0) (hm : 2 ≤ F.charPoly.rootMultiplicity x)
    {c : ℕ} (hc : v c = 0) (n : ℕ) : v n = 0 ↔ (n : L) = c := by
  let a := v 1 / x - v 0
  let p := C a * X + C (v 0)
  have hp : p.degree < (2 : ℕ) := degree_linear_lt
  have hsol := F.isSolution_eval_mul_pow (θ := x) (p := p)
    (hp.trans_le (WithBot.coe_le_coe.mpr hm))
  have hform : v = fun m : ℕ ↦ p.eval (m : L) * x ^ m := by
    apply (F.eq_iff_eqOn_range_order _ _ hv hsol).mpr
    intro m hm'
    have hm2 : m = 0 ∨ m = 1 := by
      have := Finset.mem_range.mp hm'
      omega
    rcases hm2 with rfl | rfl
    · simp [p]
    · simp [p, a, div_mul_cancel₀ _ hx]
  have hzero (m : ℕ) : v m = 0 ↔ a * (m : L) = -v 0 := by
    rw [congrFun hform m, mul_eq_zero, or_iff_left (pow_ne_zero _ hx)]
    simp [p, add_eq_zero_iff_eq_neg]
  have hca := (hzero c).mp hc
  have ha : a ≠ 0 := by
    intro ha
    exact hv0 (funext fun m ↦ (hzero m).mpr (by simpa only [ha, zero_mul] using hca))
  rw [hzero, ← hca, mul_right_inj' ha]

/-- For a nonzero solution with a known zero, compute the modulus from the simple or double
roots. Nondegeneracy forces modulus zero for simple roots or in characteristic zero. -/
private theorem exists_eq_zero_iff_modEq_of_order_le_two (hu : E.IsSolution u) (hu0 : u ≠ 0)
    (h0 : E.charPoly.coeff 0 ≠ 0) (hd : E.order ≤ 2) {c : ℕ} (hc : u c = 0) :
    ∃ d : ℕ, (∀ n, u n = 0 ↔ n ≡ c [MOD d]) ∧
      (E.IsNondegenerate → E.charPoly.Separable ∨ CharZero K → d = 0) := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let E' := E.map f
  have hpoly : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  have h0' : E'.charPoly.coeff 0 ≠ 0 := by simpa [hpoly] using h0
  let r := E'.charPoly.roots
  have hcard : r.card ≤ 2 := by
    calc
      r.card ≤ E'.charPoly.natDegree := card_roots' _
      _ = E.order := by
        rw [natDegree_eq_of_degree_eq_some E'.charPoly_degree_eq_order, E.map_order]
      _ ≤ 2 := hd
  have hne {x : L} (hx : x ∈ r) : x ≠ 0 :=
    ne_zero_of_dvd_ne_zero h0' (isRoot_of_mem_roots hx).dvd_coeff_zero
  by_cases hnodup : r.Nodup
  · obtain ⟨a, -, hsum⟩ := E'.exists_eq_sum_mul_pow (IsAlgClosed.splits _) hnodup (hu.map f)
    obtain ⟨d, hz, hd0⟩ := exists_eq_zero_iff_modEq_of_sum_mul_pow (a := a) hu0 hc
      ((Multiset.toFinset_card_le _).trans hcard) (E := E) (fun x hx ↦ by
        rw [E.charPoly_monic.mem_rootSet, ← eval_map_algebraMap, ← hpoly]
        exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
      (fun _ hx ↦ hne (Multiset.mem_toFinset.mp hx)) hsum
    exact ⟨d, hz, fun hnd _ ↦ hd0 hnd⟩
  · rw [Multiset.nodup_iff_count_le_one] at hnodup
    push Not at hnodup
    obtain ⟨x, hx⟩ := hnodup
    have hv0 : (fun m ↦ f (u m)) ≠ 0 := fun h ↦ hu0
      (funext fun m ↦ f.injective (by simpa using congrFun h m))
    have hxr := Multiset.count_pos.mp (show 0 < r.count x by omega)
    have hm : 2 ≤ E'.charPoly.rootMultiplicity x := by
      rw [← count_roots]
      exact hx
    have hz := eq_zero_iff_cast_eq_of_double_root (hu.map f) hv0 (by simpa [E'] using hd)
      (hne hxr) hm (by simp [hc] : f (u c) = 0)
    refine ⟨ringChar L, fun n ↦ ?_, fun _ h ↦ ?_⟩
    · have := ringChar.charP (AlgebraicClosure K)
      exact (map_eq_zero f).symm.trans ((hz n).trans
        (CharP.cast_eq_iff_mod_eq (AlgebraicClosure K) (ringChar (AlgebraicClosure K))))
    · rcases h with hsep | hchar
      · have hs : r.Nodup := nodup_roots (hpoly ▸ hsep.map (f := f))
        exact (not_le_of_gt hx (Multiset.nodup_iff_count_le_one.mp hs x)).elim
      · have := hchar
        exact ringChar.eq_zero (R := AlgebraicClosure K)

/-- For a recurrence of order at most two with nonzero characteristic constant term, the zero set
of any solution is empty or a single residue class. Modulus zero denotes a singleton. -/
theorem IsSolution.setOf_eq_zero_eq_empty_or_modEq_of_order_le_two (hu : E.IsSolution u)
    (h0 : E.charPoly.coeff 0 ≠ 0) (hd : E.order ≤ 2) :
    {n : ℕ | u n = 0} = ∅ ∨ ∃ c d : ℕ, {n : ℕ | u n = 0} = {n : ℕ | n ≡ c [MOD d]} := by
  by_cases hu0 : u = 0
  · subst u
    exact Or.inr ⟨0, 1, by ext n; simp [Nat.ModEq, Nat.mod_one]⟩
  rcases Set.eq_empty_or_nonempty {n : ℕ | u n = 0} with h | ⟨c, hc⟩
  · exact Or.inl h
  obtain ⟨d, h, -⟩ := exists_eq_zero_iff_modEq_of_order_le_two hu hu0 h0 hd hc
  exact Or.inr ⟨c, d, Set.ext h⟩

/-- A nonzero solution of a nondegenerate recurrence of order at most two has at most one zero
if the characteristic polynomial is separable or the coefficient field has characteristic zero. -/
theorem IsNondegenerate.encard_setOf_eq_zero_le_one_of_order_le_two (hnd : E.IsNondegenerate)
    (h : E.charPoly.Separable ∨ CharZero K) (hu : E.IsSolution u) (hu0 : u ≠ 0) (hd : E.order ≤ 2) :
    {n : ℕ | u n = 0}.encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun c n hc hn ↦ ?_
  obtain ⟨d, hz, hd0⟩ :=
    exists_eq_zero_iff_modEq_of_order_le_two hu hu0 hnd.coeff_zero_ne_zero hd hc
  have hmod := (hz n).mp hn
  rw [hd0 hnd h, Nat.modEq_zero_iff] at hmod
  exact hmod.symm

end LinearRecurrence
