/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import TauCeti.Algebra.Polynomial.ExtendedEuclid
import TauCeti.Algebra.Polynomial.FieldDivision

/-! # Entries of a Sturm sequence

Reading a missing second entry as zero recovers the second input uniformly,
including the singleton sequence with zero second input. Each entry after the second is the
negated remainder of its two predecessors, and from the second entry on the degrees strictly
decrease. These facts let results about one Euclidean step be propagated along the whole
sequence.

The Sturm sequence is the Euclidean remainder sequence with signs
(`Polynomial.IsXgcdLength.sturmSeq_eq`): if `ℓ` is the length of the Euclidean remainder sequence
`r₀ = f, r₁ = g, rᵢ₊₂ = rᵢ % rᵢ₊₁` (`Polynomial.IsXgcdLength f g ℓ`), then `sturmSeq f g` consists
of exactly the signed remainders `(-1) ^ ⌊i / 2⌋ rᵢ` at the indices `0 ≤ i ≤ ℓ`, so it stops
before the first zero remainder.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Mapping coefficients through a field homomorphism maps every entry of the signed
Euclidean remainder sequence, including when either input is zero. -/
@[simp]
theorem sturmSeq_map {L : Type*} [Field L] [DecidableEq L]
    (p q : K[X]) (f : K →+* L) :
    sturmSeq (p.map f) (q.map f) = (sturmSeq p q).map (Polynomial.map f) := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp
  | case2 p q hp ih =>
    rw [sturmSeq_cons (map_ne_zero hp), sturmSeq_cons hp, List.map_cons,
      ← Polynomial.map_neg, ← map_mod, ih]

/-- A nonzero-headed Sturm sequence has its second input as its second entry,
with zero representing the missing entry of a singleton sequence. -/
@[simp, grind =]
theorem getD_getElem?_sturmSeq {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (sturmSeq p q)[1]?.getD 0 = q := by
  rw [← List.head?_tail]
  rw [sturmSeq_cons hp, List.tail_cons]
  by_cases hq : q = 0
  · simp only [hq, sturmSeq_zero_left, List.head?_nil, Option.getD_none]
  · simp only [head?_sturmSeq hq, Option.getD_some]

/-- An entry at index zero of a Sturm sequence is its first input. -/
theorem eq_of_getElem?_zero_sturmSeq {p q a : K[X]}
    (ha : (sturmSeq p q)[0]? = some a) : a = p := by
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  simpa [sturmSeq_cons hp] using ha.symm

/-- An entry at index one of a Sturm sequence is its second input. -/
theorem eq_of_getElem?_one_sturmSeq {p q b : K[X]}
    (hb : (sturmSeq p q)[1]? = some b) : b = q := by
  have hp : p ≠ 0 := by rintro rfl; simp at hb
  have h := congrArg (fun o ↦ o.getD 0) hb
  simpa only [getD_getElem?_sturmSeq hp, Option.getD_some] using h.symm

/-- If a Sturm sequence has an entry at a successor index, it has a preceding entry. -/
theorem exists_getElem?_sturmSeq_of_succ {p q s : K[X]} {i : ℕ}
    (hs : (sturmSeq p q)[i + 1]? = some s) : ∃ a, (sturmSeq p q)[i]? = some a := by
  have hi := (List.getElem?_eq_some_iff.mp hs).1
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- Every entry of a Sturm sequence after the second is the negated remainder of its two
predecessors. -/
theorem eq_neg_mod_of_getElem?_sturmSeq {p q a b c : K[X]} {i : ℕ}
    (ha : (sturmSeq p q)[i]? = some a) (hb : (sturmSeq p q)[i + 1]? = some b)
    (hc : (sturmSeq p q)[i + 2]? = some c) : c = -a % b := by
  induction p, q using sturmSeq.induct generalizing i with
  | case1 q => simp at ha
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at ha hb hc
    rcases i with _ | i
    · have hq : q ≠ 0 := by
        rintro rfl
        simp at hb
      have hr : -p % q ≠ 0 := by
        rintro hr
        simp [sturmSeq_cons hq, hr] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      simp only [List.getElem?_cons_succ, sturmSeq_cons hq, List.getElem?_cons_zero,
        Option.some.injEq] at hb
      simp only [List.getElem?_cons_succ, sturmSeq_cons hq, sturmSeq_cons hr,
        List.getElem?_cons_zero, Option.some.injEq] at hc
      rw [← ha, ← hb, ← hc]
    · exact ih ha hb hc

/-- From the second entry on, the degrees of the entries of a Sturm sequence strictly
decrease. The first two entries are unconstrained. -/
theorem natDegree_lt_of_getElem?_sturmSeq {p q s t : K[X]} {i : ℕ}
    (hs : (sturmSeq p q)[i + 1]? = some s) (ht : (sturmSeq p q)[i + 2]? = some t) :
    t.natDegree < s.natDegree := by
  induction p, q using sturmSeq.induct generalizing i with
  | case1 q => simp at hs
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at hs ht
    rcases i with _ | i
    · have hq : q ≠ 0 := by
        rintro rfl
        simp at hs
      have hr : -p % q ≠ 0 := by
        rintro hr
        simp [sturmSeq_cons hq, hr] at ht
      simp only [List.getElem?_cons_succ, sturmSeq_cons hq, List.getElem?_cons_zero,
        Option.some.injEq] at hs
      simp only [List.getElem?_cons_succ, sturmSeq_cons hq, sturmSeq_cons hr,
        List.getElem?_cons_zero, Option.some.injEq] at ht
      rw [← hs, ← ht]
      exact natDegree_lt_natDegree hr (degree_mod_lt _ hq)
    · exact ih hs ht

/-- If the second input has degree at most that of the first, then so does every entry of the
Sturm sequence. -/
theorem natDegree_le_of_mem_sturmSeq {p q s : K[X]} (hs : s ∈ sturmSeq p q)
    (hq : q.natDegree ≤ p.natDegree) : s.natDegree ≤ p.natDegree := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp at hs
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact le_rfl
    · by_cases hq0 : q = 0
      · simp [hq0] at hs
      · exact (ih hs (natDegree_le_natDegree (degree_mod_lt _ hq0).le)).trans hq

/-! ### The Euclidean remainder sequence with signs -/

/-- The tail of the Sturm sequence from the signed remainders `±rᵢ, ±rᵢ₊₁` on, for `i ≤ ℓ`. -/
private theorem IsXgcdLength.sturmSeq_eq_map_range' {f g : K[X]} {ℓ : ℕ}
    (h : IsXgcdLength f g ℓ) (n i : ℕ) (hi : i + n = ℓ) :
    sturmSeq ((-1) ^ (i / 2) * xgcdRemainder f g i)
        ((-1) ^ ((i + 1) / 2) * xgcdRemainder f g (i + 1)) =
      (List.range' i (n + 1)).map fun k => (-1) ^ (k / 2) * xgcdRemainder f g k := by
  have hne (k : ℕ) (hk : k ≤ ℓ) : (-1) ^ (k / 2) * xgcdRemainder f g k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h.xgcdRemainder_ne_zero hk)
  induction n generalizing i with
  | zero =>
    obtain rfl : i = ℓ := hi
    rw [h.xgcdRemainder_succ_eq_zero, mul_zero]
    simp [hne i le_rfl]
  | succ n ih =>
    rw [sturmSeq_cons (hne i (by omega)), List.range'_succ, List.map_cons, ← ih (i + 1) (by omega)]
    congr 2
    -- The signs are constants; the sign at index `i + 2` is minus the sign at index `i`.
    have hC (k : ℕ) : (-1 : K[X]) ^ (k / 2) = C ((-1) ^ (k / 2)) := by simp
    have hsign : (i + 1 + 1) / 2 = i / 2 + 1 := by omega
    -- Remove the sign of the divisor, pull out the sign of the dividend, and recognise `rᵢ₊₂`.
    have hmod : -(C ((-1) ^ (i / 2)) * xgcdRemainder f g i) %
        (C ((-1) ^ ((i + 1) / 2)) * xgcdRemainder f g (i + 1)) =
        -(C ((-1) ^ (i / 2)) * xgcdRemainder f g (i + 2)) := by
      have hsign_ne : (-1 : K) ^ ((i + 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      simp only [neg_mod, mod_C_mul hsign_ne, C_mul_mod, xgcdRemainder_add_two]
    simp only [hC, hmod]
    simp only [hsign, pow_succ, mul_neg_one, map_neg, neg_mul]

/-- **Signed remainders.** If `ℓ` is the length of the Euclidean remainder sequence of `f` and
`g`, the Sturm sequence `sturmSeq f g` is the list of the signed remainders `(-1) ^ ⌊i / 2⌋ rᵢ` for
`0 ≤ i ≤ ℓ`, with the signs `+, +, -, -, +, +, …`. It ends at the last nonzero remainder `r_ℓ`. -/
theorem IsXgcdLength.sturmSeq_eq {f g : K[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    sturmSeq f g = (List.range (ℓ + 1)).map fun i => (-1) ^ (i / 2) * xgcdRemainder f g i := by
  simpa [List.range_eq_range'] using h.sturmSeq_eq_map_range' ℓ 0 (zero_add ℓ)

end Polynomial
