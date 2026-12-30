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

Reading missing entries as zero recovers the first input unconditionally, the second input
for a nonzero first input, and the negated remainder of each consecutive pair of entries
(including the vanishing final remainder that terminates the sequence). From the second entry
on, the degrees strictly decrease (`Polynomial.pairwise_natDegree_gt_tail_sturmSeq`), so every
tail entry has degree at most that of the second input and every entry has degree at most the
maximum of the two input degrees. These facts let results about one Euclidean step be
propagated along the whole sequence.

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

/-- Reading a missing zeroth entry as zero recovers the first input uniformly, including
the empty sequence. -/
@[simp, grind =]
theorem getD_getElem?_zero_sturmSeq (p q : K[X]) :
    (sturmSeq p q)[0]?.getD 0 = p := by
  by_cases hp : p = 0 <;> simp [← List.head?_eq_getElem?, hp]

/-- A nonzero-headed Sturm sequence has its second input as its second entry,
with zero representing the missing entry of a singleton sequence. -/
@[simp, grind =]
theorem getD_getElem?_one_sturmSeq {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (sturmSeq p q)[1]?.getD 0 = q := by
  rw [sturmSeq_cons hp, List.getElem?_cons_succ, getD_getElem?_zero_sturmSeq]

/-- An entry at index zero of a Sturm sequence is its first input. -/
theorem eq_of_getElem?_zero_sturmSeq {p q a : K[X]}
    (ha : (sturmSeq p q)[0]? = some a) : a = p := by
  simpa [ha] using getD_getElem?_zero_sturmSeq p q

/-- An entry at index one of a Sturm sequence is its second input. -/
theorem eq_of_getElem?_one_sturmSeq {p q b : K[X]}
    (hb : (sturmSeq p q)[1]? = some b) : b = q := by
  have hp : p ≠ 0 := by rintro rfl; simp at hb
  simpa [hb] using getD_getElem?_one_sturmSeq hp q

/-- Reading a missing entry as zero, every entry of a Sturm sequence after the second is the
negated remainder of its two predecessors, including the vanishing remainder that terminates
the sequence. -/
theorem getD_getElem?_add_two_sturmSeq {p q a b : K[X]} {i : ℕ}
    (ha : (sturmSeq p q)[i]? = some a) (hb : (sturmSeq p q)[i + 1]? = some b) :
    (sturmSeq p q)[i + 2]?.getD 0 = -a % b := by
  induction p, q using sturmSeq.induct generalizing i with
  | case1 q => simp at ha
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp] at ha hb ⊢
    rw [List.getElem?_cons_succ] at hb ⊢
    rcases i with _ | i
    · obtain rfl : p = a := by simpa using ha
      have hq : q ≠ 0 := by rintro rfl; simp at hb
      obtain rfl : q = b := by simpa [sturmSeq_cons hq] using hb
      exact getD_getElem?_one_sturmSeq hq (-p % q)
    · rw [List.getElem?_cons_succ] at ha
      exact ih ha hb

/-- Every entry of a Sturm sequence after the second is the negated remainder of its two
predecessors. -/
theorem eq_neg_mod_of_getElem?_sturmSeq {p q a b c : K[X]} {i : ℕ}
    (ha : (sturmSeq p q)[i]? = some a) (hb : (sturmSeq p q)[i + 1]? = some b)
    (hc : (sturmSeq p q)[i + 2]? = some c) : c = -a % b := by
  simpa [hc] using getD_getElem?_add_two_sturmSeq ha hb

/-- From the second entry on, the degrees of the entries of a Sturm sequence strictly
decrease. -/
theorem pairwise_natDegree_gt_tail_sturmSeq (p q : K[X]) :
    (sturmSeq p q).tail.Pairwise (fun s t ↦ t.natDegree < s.natDegree) := by
  rw [← List.pairwise_map (R := (· > ·))]
  refine List.IsChain.pairwise (List.isChain_iff_getElem.mpr fun i hi ↦ ?_)
  simp only [List.length_map, List.length_tail] at hi
  have hi2 : i + 2 < (sturmSeq p q).length := by omega
  have ha := List.getElem?_eq_getElem (by omega : i < (sturmSeq p q).length)
  have hs := List.getElem?_eq_getElem (by omega : i + 1 < (sturmSeq p q).length)
  have ht := List.getElem?_eq_getElem hi2
  have hs0 := ne_zero_of_mem_sturmSeq (List.getElem_mem (by omega : i + 1 < (sturmSeq p q).length))
  have ht0 := ne_zero_of_mem_sturmSeq (List.getElem_mem hi2)
  have hrec := eq_neg_mod_of_getElem?_sturmSeq ha hs ht
  simp only [List.getElem_map, List.getElem_tail, gt_iff_lt]
  rw [hrec] at ht0 ⊢
  exact natDegree_lt_natDegree ht0 (degree_mod_lt _ hs0)

/-- From the second entry on, the degrees of the entries of a Sturm sequence strictly
decrease. The first two entries are unconstrained. -/
theorem natDegree_lt_of_getElem?_sturmSeq {p q s t : K[X]} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j)
    (hs : (sturmSeq p q)[i]? = some s) (ht : (sturmSeq p q)[j]? = some t) :
    t.natDegree < s.natDegree := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  rw [← List.getElem?_tail] at hs ht
  obtain ⟨his, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hjt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  exact List.pairwise_iff_getElem.mp (pairwise_natDegree_gt_tail_sturmSeq p q)
    i j his hjt (by omega)

/-- Every entry of a Sturm sequence after the first has degree at most that of the second
input. -/
theorem natDegree_le_of_mem_tail_sturmSeq {p q s : K[X]} (hs : s ∈ (sturmSeq p q).tail) :
    s.natDegree ≤ q.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at hs
  have hq : q ≠ 0 := by rintro rfl; simp [hp] at hs
  have hpw := pairwise_natDegree_gt_tail_sturmSeq p q
  rw [sturmSeq_cons hp, List.tail_cons, sturmSeq_cons hq] at hs hpw
  rcases List.mem_cons.mp hs with rfl | hs
  · exact le_rfl
  · exact ((List.pairwise_cons.mp hpw).1 s hs).le

/-- Every entry of a Sturm sequence has degree at most the maximum of the degrees of its
two inputs. -/
theorem natDegree_le_max_of_mem_sturmSeq {p q s : K[X]} (hs : s ∈ sturmSeq p q) :
    s.natDegree ≤ max p.natDegree q.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at hs
  rw [sturmSeq_cons hp, List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact le_max_left _ _
  · exact (natDegree_le_of_mem_tail_sturmSeq (by rwa [sturmSeq_cons hp])).trans (le_max_right _ _)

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
    have hsign_ne : (-1 : K) ^ ((i + 1) / 2) ≠ 0 := by simp
    -- Remove the sign of the divisor, pull out the sign of the dividend, and recognise `rᵢ₊₂`.
    simp only [hC, neg_mod, mod_C_mul hsign_ne, C_mul_mod, xgcdRemainder_add_two,
      hsign, pow_succ, mul_neg_one, neg_mul]

/-- **Signed remainders.** If `ℓ` is the length of the Euclidean remainder sequence of `f` and
`g`, the Sturm sequence `sturmSeq f g` is the list of the signed remainders `(-1) ^ ⌊i / 2⌋ rᵢ` for
`0 ≤ i ≤ ℓ`, with the signs `+, +, -, -, +, +, …`. It ends at the last nonzero remainder `r_ℓ`. -/
theorem IsXgcdLength.sturmSeq_eq {f g : K[X]} {ℓ : ℕ} (h : IsXgcdLength f g ℓ) :
    sturmSeq f g = (List.range (ℓ + 1)).map fun i => (-1) ^ (i / 2) * xgcdRemainder f g i := by
  simpa [List.range_eq_range'] using h.sturmSeq_eq_map_range' ℓ 0 (zero_add ℓ)

end Polynomial
