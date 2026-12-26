/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.MeanInequalities.OneLeProd

/-!
# The trace of a real-rooted integer polynomial

Let `h` be a monic integer polynomial of degree `n` whose roots are all real. The sum of its roots,
with multiplicity, is the integer `-h.nextCoeff`. If every root is less than `m + 1`, for an integer
`m`, then the sum is at most `n * m`, although the individual roots may well exceed `m`: the numbers
`m + 1 - x`, for `x` a root, are positive with product the nonzero integer `h(m + 1)`, so their
product is at least `1`, and by the inequality of arithmetic and geometric means their sum is at
least `n`. Equality holds only for `h = (X - m) ^ n`. The mirror statement bounds the sum of the
roots from below when every root is greater than `m - 1`; for `m = 1` it says that a totally
positive algebraic integer of degree `n` has trace at least `n`.

## Main results

* `Polynomial.Monic.neg_nextCoeff_le_natDegree_mul`,
  `Polynomial.Monic.neg_nextCoeff_eq_natDegree_mul_iff_of_lt`: the upper bound for the trace and its
  equality case.
* `Polynomial.Monic.natDegree_mul_le_neg_nextCoeff`,
  `Polynomial.Monic.neg_nextCoeff_eq_natDegree_mul_iff_of_gt`: the lower bound for the trace and its
  equality case.

## References

* J.-P. Serre, *Lectures on N_X(p)*, Research Notes in Mathematics 11, CRC Press, 2012,
  Theorem 4.10 and its proof, p. 46.
-/

public section

namespace Polynomial.Monic

variable {h : ℤ[X]} {m : ℤ}

/-- The sum of the roots of a monic integer polynomial that splits over `ℝ`. -/
private theorem sum_aroots (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits) :
    (h.aroots ℝ).sum = -(h.nextCoeff : ℝ) := by
  have := hs.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _)
  rw [nextCoeff_map (algebraMap ℤ ℝ).injective_int, algebraMap_int_eq, eq_intCast] at this
  rw [aroots_def, algebraMap_int_eq, this, neg_neg]

/-- The distances from an integer `k` to the roots of `h` have product at least `1`, unless `k` is
itself a root. -/
private theorem one_le_prod_abs_sub (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits) (k : ℤ)
    (hk : (k : ℝ) ∉ h.aroots ℝ) : 1 ≤ ((h.aroots ℝ).map fun x : ℝ ↦ |(k : ℝ) - x|).prod := by
  have hprod : ((h.eval k : ℤ) : ℝ) = ((h.aroots ℝ).map fun x ↦ (k : ℝ) - x).prod := by
    rw [← hs.aeval_eq_prod_aroots_of_monic hm, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq,
      eval_intCast_map, eq_intCast, Int.cast_id]
  have h0 : h.eval k ≠ 0 := fun h0 ↦ hk <| mem_aroots.2 ⟨hm.ne_zero, by
    rw [hs.aeval_eq_prod_aroots_of_monic hm, ← hprod, h0, Int.cast_zero]⟩
  have habs := map_multiset_prod (absHom : ℝ →*₀ ℝ) ((h.aroots ℝ).map fun x ↦ (k : ℝ) - x)
  rw [Multiset.map_map, ← hprod] at habs
  exact (by exact_mod_cast Int.one_le_abs h0 : (1 : ℝ) ≤ |((h.eval k : ℤ) : ℝ)|).trans_eq habs

/-- If every root of `h` is `m`, then `h = (X - m) ^ n`. -/
private theorem eq_X_sub_C_pow (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (H : ∀ x ∈ h.aroots ℝ, x = m) : h = (X - C m) ^ h.natDegree := by
  apply map_injective (algebraMap ℤ ℝ) (algebraMap ℤ ℝ).injective_int
  conv_lhs => rw [hs.eq_prod_roots_of_monic (hm.map _), ← aroots_def,
    Multiset.eq_replicate_card.2 H]
  rw [Multiset.map_replicate, Multiset.prod_replicate, aroots_def, ← hs.natDegree_eq_card_roots,
    hm.natDegree_map]
  simp

/-- The next-to-leading coefficient of `(X - m) ^ n`. -/
private theorem neg_nextCoeff_X_sub_C_pow (m : ℤ) (n : ℕ) :
    -((X - C m) ^ n).nextCoeff = n * m := by
  rw [(monic_X_sub_C m).nextCoeff_pow, nextCoeff_X_sub_C]
  simp

/-- The number of roots of `h` in `ℝ`. -/
private theorem card_aroots (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits) :
    (h.aroots ℝ).card = h.natDegree := by
  rw [aroots_def, ← hs.natDegree_eq_card_roots, hm.natDegree_map]

/-- Both trace bounds: if `|k - x| = ε * (k - x) > 0` for an integer `k` and every root `x`, then
`ε * (n * k - trace) ≥ n`, with equality exactly when every such distance is `1`. -/
private theorem natDegree_le_and_eq_iff (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (k : ℤ) {ε : ℝ} (hε : ∀ x ∈ h.aroots ℝ, |(k : ℝ) - x| = ε * (k - x))
    (hpos : ∀ x ∈ h.aroots ℝ, 0 < |(k : ℝ) - x|) :
    (h.natDegree : ℝ) ≤ ε * (h.natDegree * k + h.nextCoeff) ∧
      (ε * (h.natDegree * k + h.nextCoeff) = h.natDegree ↔
        ∀ x ∈ h.aroots ℝ, |(k : ℝ) - x| = 1) := by
  have hprod := one_le_prod_abs_sub hm hs k fun hk ↦ by simpa using hpos k hk
  have hpos' : ∀ y ∈ (h.aroots ℝ).map fun x ↦ |(k : ℝ) - x|, 0 < y := by simpa using hpos
  have hsum : ((h.aroots ℝ).map fun x ↦ |(k : ℝ) - x|).sum =
      ε * (h.natDegree * k + h.nextCoeff) := by
    rw [Multiset.map_congr rfl hε, Multiset.sum_map_mul_left, Multiset.sum_map_sub,
      Multiset.map_const', Multiset.sum_replicate, Multiset.map_id', sum_aroots hm hs,
      card_aroots hm hs, nsmul_eq_mul, sub_neg_eq_add]
  have hle := Multiset.card_le_sum_of_one_le_prod hpos' hprod
  have heq := Multiset.sum_eq_card_iff_of_one_le_prod hpos' hprod
  rw [hsum, Multiset.card_map, card_aroots hm hs] at hle heq
  exact ⟨hle, heq.trans (by simp)⟩

/-- **The trace bound from above.** Let `h` be a monic integer polynomial with only real roots, all
less than `m + 1` for an integer `m`. Then the sum `-h.nextCoeff` of the roots is at most
`h.natDegree * m`. -/
theorem neg_nextCoeff_le_natDegree_mul (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (hlt : ∀ x ∈ h.aroots ℝ, x < m + 1) : -h.nextCoeff ≤ h.natDegree * m := by
  have habs (x) (hx : x ∈ h.aroots ℝ) : |((m + 1 : ℤ) : ℝ) - x| = 1 * (((m + 1 : ℤ) : ℝ) - x) := by
    rw [one_mul, abs_of_pos (by push_cast; linarith [hlt x hx])]
  have := (natDegree_le_and_eq_iff hm hs (m + 1) habs fun x hx ↦ by
    rw [habs x hx]; push_cast; linarith [hlt x hx]).1
  have : (-h.nextCoeff : ℝ) ≤ h.natDegree * m := by push_cast at this; linarith
  exact_mod_cast this

/-- **Equality in the trace bound from above.** Let `h` be a monic integer polynomial with only real
roots, all less than `m + 1` for an integer `m`. The sum `-h.nextCoeff` of the roots is equal to
`h.natDegree * m` exactly when `h = (X - m) ^ h.natDegree`. -/
theorem neg_nextCoeff_eq_natDegree_mul_iff_of_lt (hm : h.Monic)
    (hs : (h.map (algebraMap ℤ ℝ)).Splits) (hlt : ∀ x ∈ h.aroots ℝ, x < m + 1) :
    -h.nextCoeff = h.natDegree * m ↔ h = (X - C m) ^ h.natDegree := by
  refine ⟨fun H ↦ eq_X_sub_C_pow hm hs fun x hx ↦ ?_, fun H ↦ ?_⟩
  · have habs (x) (hx : x ∈ h.aroots ℝ) :
        |((m + 1 : ℤ) : ℝ) - x| = 1 * (((m + 1 : ℤ) : ℝ) - x) := by
      rw [one_mul, abs_of_pos (by push_cast; linarith [hlt x hx])]
    have H' : (-h.nextCoeff : ℝ) = h.natDegree * m := by exact_mod_cast H
    have := (natDegree_le_and_eq_iff hm hs (m + 1) habs fun x hx ↦ by
      rw [habs x hx]; push_cast; linarith [hlt x hx]).2.1 (by push_cast; linarith) x hx
    rw [habs x hx] at this
    push_cast at this
    linarith
  · conv_lhs => rw [H]
    exact neg_nextCoeff_X_sub_C_pow m _

/-- **The trace bound from below.** Let `h` be a monic integer polynomial with only real roots, all
greater than `m - 1` for an integer `m`. Then the sum `-h.nextCoeff` of the roots is at least
`h.natDegree * m`. For `m = 1` this says that a totally positive algebraic integer of degree `n` has
trace at least `n`. -/
theorem natDegree_mul_le_neg_nextCoeff (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (hgt : ∀ x ∈ h.aroots ℝ, m - 1 < x) : h.natDegree * m ≤ -h.nextCoeff := by
  have habs (x) (hx : x ∈ h.aroots ℝ) :
      |((m - 1 : ℤ) : ℝ) - x| = -1 * (((m - 1 : ℤ) : ℝ) - x) := by
    rw [neg_one_mul, abs_of_neg (by push_cast; linarith [hgt x hx])]
  have := (natDegree_le_and_eq_iff hm hs (m - 1) habs fun x hx ↦ by
    rw [habs x hx]; push_cast; linarith [hgt x hx]).1
  have : (h.natDegree * m : ℝ) ≤ -h.nextCoeff := by push_cast at this; linarith
  exact_mod_cast this

/-- **Equality in the trace bound from below.** Let `h` be a monic integer polynomial with only real
roots, all greater than `m - 1` for an integer `m`. The sum `-h.nextCoeff` of the roots is equal to
`h.natDegree * m` exactly when `h = (X - m) ^ h.natDegree`. -/
theorem neg_nextCoeff_eq_natDegree_mul_iff_of_gt (hm : h.Monic)
    (hs : (h.map (algebraMap ℤ ℝ)).Splits) (hgt : ∀ x ∈ h.aroots ℝ, m - 1 < x) :
    -h.nextCoeff = h.natDegree * m ↔ h = (X - C m) ^ h.natDegree := by
  refine ⟨fun H ↦ eq_X_sub_C_pow hm hs fun x hx ↦ ?_, fun H ↦ ?_⟩
  · have habs (x) (hx : x ∈ h.aroots ℝ) :
        |((m - 1 : ℤ) : ℝ) - x| = -1 * (((m - 1 : ℤ) : ℝ) - x) := by
      rw [neg_one_mul, abs_of_neg (by push_cast; linarith [hgt x hx])]
    have H' : (-h.nextCoeff : ℝ) = h.natDegree * m := by exact_mod_cast H
    have := (natDegree_le_and_eq_iff hm hs (m - 1) habs fun x hx ↦ by
      rw [habs x hx]; push_cast; linarith [hgt x hx]).2.1 (by push_cast; linarith) x hx
    rw [habs x hx] at this
    push_cast at this
    linarith
  · conv_lhs => rw [H]
    exact neg_nextCoeff_X_sub_C_pow m _

end Polynomial.Monic
