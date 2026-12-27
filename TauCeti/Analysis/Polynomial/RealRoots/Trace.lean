/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Degree.NextCoeff
import TauCeti.Algebra.Polynomial.Splits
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

* `Polynomial.Monic.one_le_prod_abs_sub_aroots`: the distances from an integer to the roots of a
  monic integer polynomial which splits over a linearly ordered commutative ring have product at
  least `1`, unless the integer is itself a root.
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

/-- **The distances from an integer to the roots of an integer polynomial.** Let `h` be a monic
integer polynomial which splits over a linearly ordered commutative ring `K`, such as `ℝ`. The
distances from an integer `k` to the roots of `h` in `K`, counted with multiplicity, have product at
least `1`, unless `k` is itself a root. -/
theorem one_le_prod_abs_sub_aroots {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (hm : h.Monic) (hs : (h.map (algebraMap ℤ K)).Splits) {k : ℤ} (hk : (k : K) ∉ h.aroots K) :
    1 ≤ ((h.aroots K).map fun x ↦ |(k : K) - x|).prod := by
  have hprod : ((h.eval k : ℤ) : K) = ((h.aroots K).map fun x ↦ (k : K) - x).prod := by
    rw [← hs.aeval_eq_prod_aroots_of_monic hm, aeval_intCast_eq_intCast_eval]
  have h0 : h.eval k ≠ 0 := fun h0 ↦ hk <| mem_aroots.2 ⟨hm.ne_zero, by
    rw [hs.aeval_eq_prod_aroots_of_monic hm, ← hprod, h0, Int.cast_zero]⟩
  have habs := map_multiset_prod (absHom : K →*₀ K) ((h.aroots K).map fun x ↦ (k : K) - x)
  rw [Multiset.map_map, ← hprod] at habs
  exact (by exact_mod_cast Int.one_le_abs h0 : (1 : K) ≤ |((h.eval k : ℤ) : K)|).trans_eq habs

/-- Both trace bounds: if `|k - x| = ε * (k - x) > 0` for an integer `k` and every root `x`, then
`ε * (n * k - trace) ≥ n`, with equality exactly when every such distance is `1`. -/
private theorem natDegree_le_and_eq_iff (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (k : ℤ) {ε : ℝ} (hε : ∀ x ∈ h.aroots ℝ, |(k : ℝ) - x| = ε * (k - x))
    (hpos : ∀ x ∈ h.aroots ℝ, 0 < |(k : ℝ) - x|) :
    (h.natDegree : ℝ) ≤ ε * (h.natDegree * k + h.nextCoeff) ∧
      (ε * (h.natDegree * k + h.nextCoeff) = h.natDegree ↔
        ∀ x ∈ h.aroots ℝ, |(k : ℝ) - x| = 1) := by
  have hcard : (h.aroots ℝ).card = h.natDegree :=
    hs.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero (by simp [hm.leadingCoeff])
  have hprod := hm.one_le_prod_abs_sub_aroots hs (k := k) fun hk ↦ by simpa using hpos k hk
  have hpos' : ∀ y ∈ (h.aroots ℝ).map fun x ↦ |(k : ℝ) - x|, 0 < y := by simpa using hpos
  have hsum : ((h.aroots ℝ).map fun x ↦ |(k : ℝ) - x|).sum =
      ε * (h.natDegree * k + h.nextCoeff) := by
    rw [Multiset.map_congr rfl hε, Multiset.sum_map_mul_left, Multiset.sum_map_sub]
    simp [hs.sum_aroots_of_monic hm, hcard]
  have hle := Multiset.card_le_sum_of_one_le_prod hpos' hprod
  have heq := Multiset.sum_eq_card_iff_of_one_le_prod hpos' hprod
  rw [hsum, Multiset.card_map, hcard] at hle heq
  exact ⟨hle, heq.trans (by simp)⟩

/-- Both trace bounds and their common equality case, for `ε = 1` (roots less than `m + 1`) and
`ε = -1` (roots greater than `m - 1`). -/
private theorem nonneg_and_eq_iff (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    {ε : ℤ} (hε : |ε| = 1) (hpos : ∀ x ∈ h.aroots ℝ, 0 < (ε : ℝ) * (m + ε - x)) :
    0 ≤ ε * (h.natDegree * m + h.nextCoeff) ∧
      (-h.nextCoeff = h.natDegree * m ↔ h = (X - C m) ^ h.natDegree) := by
  have hε' : |(ε : ℝ)| = 1 := by exact_mod_cast hε
  have hsq : (ε : ℝ) * ε = 1 := by rw [← abs_mul_abs_self, hε', one_mul]
  have habs (x) (hx : x ∈ h.aroots ℝ) :
      |((m + ε : ℤ) : ℝ) - x| = ε * (((m + ε : ℤ) : ℝ) - x) := by
    rw [Int.cast_add, ← abs_of_pos (hpos x hx), abs_mul, hε', one_mul]
  have key := natDegree_le_and_eq_iff hm hs (m + ε) habs fun x hx ↦ by
    rw [habs x hx, Int.cast_add]
    exact hpos x hx
  push_cast at key habs
  refine ⟨?_, fun H ↦ ?_, fun H ↦ ?_⟩
  · have : (0 : ℝ) ≤ ε * (h.natDegree * m + h.nextCoeff) := by
      linear_combination key.1 + (h.natDegree : ℝ) * hsq
    exact_mod_cast this
  · have H' : -(h.nextCoeff : ℝ) = h.natDegree * m := by exact_mod_cast H
    have h1 := key.2.1 (by linear_combination (h.natDegree : ℝ) * hsq - (ε : ℝ) * H')
    -- all roots are `m`, so `h` is a power of `X - m` over `ℝ`, and hence over `ℤ`
    have hroots : ∀ x ∈ (h.map (algebraMap ℤ ℝ)).roots, x = algebraMap ℤ ℝ m := fun x hx ↦ by
      have h2 := (habs x hx).symm.trans (h1 x hx)
      rw [algebraMap_int_eq, eq_intCast]
      linear_combination (m - x) * hsq - (ε : ℝ) * h2 + (ε : ℝ) * hsq
    apply map_injective (algebraMap ℤ ℝ) (algebraMap ℤ ℝ).injective_int
    simpa [hm.natDegree_map] using hs.eq_X_sub_C_pow_of_forall_mem_roots (hm.map _) hroots
  · conv_lhs => rw [H]
    rw [nextCoeff_X_sub_C_pow, neg_neg]

/-- **The trace bound from above.** Let `h` be a monic integer polynomial with only real roots, all
less than `m + 1` for an integer `m`. Then the sum `-h.nextCoeff` of the roots is at most
`h.natDegree * m`. -/
theorem neg_nextCoeff_le_natDegree_mul (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (hlt : ∀ x ∈ h.aroots ℝ, x < m + 1) : -h.nextCoeff ≤ h.natDegree * m := by
  linarith [(nonneg_and_eq_iff (m := m) hm hs (ε := 1) (by simp)
    fun x hx ↦ by push_cast; linarith [hlt x hx]).1]

/-- **Equality in the trace bound from above.** Let `h` be a monic integer polynomial with only real
roots, all less than `m + 1` for an integer `m`. The sum `-h.nextCoeff` of the roots is equal to
`h.natDegree * m` exactly when `h = (X - m) ^ h.natDegree`. -/
theorem neg_nextCoeff_eq_natDegree_mul_iff_of_lt (hm : h.Monic)
    (hs : (h.map (algebraMap ℤ ℝ)).Splits) (hlt : ∀ x ∈ h.aroots ℝ, x < m + 1) :
    -h.nextCoeff = h.natDegree * m ↔ h = (X - C m) ^ h.natDegree :=
  (nonneg_and_eq_iff hm hs (ε := 1) (by simp) fun x hx ↦ by push_cast; linarith [hlt x hx]).2

/-- **The trace bound from below.** Let `h` be a monic integer polynomial with only real roots, all
greater than `m - 1` for an integer `m`. Then the sum `-h.nextCoeff` of the roots is at least
`h.natDegree * m`. For `m = 1` this says that a totally positive algebraic integer of degree `n` has
trace at least `n`. -/
theorem natDegree_mul_le_neg_nextCoeff (hm : h.Monic) (hs : (h.map (algebraMap ℤ ℝ)).Splits)
    (hgt : ∀ x ∈ h.aroots ℝ, m - 1 < x) : h.natDegree * m ≤ -h.nextCoeff := by
  linarith [(nonneg_and_eq_iff (m := m) hm hs (ε := -1) (by simp)
    fun x hx ↦ by push_cast; linarith [hgt x hx]).1]

/-- **Equality in the trace bound from below.** Let `h` be a monic integer polynomial with only real
roots, all greater than `m - 1` for an integer `m`. The sum `-h.nextCoeff` of the roots is equal to
`h.natDegree * m` exactly when `h = (X - m) ^ h.natDegree`. -/
theorem neg_nextCoeff_eq_natDegree_mul_iff_of_gt (hm : h.Monic)
    (hs : (h.map (algebraMap ℤ ℝ)).Splits) (hgt : ∀ x ∈ h.aroots ℝ, m - 1 < x) :
    -h.nextCoeff = h.natDegree * m ↔ h = (X - C m) ^ h.natDegree :=
  (nonneg_and_eq_iff hm hs (ε := -1) (by simp) fun x hx ↦ by push_cast; linarith [hgt x hx]).2

end Polynomial.Monic
