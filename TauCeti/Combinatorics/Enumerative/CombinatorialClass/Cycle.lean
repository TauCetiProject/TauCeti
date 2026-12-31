/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
public import TauCeti.RingTheory.PowerSeries.DilationSum
import TauCeti.Combinatorics.Words.Primitive
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The cycle construction on combinatorial classes

The class `CYC(A)` of a combinatorial class `A` consists of the cycles of objects of `A`, that is,
the nonempty finite lists of objects up to rotation, the size of a cycle being the sum of the sizes
of its entries. If `A` has finite sizes and no object of size `0`, then so does `CYC(A)`, and over a
commutative `ℚ`-algebra its ordinary generating function is
`CYC(A)(x) = ∑_{k ≥ 1} (φ(k)/k) log (1/(1 - A(xᵏ)))`, with `φ` Euler's totient function. For a class
of `m` atoms the coefficient of `xⁿ`, `n ≥ 1`, is the number of necklaces of `n` beads in `m`
colors.

The count goes through the primitive roots of lists. A nonempty list is `tᵐ` for a unique primitive
list `t` and a unique `m`. It has `|t|` distinct rotations, so `CYC(A)` counts the lists with the
weight `1/|t|`. The series `log (1/(1 - A(x)))` counts the nonempty lists `l` with the weight
`1/|l|`. The list `tᵐ` is a `k`-th power exactly for the divisors `k` of `m`, and
`∑_{k ∣ m} φ(k) = m` turns the second weight into the first.

## Main definitions

* `TauCeti.CombinatorialClass.cyc`: the class `CYC(A)` of cycles of objects.

## Main results

* `TauCeti.CombinatorialClass.FiniteSizes.cyc`: `CYC(A)` has finite sizes when `A` does and `A` has
  no object of size `0`.
* `TauCeti.CombinatorialClass.ogf_cyc`: the cycle construction
  `CYC(A)(x) = ∑_{k ≥ 1} (φ(k)/k) log (1/(1 - A(xᵏ)))`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009: the
  definition of cycles, p. 26, Theorem I.1, p. 27, and the proof by primitive sequences in
  Appendix A.4, pp. 729–730. The argument here has the same ingredients, primitive roots and the
  sum of the totients, but uses no Möbius inversion and no bivariate series.

The definition and the statement of the closed form follow `cyc` and `ogf_cyc` of B. Braams,
`lean-COMB`, `COMB/GeneratingFunctions/Unlabelled.lean` (<https://github.com/bjbraams/lean-COMB>),
where the cycles are counted by Burnside's lemma instead.
-/

public section

open Finset PowerSeries

universe u

namespace TauCeti

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The class `CYC(A)` of **cycles** of objects of `A`: the nonempty finite lists of objects up to
rotation. The size of a cycle is the sum of the sizes of its entries. -/
@[expose] def cyc : CombinatorialClass.{u} :=
  ⟨{c : Cycle A.Carrier // c ≠ Cycle.nil}, fun c => (c.val.toMultiset.map A.size).sum⟩

/-- The size of a cycle is the sum of the sizes of its entries. -/
@[simp]
theorem size_cyc (c : {c : Cycle A.Carrier // c ≠ Cycle.nil}) :
    A.cyc.size c = (c.val.toMultiset.map A.size).sum :=
  rfl

variable {A}

variable (A) in
/-- The cycles of size `n` in `A.cyc`, as cyclic lists of objects of `A`. -/
private def cycSizeEquiv (n : ℕ) : {c : A.cyc.Carrier // A.cyc.size c = n} ≃
    {c : Cycle A.Carrier // c ≠ Cycle.nil ∧ (c.toMultiset.map A.size).sum = n} :=
  -- the objects of `A.cyc` are by definition the cyclic lists `c ≠ Cycle.nil`
  Equiv.subtypeSubtypeEquivSubtypeInter (· ≠ Cycle.nil)
    fun c : Cycle A.Carrier => (c.toMultiset.map A.size).sum = n

/-- If no object has size `0`, a list of objects has at most as many entries as its total size. -/
private theorem length_le_sum_map_size (hA : A.FiniteSizes) (h0 : A.count 0 = 0)
    (l : List A.Carrier) : l.length ≤ (l.map A.size).sum := by
  rw [← l.length_map (f := A.size)]
  refine List.length_le_sum_of_one_le _ fun i hi => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
  exact Nat.one_le_iff_ne_zero.2 (hA.size_ne_zero h0 a)

/-- Finitely many lists of objects have total size `n`. -/
private theorem finite_setOf_list (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    {l : List A.Carrier | (l.map A.size).sum = n}.Finite :=
  -- the objects of `A.seq` are by definition the lists of objects of `A`
  (hA.seq h0).finite_setOf_size_eq n

/-- Finitely many cycles of objects have total size `n`. -/
private theorem finite_setOf_cycle (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    {c : Cycle A.Carrier | c ≠ Cycle.nil ∧ (c.toMultiset.map A.size).sum = n}.Finite := by
  refine ((finite_setOf_list hA h0 n).image ((↑) : List A.Carrier → Cycle A.Carrier)).subset ?_
  intro c hc
  obtain ⟨l, rfl⟩ : ∃ l : List A.Carrier, (l : Cycle A.Carrier) = c := Quotient.exists_rep c
  exact ⟨l, by simpa using hc.2, rfl⟩

/-- If `A` has finite sizes and no object of size `0`, then `CYC(A)` has finite sizes. -/
theorem FiniteSizes.cyc (hA : A.FiniteSizes) (h0 : A.count 0 = 0) : A.cyc.FiniteSizes := by
  refine (finiteSizes_iff _).2 fun n => ?_
  have := (finite_setOf_cycle hA h0 n).to_subtype
  exact Finite.of_equiv _ (cycSizeEquiv A n).symm

/-- The lists of objects of total size `n`. -/
private noncomputable def lists (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    Finset (List A.Carrier) :=
  (finite_setOf_list hA h0 n).toFinset

private theorem mem_lists {hA : A.FiniteSizes} {h0 : A.count 0 = 0} {n : ℕ} {l : List A.Carrier} :
    l ∈ lists hA h0 n ↔ (l.map A.size).sum = n := by
  simp [lists]

/-- Each cycle is counted once when each list is weighted by the inverse of the length of its
primitive root, which is the number of its distinct rotations. -/
private theorem count_cyc_eq_sum (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.cyc.count n : ℚ) = ∑ l ∈ lists hA h0 n, (l.primitiveRoot.length : ℚ)⁻¹ := by
  classical
  have hfin := finite_setOf_cycle hA h0 n
  have hcount : A.cyc.count n = #hfin.toFinset := by
    rw [← Nat.card_eq_card_finite_toFinset, count_def]
    exact Nat.card_congr (cycSizeEquiv A n)
  simp_rw [← Cycle.period_coe]
  -- the empty list has weight `0`
  rw [← sum_filter_of_ne (p := (· ≠ [])) fun l _ hl h => hl (by simp [h]),
    ← sum_fiberwise_of_maps_to' (t := hfin.toFinset)
      (g := ((↑) : List A.Carrier → Cycle A.Carrier)) (f := fun c => (c.period : ℚ)⁻¹),
    hcount, card_eq_sum_ones, Nat.cast_sum]
  · refine sum_congr rfl fun c hc => ?_
    obtain ⟨hc0, hcn⟩ := hfin.mem_toFinset.1 hc
    have hfiber : #(({l ∈ lists hA h0 n | l ≠ []}).filter
        fun l : List A.Carrier => (l : Cycle A.Carrier) = c) = c.period := by
      rw [← Cycle.ncard_setOf_coe_eq hc0, ← Set.ncard_coe_finset]
      congr 1
      ext l
      simp only [coe_filter, mem_filter, mem_lists, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      rintro rfl
      simpa [and_comm] using And.intro hc0 hcn
    have hc1 : (c.period : ℚ) ≠ 0 := by simpa using hc0
    rw [sum_const, hfiber, nsmul_eq_mul, mul_inv_cancel₀ hc1, Nat.cast_one]
  · intro l hl
    simpa [mem_lists, and_comm] using hl

/-- The series `-log (1 - A(x))` counts the lists of objects, each weighted by the inverse of its
length. -/
private theorem coeff_neg_logOf_one_sub_ogf (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    coeff n (-logOf (1 - A.ogf ℚ)) = ∑ l ∈ lists hA h0 n, (l.length : ℚ)⁻¹ := by
  have hlen : ∀ l ∈ lists hA h0 n, l.length ∈ range (n + 1) := fun l hl =>
    mem_range.2 (Nat.lt_succ_of_le (mem_lists.1 hl ▸ length_le_sum_map_size hA h0 l))
  rw [map_neg, coeff_logOf_one_sub (by simp [h0]), neg_neg,
    ← sum_fiberwise_of_maps_to' hlen fun k => (k : ℚ)⁻¹]
  refine sum_congr rfl fun k _ => ?_
  have hcard : coeff n (A.ogf ℚ ^ k) = #{l ∈ lists hA h0 n | l.length = k} := by
    rw [coeff_ogf_pow ℚ hA]
    exact congrArg Nat.cast (Nat.subtype_card _ fun l => by simp [mem_lists, and_comm])
  rw [hcard, sum_const, nsmul_eq_mul, smul_eq_mul, mul_comm]

/-- A list `l = tᵐ` with `t` primitive satisfies `1 / |t| = ∑_{k ∣ m} φ(k) / |l|`, because
`∑_{k ∣ m} φ(k) = m`. -/
private theorem inv_length_primitiveRoot {α : Type*} (l : List α) :
    (l.primitiveRoot.length : ℚ)⁻¹ =
      ∑ k ∈ (l.length / l.primitiveRoot.length).divisors, (k.totient : ℚ) * (l.length : ℚ)⁻¹ := by
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_totient, Nat.cast_div_charZero l.length_primitiveRoot_dvd]
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · have : (l.length : ℚ) ≠ 0 := by simpa using hl
    field_simp

/-- Summing `φ(k) / |uᵏ|` over the ways to write the lists of size `n` as powers `uᵏ` gives the sum
of the inverse lengths of the primitive roots of these lists. -/
private theorem sum_totient_div_mul_sum_inv_length (hA : A.FiniteSizes) (h0 : A.count 0 = 0)
    (n : ℕ) :
    ∑ k ∈ n.divisors, (k.totient / k : ℚ) * ∑ l ∈ lists hA h0 (n / k), (l.length : ℚ)⁻¹ =
      ∑ l ∈ lists hA h0 n, (l.primitiveRoot.length : ℚ)⁻¹ := by
  have hsize (k : ℕ) (u : List A.Carrier) :
      ((List.replicate k u).flatten.map A.size).sum = k * (u.map A.size).sum := by simp
  simp_rw [inv_length_primitiveRoot, mul_sum, sum_sigma']
  -- the pair `(k, u)` corresponds to the list `uᵏ` and the divisor `k` of its exponent
  refine sum_bij' (fun x _ => ⟨(List.replicate x.1 x.2).flatten, x.1⟩)
    (fun x _ => ⟨x.2, (List.replicate (x.1.length / x.1.primitiveRoot.length / x.2)
      x.1.primitiveRoot).flatten⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, u⟩ h
    simp only [mem_sigma, Nat.mem_divisors, mem_lists] at h ⊢
    obtain ⟨⟨hk, hn⟩, hu⟩ := h
    have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hn hk
    rw [hsize, List.length_div_length_primitiveRoot_flatten_replicate, hu,
      Nat.mul_div_cancel' hk]
    have hu0 : u ≠ [] := by
      rintro rfl
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk) (Nat.pos_of_ne_zero hk0)).ne hu
    exact ⟨rfl, dvd_mul_right _ _, mul_ne_zero hk0
      (List.length_div_length_primitiveRoot_eq_zero_iff.not.2 hu0)⟩
  · rintro ⟨l, k⟩ h
    simp only [mem_sigma, Nat.mem_divisors, mem_lists] at h ⊢
    obtain ⟨rfl, hk, hm⟩ := h
    have hl0 : (l.map A.size).sum ≠ 0 := fun h => hm <|
      List.length_div_length_primitiveRoot_eq_zero_iff.2 <| List.length_eq_zero_iff.1 <|
        Nat.le_zero.1 ((length_le_sum_map_size hA h0 l).trans_eq h)
    have hl := hsize k (List.replicate (l.length / l.primitiveRoot.length / k)
      l.primitiveRoot).flatten
    rw [List.flatten_replicate_flatten_replicate, Nat.mul_div_cancel' hk,
      List.flatten_replicate_primitiveRoot] at hl
    refine ⟨⟨⟨_, hl⟩, hl0⟩, (Nat.div_eq_of_eq_mul_right ?_ hl).symm⟩
    exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm hk)
  · rintro ⟨k, u⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero h.1.2 h.1.1
    dsimp only
    rw [List.length_div_length_primitiveRoot_flatten_replicate,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0),
      List.primitiveRoot_flatten_replicate hk0, List.flatten_replicate_primitiveRoot]
  · rintro ⟨l, k⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    simp only [List.flatten_replicate_flatten_replicate, Nat.mul_div_cancel' h.2.1,
      List.flatten_replicate_primitiveRoot]
  · rintro ⟨k, u⟩ -
    simp [div_eq_mul_inv, mul_assoc, mul_comm (k : ℚ)⁻¹]

/-- **The cycle construction** (Flajolet–Sedgewick, Theorem I.1): if `A` has finite sizes and no
object of size `0`, then `CYC(A)` has finite sizes and, over a commutative `ℚ`-algebra,
`CYC(A)(x) = ∑_{k ≥ 1} (φ(k)/k) log (1/(1 - A(xᵏ)))`, where `φ` is Euler's totient function. The
sum is the dilation sum with weights `φ(k)/k` of the series `-log (1 - A(x))`. -/
theorem ogf_cyc (R : Type*) [CommRing R] [Algebra ℚ R] (hA : A.FiniteSizes)
    (h0 : A.count 0 = 0) :
    A.cyc.FiniteSizes ∧
      A.cyc.ogf R = dilationSum (fun k => algebraMap ℚ R (k.totient / (k : ℚ)))
        (-logOf (1 - A.ogf R)) := by
  refine ⟨hA.cyc h0, ?_⟩
  have h : A.cyc.ogf ℚ =
      dilationSum (fun k => (k.totient / k : ℚ)) (-logOf (1 - A.ogf ℚ)) := by
    ext n
    simp only [coeff_ogf, coeff_dilationSum, coeff_neg_logOf_one_sub_ogf hA h0,
      sum_totient_div_mul_sum_inv_length, count_cyc_eq_sum hA h0]
  rw [← map_ogf _ (algebraMap ℚ R), h, map_dilationSum, map_neg, map_logOf _ (by simp [h0])]
  simp only [map_sub, map_one, map_ogf]

end CombinatorialClass

end TauCeti
