/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Zsqrtd.TwoExponentTable

/-!
# Approximating tensor powers by words in a table

A table with two exponents gives a single alphabet for approximating every tensor power of its
total. Letters are positions of nonzero tensors, so equal tensors in different positions retain
their multiplicities. A word contributes the tensor product of its letters.

* `TauCeti.TwoExponentTable.exists_finset_isPClose_prod_total_of_card_le` controls the two
  exponent sums separately. The same set of words works at all coordinates.
* `TauCeti.TwoExponentTable.exists_finset_sum_price_le_and_isPClose_prod_total` gives a linear
  budget for the sum of letter prices when the prices are bounded by an affine function of the
  two exponents. This lets one control the average price of the retained letters uniformly in
  the word length.
-/

public section

namespace TauCeti.TwoExponentTable

open Finset

variable {R C ι : Type*} [Fintype C] (T : TwoExponentTable R C ι)

open scoped Classical in
private theorem sum_words_eq_sum_product [Fintype R]
    {k : ℕ} (s : Finset (Fin k → R))
    (t : Finset (Fin k → C)) (x : Fin k → ι) :
    let split := fun f : Fin k → {a : R × C // T.entry a.1 a.2 ≠ 0} ↦
      (fun l ↦ (f l).val.1, fun l ↦ (f l).val.2)
    ∑ f ∈ univ.filter (fun f ↦ split f ∈ s ×ˢ t),
      ∏ l, T.entry (f l).val.1 (f l).val.2 (x l) =
    ∑ i ∈ s, ∑ j ∈ t, ∏ l, T.entry (i l) (j l) (x l) := by
  intro split
  rw [← sum_product']
  refine sum_of_injOn split ?_ (fun f hf ↦ (mem_filter.mp hf).2) ?_ (fun _ _ ↦ rfl)
  · intro f _ g _ he
    exact funext fun l ↦ Subtype.ext (Prod.ext (congrFun (congrArg Prod.fst he) l)
      (congrFun (congrArg Prod.snd he) l))
  · rintro ⟨i, j⟩ hij hmiss
    -- A pair outside the image must contain a zero tensor, independently of the coordinate.
    by_contra hne
    have h (l : Fin k) : T.entry (i l) (j l) ≠ 0 := by
      intro hz
      exact (prod_ne_zero_iff.mp hne l (mem_univ _)) (congrFun hz (x l))
    let f := fun l ↦ (⟨(i l, j l), h l⟩ : {a : R × C // T.entry a.1 a.2 ≠ 0})
    exact hmiss ⟨f, mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩

variable [Fintype R]

/-- If the table has at most `2 ^ b` rows, the `k`-th power of its total is `P`-close to a sum
of words in its nonzero positions. Their row exponents sum to at most `P + b * k`, and their
column exponents sum to at most `P`. -/
theorem exists_finset_isPClose_prod_total_of_card_le {b : ℝ}
    (hb : (Fintype.card R : ℝ) ≤ 2 ^ b) (P k : ℕ) :
    ∃ F : Finset (Fin k → {a : R × C // T.entry a.1 a.2 ≠ 0}),
      (∀ f ∈ F, (∑ l, T.rowExp (f l).val.1) ≤ P + b * k ∧
        (∑ l, T.colExp (f l).val.2) ≤ (P : ℤ)) ∧
      ∀ x : Fin k → ι, IsPClose P (∏ l, T.total (x l))
        (∑ f ∈ F, ∏ l, T.entry (f l).val.1 (f l).val.2 (x l)) := by
  classical
  let U := pi (fun _ : Fin k ↦ T)
  let s := univ.filter fun i ↦ U.rowExp i ≤ P + b * k
  let t := univ.filter fun j ↦ U.colExp j ≤ (P : ℤ)
  have hc : (#sᶜ : ℝ) ≤ 2 ^ (b * k) := by
    refine (Nat.cast_le.mpr (card_le_univ sᶜ)).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.rpow_mul_natCast zero_le_two]
    exact pow_le_pow_left₀ (by positivity) hb k
  refine ⟨univ.filter (fun f ↦ ((fun l ↦ (f l).val.1), fun l ↦ (f l).val.2) ∈ s ×ˢ t), ?_, ?_⟩
  · intro f hf
    simpa [s, t, U] using hf
  · intro x
    rw [T.sum_words_eq_sum_product s t x]
    simpa only [U, total_pi, pi_entry] using U.isPClose_total_of_card_le (P := P) (t := t) hc
      (fun i hi ↦ le_of_not_ge (fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)))
      (fun j hj ↦ le_of_not_ge (fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩))) x

/-- **Price bound for trimmed powers.** Suppose each nonzero position has a price bounded by
`c + α * rowExp + β * colExp`, with nonnegative slopes. For at most `2 ^ b` rows, the budget
`B ≥ c + α * (p + b) + β * p` per letter suffices to approximate every power at precision
`p * k`. The bound is on the whole word, so individual letters may cost more than `B`. -/
theorem exists_finset_sum_price_le_and_isPClose_prod_total {b c α β B : ℝ} {p : ℕ}
    (price : {a : R × C // T.entry a.1 a.2 ≠ 0} → ℝ)
    (hb : (Fintype.card R : ℝ) ≤ 2 ^ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hprice : ∀ a, price a ≤ c + α * T.rowExp a.val.1 + β * T.colExp a.val.2)
    (hB : c + α * (p + b) + β * p ≤ B) (k : ℕ) :
    ∃ F : Finset (Fin k → {a : R × C // T.entry a.1 a.2 ≠ 0}),
      (∀ f ∈ F, (∑ l, price (f l)) ≤ B * k) ∧
      ∀ x : Fin k → ι, IsPClose (p * k) (∏ l, T.total (x l))
        (∑ f ∈ F, ∏ l, T.entry (f l).val.1 (f l).val.2 (x l)) := by
  obtain ⟨F, hF, hx⟩ := T.exists_finset_isPClose_prod_total_of_card_le hb (p * k) k
  refine ⟨F, fun f hf ↦ ?_, hx⟩
  obtain ⟨hi, hj⟩ := hF f hf
  have hj' : (∑ l, (T.colExp (f l).val.2 : ℝ)) ≤ ↑(p * k) := by exact_mod_cast hj
  calc
    ∑ l, price (f l)
        ≤ ∑ l, (c + α * T.rowExp (f l).val.1 + β * T.colExp (f l).val.2) :=
      sum_le_sum fun l _ ↦ hprice (f l)
    _ ≤ k * c + α * (↑(p * k) + b * k) + β * ↑(p * k) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      gcongr
    _ = (c + α * (p + b) + β * p) * k := by
      push_cast
      ring
    _ ≤ B * k := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)

end TauCeti.TwoExponentTable
