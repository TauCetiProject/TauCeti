/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Uniform
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.ConstantCoeff
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# The Kazhdan–Lusztig polynomials of uniform matroids

For `d ≠ 0`, let `P_{m,d}` be the Kazhdan–Lusztig polynomial of the uniform matroid `U_{d,m+d}` of
rank `d` on `m + d` elements. The proper flats of this matroid are the sets with `l < d` elements.
The restriction to such a flat is free, with characteristic polynomial `(X - 1) ^ l`, and the
contraction by it is `U_{d-l,m+d-l}`. So the recursion which defines Kazhdan–Lusztig polynomials
stays within the family for a fixed `m`:

`X ^ d P_{m,d}(X⁻¹) = χ(U_{d,m+d}) + ∑ l < d, (m + d choose l) (X - 1) ^ l P_{m,d-l}`.

Comparing coefficients gives a recursion for the coefficients of `P_{m,d}` in the degrees `i` with
`2 * i < d`. The other coefficients vanish.

## Main definitions

* `TauCeti.uniformKazhdanLusztigPolynomial m d`: the polynomial `P_{m,d}`.

## Main results

* `Matroid.kazhdanLusztigPolynomial_uniformOn`: `P_{m,d}` is the Kazhdan–Lusztig polynomial of the
  uniform matroid of rank `d` on any set with `m + d` elements.
* `TauCeti.reflect_uniformKazhdanLusztigPolynomial`: the recursion for the polynomials.
* `TauCeti.coeff_uniformKazhdanLusztigPolynomial`: the recursion for the coefficients.
* `TauCeti.coeff_one_uniformKazhdanLusztigPolynomial`: for `d ≥ 3` the linear coefficient is
  `(m + d choose m + 1) - (m + d)`.
* `TauCeti.uniformKazhdanLusztigPolynomial_eq_one` and
  `TauCeti.uniformKazhdanLusztigPolynomial_eq_one_add`: the values for `d = 1, 2` and for
  `d = 3, 4`.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Proposition 2.19 and Corollary 2.20. The formula there is printed without the
  condition `2 * i < d` on the degree, which it needs: for `m = d = i = 1` its right side is `-1`,
  while `P_{1,1} = 1`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The Kazhdan–Lusztig polynomial `P_{m,d}` of the uniform matroid `U_{d,m+d}`, of rank `d` on
`m + d` elements. For `d ≠ 0` any ground set with `m + d` elements gives the same polynomial, by
`Matroid.kazhdanLusztigPolynomial_uniformOn`. The value has no significance if `d = 0` and `m ≠ 0`,
when the matroid has loops. -/
noncomputable def uniformKazhdanLusztigPolynomial (m d : ℕ) : ℤ[X] :=
  (Matroid.uniformOn (Set.univ : Set (Fin (m + d))) d).kazhdanLusztigPolynomial

end TauCeti

namespace Matroid

open TauCeti

/-- The Kazhdan–Lusztig polynomial of a uniform matroid of positive rank `d` on `m + d` elements
depends only on `m` and `d`. -/
theorem kazhdanLusztigPolynomial_uniformOn {α : Type*} {E : Set α} [Finite E] {m d : ℕ}
    (hd : d ≠ 0) (hE : E.ncard = m + d) :
    (uniformOn E d).kazhdanLusztigPolynomial = uniformKazhdanLusztigPolynomial m d := by
  have : NeZero d := ⟨hd⟩
  let e : Fin (m + d) ≃ E := (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq E).trans hE)).symm
  have he : Set.InjOn (fun x ↦ (e x : α)) (uniformOn (Set.univ : Set (Fin (m + d))) d).E :=
    (Subtype.val_injective.comp e.injective).injOn
  have himage : (fun x ↦ (e x : α)) '' Set.univ = E := by
    rw [Set.image_univ]
    exact (e.surjective.range_comp (Subtype.val : E → α)).trans Subtype.range_coe
  rw [uniformKazhdanLusztigPolynomial, ← kazhdanLusztigPolynomial_map he, map_uniformOn, himage]

end Matroid

namespace TauCeti

open scoped Matroid

variable {m d i : ℕ}

/-- For `d ≠ 0`, the coefficients of `P_{m,d}` in the degrees `i` with `d ≤ 2 * i` vanish. -/
theorem coeff_uniformKazhdanLusztigPolynomial_eq_zero (hd : d ≠ 0) (hi : d ≤ 2 * i) :
    (uniformKazhdanLusztigPolynomial m d).coeff i = 0 := by
  have : NeZero d := ⟨hd⟩
  have hrk : (Matroid.uniformOn (Set.univ : Set (Fin (m + d))) d).eRank = d := by
    simp [Set.encard_univ]
  have h := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt
    (Matroid.uniformOn_loopless (Set.univ : Set (Fin (m + d))) d)
    (by rw [hrk]; exact_mod_cast hd.bot_lt)
  rw [hrk, ENat.toNat_natCast] at h
  exact coeff_eq_zero_of_natDegree_lt (by rw [uniformKazhdanLusztigPolynomial]; omega)

/-- **The recursion for the Kazhdan–Lusztig polynomials of uniform matroids**, of rank `d ≠ 0`. The
first sum is the characteristic polynomial of `U_{d,m+d}`, the term of the whole ground set, and the
second sum collects the flats with `l < d` elements. -/
theorem reflect_uniformKazhdanLusztigPolynomial (hd : d ≠ 0) :
    (uniformKazhdanLusztigPolynomial m d).reflect d =
      ∑ l ∈ range d, C ((-1) ^ l * ((m + d).choose l : ℤ)) * (X ^ (d - l) - 1) +
        ∑ l ∈ range d, C ((m + d).choose l : ℤ) *
          ((X - 1) ^ l * uniformKazhdanLusztigPolynomial m (d - l)) := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨E, hE⟩ : ∃ E : Set (Fin (m + d)), E.ncard = m + d := ⟨Set.univ, by simp [Set.ncard_univ]⟩
  have hdE : d ≤ E.ncard := by omega
  have hrk : (Matroid.uniformOn E d).eRank = d := by
    rw [Matroid.eRank_uniformOn, ← E.toFinite.cast_ncard_eq, min_eq_right (by exact_mod_cast hdE)]
  have h := isKL_kazhdanLusztigPolynomial.reflect_eq_sum (Matroid.uniformOn_loopless E d)
  rw [hrk, ENat.toNat_natCast, Matroid.kazhdanLusztigPolynomial_uniformOn hd hE,
    Matroid.sum_flat_uniformOn hdE fun F ↦ (Matroid.uniformOn E d ↾ F).characteristicPolynomial *
      (Matroid.uniformOn E d ／ F).kazhdanLusztigPolynomial] at h
  rw [h]
  congr 1
  · -- The whole ground set contributes the characteristic polynomial.
    have hχ := Matroid.characteristicPolynomial_uniformOn
      ((Set.ncard_pos E.toFinite).1 (by omega)) hdE
    rw [hE] at hχ
    rw [← hχ]
    simp [Matroid.uniformOn_restrict subset_rfl, Matroid.uniformOn_contract subset_rfl E.toFinite]
  · -- A flat with `l < d` elements contributes `(X - 1) ^ l * P_{m,d-l}`.
    trans ∑ A ∈ E.toFinite.toFinset.powerset,
      if #A < d then (X - 1) ^ #A * uniformKazhdanLusztigPolynomial m (d - #A) else 0
    · rw [sum_filter]
      refine sum_congr rfl fun A hA ↦ ?_
      split_ifs with hAd
      · have hAE : (A : Set (Fin (m + d))) ⊆ E := by simpa using hA
        have hcard : (E \ (A : Set (Fin (m + d)))).ncard = m + (d - #A) := by
          rw [Set.ncard_sdiff hAE, hE, Set.ncard_coe_finset]
          omega
        simp only [Matroid.uniformOn_restrict_of_encard_le hAE (k := d)
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hAd.le),
          Matroid.uniformOn_contract hAE A.finite_toSet, Matroid.characteristicPolynomial_freeOn,
          Set.ncard_coe_finset]
        rw [Matroid.kazhdanLusztigPolynomial_uniformOn (by omega) hcard]
      · rfl
    · rw [sum_powerset_apply_card fun l ↦
        if l < d then (X - 1) ^ l * uniformKazhdanLusztigPolynomial m (d - l) else 0,
        ← Set.ncard_eq_toFinset_card E, hE]
      refine (sum_subset_zero_on_sdiff (range_mono (by omega)) (fun l hl ↦ ?_) fun l hl ↦ ?_).symm
      · rw [ite_eq_right (by simpa using (mem_sdiff.1 hl).2), nsmul_zero]
      · rw [ite_eq_left (mem_range.1 hl), nsmul_eq_mul]
        simp

/-- The contribution of the flats of corank `k` and of the coefficient of degree `j` of `P_{m,k}` to
the coefficient of degree `d - i` in `TauCeti.reflect_uniformKazhdanLusztigPolynomial`. -/
private noncomputable def uniformCoeffTerm (m d i j k : ℕ) : ℤ :=
  ((m + d).choose (d - k) : ℤ) * ((uniformKazhdanLusztigPolynomial m k).coeff j *
    ((-1) ^ (d - k - (d - i - j)) * ((d - k).choose (d - i - j) : ℤ)))

/-- A contribution vanishes if the coefficient of `P_{m,k}` is in too high a degree, or if the
remaining degree exceeds the size of the flat. -/
private lemma uniformCoeffTerm_eq_zero {j k : ℕ}
    (h : 1 ≤ k ∧ k ≤ 2 * j ∨ d - k < d - i - j) : uniformCoeffTerm m d i j k = 0 := by
  rw [uniformCoeffTerm]
  obtain h | h := h
  · simp [coeff_uniformKazhdanLusztigPolynomial_eq_zero (show k ≠ 0 by omega) h.2]
  · simp [Nat.choose_eq_zero_of_lt h]

/-- In the range of the coefficient recursion, a contribution is a signed multinomial coefficient
times a coefficient of `P_{m,k}`. -/
private lemma uniformCoeffTerm_eq {j k : ℕ} (hij : i + j ≤ d) (hk : k ≤ i + j) :
    uniformCoeffTerm m d i j k =
      (-1) ^ (i + j + k) * (Nat.multinomial univ ![m + k, i + j - k, d - i - j] : ℤ) *
        (uniformKazhdanLusztigPolynomial m k).coeff j := by
  rw [uniformCoeffTerm, Nat.multinomial_univ_three_eq_choose_mul_choose,
    show m + k + (i + j - k) + (d - i - j) = m + d by omega,
    show i + j - k + (d - i - j) = d - k by omega,
    show d - k - (d - i - j) = i + j - k by omega,
    show i + j + k = i + j - k + 2 * k by omega, pow_add, pow_mul]
  push_cast
  simp only [one_pow]
  ring

/-- The coefficient of degree `d - i` of the sum over the proper flats in
`TauCeti.reflect_uniformKazhdanLusztigPolynomial`, with the flats indexed by their corank `k`. -/
private lemma coeff_sum_range_eq_sum_uniformCoeffTerm (m d i : ℕ) :
    ∑ l ∈ range d, (C ((m + d).choose l : ℤ) *
        ((X - 1) ^ l * uniformKazhdanLusztigPolynomial m (d - l))).coeff (d - i) =
      ∑ k ∈ Icc 1 d, ∑ j ∈ range (d - i + 1), uniformCoeffTerm m d i j k := by
  refine sum_bij' (fun l _ ↦ d - l) (fun k _ ↦ d - k) (fun l hl ↦ ?_) (fun k hk ↦ ?_)
    (fun l hl ↦ ?_) (fun k hk ↦ ?_) fun l hl ↦ ?_
  · simp only [mem_range, mem_Icc] at hl ⊢; omega
  · simp only [mem_range, mem_Icc] at hk ⊢; omega
  · simp only [mem_range] at hl; omega
  · simp only [mem_Icc] at hk; omega
  · rw [coeff_C_mul, mul_comm ((X - 1) ^ l), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [uniformCoeffTerm, Nat.sub_sub_self (mem_range.1 hl).le,
      show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]

/-- **The recursion for the coefficients of the Kazhdan–Lusztig polynomials of uniform matroids**,
in the degrees `i` with `2 * i < d`. The coefficients in the other degrees are zero, by
`TauCeti.coeff_uniformKazhdanLusztigPolynomial_eq_zero`. -/
theorem coeff_uniformKazhdanLusztigPolynomial (hi : 2 * i < d) :
    (uniformKazhdanLusztigPolynomial m d).coeff i =
      (-1) ^ i * ((m + d).choose i : ℤ) +
        ∑ j ∈ range i, ∑ k ∈ Icc (2 * j + 1) (i + j),
          (-1) ^ (i + j + k) * (Nat.multinomial univ ![m + k, i + j - k, d - i - j] : ℤ) *
            (uniformKazhdanLusztigPolynomial m k).coeff j := by
  -- The coefficient of degree `i` is the coefficient of degree `d - i` of the reflection.
  have hrefl : (uniformKazhdanLusztigPolynomial m d).coeff i =
      ((uniformKazhdanLusztigPolynomial m d).reflect d).coeff (d - i) := by
    rw [coeff_reflect, revAt_le (Nat.sub_le d i), Nat.sub_sub_self (by omega)]
  rw [hrefl, reflect_uniformKazhdanLusztigPolynomial (by omega), coeff_add, finsetSum_coeff,
    finsetSum_coeff, coeff_sum_range_eq_sum_uniformCoeffTerm]
  congr 1
  · -- Only the term `l = i` of the characteristic polynomial has a coefficient of degree `d - i`.
    have hcoeff (l : ℕ) :
        (X ^ (d - l) - 1 : ℤ[X]).coeff (d - i) = if d - i = d - l then 1 else 0 := by
      rw [coeff_sub, coeff_X_pow, coeff_one, ite_eq_right (show d - i ≠ 0 by omega), sub_zero]
    simp only [coeff_C_mul, hcoeff]
    rw [sum_eq_single_of_mem i (mem_range.2 (by omega)) fun l hl hli ↦ ?_, ite_eq_left rfl, mul_one]
    have := mem_range.1 hl
    rw [ite_eq_right (by omega), mul_zero]
  · -- The contributions outside the stated range vanish.
    rw [sum_comm]
    refine (sum_subset_zero_on_sdiff (range_mono (by omega)) (fun j hj ↦ ?_) fun j hj ↦ ?_).symm
    · refine sum_eq_zero fun k hk ↦ uniformCoeffTerm_eq_zero ?_
      simp only [mem_sdiff, mem_range, mem_Icc] at hj hk
      omega
    · have hj' := mem_range.1 hj
      refine sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) fun k hk ↦ ?_
      · simp only [mem_Icc] at hk ⊢; omega
      · refine uniformCoeffTerm_eq_zero ?_
        simp only [mem_sdiff, mem_Icc] at hk
        omega
      · exact (uniformCoeffTerm_eq (by omega) (mem_Icc.1 hk).2).symm

/-- For `d ≠ 0`, the constant coefficient of `P_{m,d}` is `1`. -/
@[simp] theorem coeff_zero_uniformKazhdanLusztigPolynomial (hd : d ≠ 0) :
    (uniformKazhdanLusztigPolynomial m d).coeff 0 = 1 := by
  have : NeZero d := ⟨hd⟩
  rw [uniformKazhdanLusztigPolynomial, Matroid.coeff_zero_kazhdanLusztigPolynomial]

/-- For `d ≥ 3`, the linear coefficient of `P_{m,d}` is `(m + d choose m + 1) - (m + d)`. -/
theorem coeff_one_uniformKazhdanLusztigPolynomial (hd : 3 ≤ d) :
    (uniformKazhdanLusztigPolynomial m d).coeff 1 =
      ((m + d).choose (m + 1) : ℤ) - (m + d) := by
  have hchoose : (m + 1 + (d - 1)).choose (d - 1) = (m + d).choose (m + 1) := by
    rw [← Nat.choose_symm_add, show m + 1 + (d - 1) = m + d by omega]
  rw [coeff_uniformKazhdanLusztigPolynomial (by omega)]
  simp [Nat.multinomial_univ_three_eq_choose_mul_choose,
    coeff_zero_uniformKazhdanLusztigPolynomial, hchoose]
  ring

/-- The Kazhdan–Lusztig polynomials of uniform matroids of rank one and two are `1`. -/
theorem uniformKazhdanLusztigPolynomial_eq_one (hd : d ≠ 0) (hd' : d ≤ 2) :
    uniformKazhdanLusztigPolynomial m d = 1 := by
  have : NeZero d := ⟨hd⟩
  rw [uniformKazhdanLusztigPolynomial, Matroid.kazhdanLusztigPolynomial_eq_one_of_eRank_le_two]
  rw [Matroid.eRank_uniformOn]
  exact (min_le_right _ _).trans (by exact_mod_cast hd')

/-- For `d = 3, 4`, the Kazhdan–Lusztig polynomial of the uniform matroid `U_{d,m+d}` is
`P_{m,d} = 1 + ((m + d choose m + 1) - (m + d)) X`. It has degree at most one, and it is `1` for
`m = 0`. -/
theorem uniformKazhdanLusztigPolynomial_eq_one_add (hd : 3 ≤ d) (hd' : d ≤ 4) :
    uniformKazhdanLusztigPolynomial m d =
      1 + C (((m + d).choose (m + 1) : ℤ) - (m + d)) * X := by
  ext i
  obtain rfl | rfl | hi : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp [coeff_zero_uniformKazhdanLusztigPolynomial (show d ≠ 0 by omega)]
  · rw [coeff_one_uniformKazhdanLusztigPolynomial hd]
    simp [coeff_one]
  · rw [coeff_uniformKazhdanLusztigPolynomial_eq_zero (by omega) (by omega), coeff_add,
      coeff_C_mul]
    simp [coeff_one, coeff_X_of_ne_one (show i ≠ 1 by omega), show i ≠ 0 by omega]

/-- The matroid `U_{3,4}`, of rank three on four elements. -/
example : uniformKazhdanLusztigPolynomial 1 3 = 1 + 2 * X := by
  rw [uniformKazhdanLusztigPolynomial_eq_one_add le_rfl (by simp)]
  simp [Nat.choose]

/-- The matroid `U_{4,5}`, of rank four on five elements. -/
example : uniformKazhdanLusztigPolynomial 1 4 = 1 + 5 * X := by
  rw [uniformKazhdanLusztigPolynomial_eq_one_add (by simp) le_rfl]
  simp [Nat.choose]

end TauCeti
