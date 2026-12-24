/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.Ring.Lacunary
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.Pairing

/-!
# Finite Riesz products on the circle

For a finite set `s` of integer frequencies and complex parameters `u k`, the Riesz product
`∏_{k ∈ s} (1 + Re (u k e_k(t)))` on the period-one circle is a trigonometric polynomial whose
spectrum consists of the signed sums `∑_{k ∈ s} ε k * k` with digits `ε k ∈ {-1, 0, 1}`.
It is nonnegative when every `‖u k‖ ≤ 1`.

If every `k ∈ s` exceeds twice the sum of the smaller elements of `s`, the signed sums are
distinct. Then the product has integral one and Fourier coefficients `u k / 2` at `k` and
`conj (u k) / 2` at `-k`: it is a probability density interpolating the prescribed values
`u k` at the frequencies of `s`. If moreover `s` is a set of positive integers with ratio at
least `B ≥ (2A - 1) / (A - 1)` between any two of its elements, for some `A > 1`, then every
nonzero frequency of the product lies in one of the windows `(k / A, A * k)`, `k ∈ s`. These
products are the positive interpolating measures behind the Sidon property of lacunary
sequences.

## Main results

* `TauCeti.rieszProduct`: the finite Riesz product, as a real-valued function on the circle.
* `TauCeti.rieszProduct_nonneg`: nonnegativity for parameters in the closed unit disk.
* `TauCeti.exists_sum_mul_eq_of_fourierCoeff_rieszProduct_ne_zero`: the spectrum consists of
  signed sums of the frequencies.
* `TauCeti.fourierCoeff_rieszProduct_sum_mul`: the coefficient at each signed sum of separated
  frequencies.
* `TauCeti.two_mul_sum_filter_lt_lt_of_lacunary`: lacunary frequencies are separated.
* `TauCeti.integral_rieszProduct`, `TauCeti.fourierCoeff_rieszProduct_of_mem`,
  `TauCeti.fourierCoeff_rieszProduct_neg_of_mem`: mass one and the coefficients at `±k`.
* `TauCeti.exists_div_lt_abs_and_abs_lt_mul_of_fourierCoeff_rieszProduct_ne_zero`: the
  lacunary spectral windows.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.5, pp. 43–45.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace TauCeti

/-- The finite Riesz product `∏_{k ∈ s} (1 + Re (u k e_k(t)))` on the period-one circle, with
frequencies in the finite set `s ⊆ ℤ` and complex parameters `u k`. -/
def rieszProduct (s : Finset ℤ) (u : ℤ → ℂ) (t : AddCircle (1 : ℝ)) : ℝ :=
  ∏ k ∈ s, (1 + (u k * AddCircle.fourier k t).re)

/-- The defining product formula of a finite Riesz product. -/
theorem rieszProduct_apply (s : Finset ℤ) (u : ℤ → ℂ) (t : AddCircle (1 : ℝ)) :
    rieszProduct s u t = ∏ k ∈ s, (1 + (u k * AddCircle.fourier k t).re) := (rfl)

/-- The Riesz product without frequencies is the constant one. -/
@[simp]
theorem rieszProduct_empty (u : ℤ → ℂ) : rieszProduct ∅ u = 1 := by
  funext t
  simp [rieszProduct_apply]

/-- Adding a frequency multiplies the Riesz product by its factor. -/
theorem rieszProduct_insert {s : Finset ℤ} {k : ℤ} (hk : k ∉ s) (u : ℤ → ℂ)
    (t : AddCircle (1 : ℝ)) :
    rieszProduct (insert k s) u t =
      (1 + (u k * AddCircle.fourier k t).re) * rieszProduct s u t := by
  simp only [rieszProduct_apply, prod_insert hk]

/-- A finite Riesz product is continuous. -/
@[fun_prop]
theorem continuous_rieszProduct (s : Finset ℤ) (u : ℤ → ℂ) : Continuous (rieszProduct s u) := by
  simp only [funext (rieszProduct_apply s u)]
  fun_prop

/-- Parameters in the closed unit disk give a nonnegative Riesz product. -/
theorem rieszProduct_nonneg {s : Finset ℤ} {u : ℤ → ℂ} (hu : ∀ k ∈ s, ‖u k‖ ≤ 1)
    (t : AddCircle (1 : ℝ)) : 0 ≤ rieszProduct s u t := by
  rw [rieszProduct_apply]
  refine prod_nonneg fun k hk ↦ ?_
  have hn : ‖u k * AddCircle.fourier k t‖ ≤ 1 := by
    simpa [norm_mul, AddCircle.fourier_apply] using hu k hk
  linarith [neg_abs_le (u k * AddCircle.fourier k t).re,
    (Complex.abs_re_le_norm (u k * AddCircle.fourier k t)).trans hn]

/-- The weight of the digit `d ∈ {-1, 0, 1}` in the expansion of one factor `1 + Re (u e_k)`. -/
private def rieszWeight (u : ℂ) (d : ℤ) : ℂ :=
  if d = 0 then 1 else if d = 1 then u / 2 else conj u / 2

private theorem ofReal_one_add_re_mul_fourier (u : ℂ) (k : ℤ) (t : AddCircle (1 : ℝ)) :
    ((1 + (u * AddCircle.fourier k t).re : ℝ) : ℂ) =
      ∑ d ∈ ({-1, 0, 1} : Finset ℤ), rieszWeight u d * AddCircle.fourier (d * k) t := by
  calc
    _ = conj u / 2 * conj (AddCircle.fourier k t) + 1 + u / 2 * AddCircle.fourier k t := by
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj, map_mul]
      ring
    _ = _ := by
      simp [rieszWeight, AddCircle.fourier_neg, AddCircle.fourier_zero, -AddCircle.fourier_apply]
      ring

/-- The expansion of a Riesz product into characters, indexed by the digit functions on `s`. -/
private theorem ofReal_rieszProduct_eq_sum (s : Finset ℤ) (u : ℤ → ℂ) (t : AddCircle (1 : ℝ)) :
    (rieszProduct s u t : ℂ) =
      ∑ x ∈ Fintype.piFinset fun _ : s ↦ ({-1, 0, 1} : Finset ℤ),
        (∏ i : s, rieszWeight (u i) (x i)) * AddCircle.fourier (∑ i, x i * (i : ℤ)) t := by
  rw [rieszProduct_apply, Complex.ofReal_prod]
  simp_rw [ofReal_one_add_re_mul_fourier]
  rw [← prod_coe_sort s, prod_univ_sum]
  exact sum_congr rfl fun x _ ↦ by rw [prod_mul_distrib, prod_fourier_apply]

/-- The Fourier coefficients of a Riesz product, indexed by the digit functions on `s`. -/
private theorem fourierCoeff_rieszProduct_eq_sum (s : Finset ℤ) (u : ℤ → ℂ) (m : ℤ) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) m =
      ∑ x ∈ Fintype.piFinset fun _ : s ↦ ({-1, 0, 1} : Finset ℤ),
        if ∑ i, x i * (i : ℤ) = m then ∏ i : s, rieszWeight (u i) (x i) else 0 := by
  rw [funext (ofReal_rieszProduct_eq_sum s u), ← Finset.sum_fn, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_mul,
      AddCircle.fourierCoeff_fourier, Pi.single_apply, mul_ite, mul_one, mul_zero, eq_comm]
  · exact fun x _ ↦ (continuous_const.mul (AddCircle.fourier _).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sum_extend_val_mul {s : Finset ℤ} (x : s → ℤ) :
    ∑ k ∈ s, Function.extend Subtype.val x 0 k * k = ∑ i, x i * (i : ℤ) := by
  rw [← sum_coe_sort s]
  simp only [Subtype.val_injective.extend_apply]

private theorem extend_val_apply_of_mem {s : Finset ℤ} (x : s → ℤ) {k : ℤ} (hk : k ∈ s) :
    Function.extend Subtype.val x 0 k = x ⟨k, hk⟩ :=
  Subtype.val_injective.extend_apply x 0 ⟨k, hk⟩

private theorem abs_le_one_of_mem_digits {d : ℤ} (hd : d ∈ ({-1, 0, 1} : Finset ℤ)) :
    |d| ≤ 1 := by
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> simp

/-- Every frequency with a nonzero Fourier coefficient of a Riesz product is a signed sum of the
frequencies with digits in `{-1, 0, 1}`. -/
theorem exists_sum_mul_eq_of_fourierCoeff_rieszProduct_ne_zero {s : Finset ℤ} {u : ℤ → ℂ}
    {m : ℤ} (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) m ≠ 0) :
    ∃ ε : ℤ → ℤ, (∀ k ∈ s, |ε k| ≤ 1) ∧ ∑ k ∈ s, ε k * k = m := by
  rw [fourierCoeff_rieszProduct_eq_sum] at hm
  obtain ⟨x, hx, hxm⟩ := exists_ne_zero_of_sum_ne_zero hm
  refine ⟨Function.extend Subtype.val x 0, fun k hk ↦ ?_, ?_⟩
  · rw [extend_val_apply_of_mem x hk]
    exact abs_le_one_of_mem_digits (Fintype.mem_piFinset.1 hx ⟨k, hk⟩)
  · rw [sum_extend_val_mul]
    by_contra h
    exact hxm (ite_eq_right h)

/-- **Fourier coefficients of a Riesz product.** If every frequency exceeds twice the sum of the
smaller ones, the coefficient at a signed sum `∑_{k ∈ s} ε k * k` with digits in `{-1, 0, 1}`
is the product of `1` over the zero digits, `u k / 2` over the digits `1` and `conj (u k) / 2`
over the digits `-1`. -/
theorem fourierCoeff_rieszProduct_sum_mul {s : Finset ℤ}
    (hs : ∀ k ∈ s, 2 * ∑ i ∈ s with i < k, i < k) (u : ℤ → ℂ) {ε : ℤ → ℤ}
    (hε : ∀ k ∈ s, |ε k| ≤ 1) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) (∑ k ∈ s, ε k * k) =
      ∏ k ∈ s, if ε k = 0 then 1 else if ε k = 1 then u k / 2 else conj (u k) / 2 := by
  classical
  let x₀ : s → ℤ := fun i ↦ ε i
  have hx₀ : x₀ ∈ Fintype.piFinset fun _ : s ↦ ({-1, 0, 1} : Finset ℤ) := by
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    have := abs_le.1 (hε i i.property)
    simp only [x₀, mem_insert, mem_singleton]
    omega
  have hsum : ∑ i, x₀ i * (i : ℤ) = ∑ k ∈ s, ε k * k := sum_coe_sort s fun k ↦ ε k * k
  rw [fourierCoeff_rieszProduct_eq_sum, sum_eq_single_of_mem x₀ hx₀, ite_eq_left hsum,
    ← prod_coe_sort s]
  · simp only [rieszWeight, x₀]
  · intro x hx hne
    rw [ite_eq_right]
    intro hxs
    -- Separated signed sums determine their digits.
    have hEq := eqOn_of_sum_mul_eq_sum_mul (f := fun k ↦ k)
      (ε := Function.extend Subtype.val x 0) hs
      (fun k hk ↦ by
        rw [extend_val_apply_of_mem x hk]
        exact abs_le_one_of_mem_digits (Fintype.mem_piFinset.1 hx ⟨k, hk⟩))
      hε (by rw [sum_extend_val_mul, hxs])
    exact hne (funext fun i ↦ by
      simpa [extend_val_apply_of_mem x i.property, x₀] using hEq i.property)

/-- A Riesz product with separated frequencies has constant Fourier coefficient one. -/
@[simp]
theorem fourierCoeff_rieszProduct_zero {s : Finset ℤ}
    (hs : ∀ k ∈ s, 2 * ∑ i ∈ s with i < k, i < k) (u : ℤ → ℂ) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) 0 = 1 := by
  simpa using fourierCoeff_rieszProduct_sum_mul hs u (ε := 0) (by simp)

/-- The Haar integral of a Riesz product with separated frequencies is one. -/
theorem integral_rieszProduct {s : Finset ℤ} (hs : ∀ k ∈ s, 2 * ∑ i ∈ s with i < k, i < k)
    (u : ℤ → ℂ) : ∫ t, rieszProduct s u t ∂AddCircle.haarAddCircle = 1 := by
  have h := fourierCoeff_rieszProduct_zero hs u
  rw [fourierCoeff_zero_eq_integral, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The coefficient of a Riesz product with separated frequencies at a frequency `k ∈ s` is
`u k / 2`. -/
theorem fourierCoeff_rieszProduct_of_mem {s : Finset ℤ}
    (hs : ∀ k ∈ s, 2 * ∑ i ∈ s with i < k, i < k) (u : ℤ → ℂ) {k : ℤ} (hk : k ∈ s) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) k = u k / 2 := by
  have h := fourierCoeff_rieszProduct_sum_mul hs u (ε := Pi.single k 1) fun i _ ↦ by
    by_cases hi : i = k <;> simp [hi]
  have hsum : ∑ i ∈ s, (Pi.single k 1 : ℤ → ℤ) i * i = k := by
    simp [Pi.single_apply, hk]
  rw [hsum] at h
  rw [h, prod_eq_single_of_mem k hk fun i _ hik ↦ by simp [hik]]
  simp

/-- The coefficient of a Riesz product with separated frequencies at `-k` for a frequency
`k ∈ s` is `conj (u k) / 2`. -/
theorem fourierCoeff_rieszProduct_neg_of_mem {s : Finset ℤ}
    (hs : ∀ k ∈ s, 2 * ∑ i ∈ s with i < k, i < k) (u : ℤ → ℂ) {k : ℤ} (hk : k ∈ s) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) (-k) = conj (u k) / 2 := by
  have h := fourierCoeff_rieszProduct_sum_mul hs u (ε := Pi.single k (-1)) fun i _ ↦ by
    by_cases hi : i = k <;> simp [hi]
  have hsum : ∑ i ∈ s, (Pi.single k (-1) : ℤ → ℤ) i * i = -k := by
    simp [Pi.single_apply, hk]
  rw [hsum] at h
  rw [h, prod_eq_single_of_mem k hk fun i _ hik ↦ by simp [hik]]
  simp

/-- Positive integer frequencies with ratio at least `B ≥ 3` between any two of them are
separated: each exceeds twice the sum of the smaller ones. This turns the lacunarity hypothesis of
the spectral windows into the separation hypothesis of the coefficient formulas. -/
theorem two_mul_sum_filter_lt_lt_of_lacunary {s : Finset ℤ} (hpos : ∀ k ∈ s, 0 < k) {B : ℝ}
    (hB : 3 ≤ B) (hlac : ∀ i ∈ s, ∀ j ∈ s, i < j → B * i ≤ j) {k : ℤ} (hk : k ∈ s) :
    2 * ∑ i ∈ s with i < k, i < k := by
  have h := two_mul_sum_filter_lt_lt_of_three_le (f := ((↑) : ℤ → ℝ))
    (fun i hi ↦ Int.cast_pos.2 (hpos i hi)) hB hlac hk
  refine Int.cast_lt (R := ℝ).1 ?_
  push_cast
  exact h

/-- **Lacunary spectral windows.** Let `s` consist of positive integers with ratio at least `B`
between any two of its elements, where `B ≥ (2A - 1) / (A - 1)` for some `A > 1`. Then every
nonzero frequency `m` with a nonzero Fourier coefficient of a Riesz product over `s` satisfies
`k / A < |m| < A * k` for some `k ∈ s`. -/
theorem exists_div_lt_abs_and_abs_lt_mul_of_fourierCoeff_rieszProduct_ne_zero {s : Finset ℤ}
    {u : ℤ → ℂ} (hpos : ∀ k ∈ s, 0 < k) {A B : ℝ} (hA : 1 < A) (hB : (2 * A - 1) / (A - 1) ≤ B)
    (hlac : ∀ i ∈ s, ∀ j ∈ s, i < j → B * i ≤ j) {m : ℤ} (hm0 : m ≠ 0)
    (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct s u t : ℂ)) m ≠ 0) :
    ∃ k ∈ s, (k : ℝ) / A < |(m : ℝ)| ∧ |(m : ℝ)| < A * k := by
  classical
  obtain ⟨ε, hε, rfl⟩ := exists_sum_mul_eq_of_fourierCoeff_rieszProduct_ne_zero hm
  -- The largest frequency with a nonzero digit dominates the signed sum.
  have hD : (s.filter (ε · ≠ 0)).Nonempty := by
    by_contra hD
    refine hm0 (sum_eq_zero fun k hk ↦ ?_)
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hD
    rw [not_not.1 (hD hk), zero_mul]
  set y := (s.filter (ε · ≠ 0)).max' hD
  obtain ⟨hy, hεy⟩ := mem_filter.1 ((s.filter (ε · ≠ 0)).max'_mem hD)
  have hy1 : |ε y| = 1 := le_antisymm (hε y hy) (Int.one_le_abs hεy)
  rw [sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero hy fun x hx hyx ↦ by
    rw [not_not.1 fun hx' ↦ (not_le.2 hyx) (le_max' _ x (mem_filter.2 ⟨hx, hx'⟩)), zero_mul]]
  set S := ∑ x ∈ s with x < y, x
  have hT : |∑ x ∈ s with x < y, ε x * x| ≤ S := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx := (mem_filter.1 hx).1
    rw [abs_mul, abs_of_pos (hpos x hx)]
    exact mul_le_of_le_one_left (hpos x hx).le (hε x hx)
  have hyy : |ε y * y| = y := by rw [abs_mul, hy1, one_mul, abs_of_pos (hpos y hy)]
  have hlo : y - S ≤ |ε y * y + ∑ x ∈ s with x < y, ε x * x| := by
    have := abs_sub_abs_le_abs_sub (ε y * y) (-∑ x ∈ s with x < y, ε x * x)
    rw [abs_neg, hyy, sub_neg_eq_add] at this
    linarith
  have hhi : |ε y * y + ∑ x ∈ s with x < y, ε x * x| ≤ y + S :=
    (abs_add_le _ _).trans (by rw [hyy]; linarith)
  -- The lacunary geometric bound `(B - 1) * S < y`, read in `ℝ`.
  have hgap : (B - 1) * (S : ℝ) < y := by
    have h := sub_one_mul_sum_filter_lt_lt (f := ((↑) : ℤ → ℝ))
      (fun x hx ↦ Int.cast_pos.2 (hpos x hx)) hlac hy
    simpa [S] using h
  have hA1 : 0 < A - 1 := sub_pos.2 hA
  have hBA : 2 * A - 1 ≤ B * (A - 1) := (div_le_iff₀ hA1).1 hB
  have hS0 : (0 : ℝ) ≤ S := by
    exact_mod_cast sum_nonneg fun x hx ↦ (hpos x (mem_filter.1 hx).1).le
  have hlo' : (y : ℝ) - S ≤ |((ε y * y + ∑ x ∈ s with x < y, ε x * x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hlo
  have hhi' : |((ε y * y + ∑ x ∈ s with x < y, ε x * x : ℤ) : ℝ)| ≤ y + S := by
    rw [← Int.cast_abs]
    exact_mod_cast hhi
  refine ⟨y, hy, (div_lt_iff₀ (zero_lt_one.trans hA)).2 ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hgap hA1, mul_le_mul_of_nonneg_right hBA hS0]
  · nlinarith [mul_lt_mul_of_pos_left hgap hA1, mul_le_mul_of_nonneg_right hBA hS0]

end TauCeti
