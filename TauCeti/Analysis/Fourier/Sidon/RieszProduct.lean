/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Algebra.Order.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Riesz products on the circle

The product of the factors `1 + Re (uⱼ eₖⱼ)` is nonnegative when `‖uⱼ‖ ≤ 1`.
For sufficiently separated positive frequencies it has integral one, prescribed Fourier
coefficients at the frequencies `±kⱼ`, and no spectrum outside the signed frequency sums.
These products provide positive interpolation measures for lacunary trigonometric systems.

The coefficient formulas assume `2 ∑_{i < j} kᵢ < kⱼ`. A successive ratio of at least
three implies this condition by `Fin.two_mul_sum_Iio_lt_of_three_le` and positivity
of the initial frequency. `rieszProduct_spectrum` supplies the strict windows needed to exclude
frequencies from other lacunary classes; that support bound does not require uniqueness
of the signed sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.5, pp. 43–45.
-/

public noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The finite Riesz product with integer frequencies `k` and complex parameters `u`,
on the period-one circle. -/
def rieszProduct (k : ι → ℤ) (u : ι → ℂ) (t : AddCircle (1 : ℝ)) : ℝ :=
  ∏ i, (1 + (u i * AddCircle.fourier (k i) t).re)

/-- The defining product formula for a finite Riesz product. -/
theorem rieszProduct_def (k : ι → ℤ) (u : ι → ℂ) (t : AddCircle (1 : ℝ)) :
    rieszProduct k u t = ∏ i, (1 + (u i * AddCircle.fourier (k i) t).re) := (rfl)

/-- A finite Riesz product is continuous. -/
@[fun_prop]
theorem continuous_rieszProduct (k : ι → ℤ) (u : ι → ℂ) :
    Continuous (rieszProduct k u) := by
  unfold rieszProduct
  fun_prop

/-- Parameters in the closed unit disk give a nonnegative Riesz product. -/
theorem rieszProduct_nonneg (k : ι → ℤ) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1)
    (t : AddCircle (1 : ℝ)) : 0 ≤ rieszProduct k u t := by
  apply Finset.prod_nonneg
  intro i _
  have h := Complex.abs_re_le_norm (u i * AddCircle.fourier (k i) t)
  have hn : ‖u i * AddCircle.fourier (k i) t‖ ≤ 1 := by
    simpa [norm_mul, AddCircle.fourier_apply] using hu i
  linarith [neg_abs_le (u i * AddCircle.fourier (k i) t).re]

private def rieszDigit (d : Fin 3) : ℤ := (d : ℕ) - 1

private theorem rieszDigit_bounds (d : Fin 3) : -1 ≤ rieszDigit d ∧ rieszDigit d ≤ 1 := by
  have := d.isLt
  dsimp [rieszDigit]
  omega

private theorem abs_rieszDigit_le_one (d : Fin 3) : |rieszDigit d| ≤ 1 :=
  abs_le.mpr (rieszDigit_bounds d)

private def rieszWeight (u : ℂ) (d : Fin 3) : ℂ :=
  if d = 0 then conj u / 2 else if d = 1 then 1 else u / 2

private def rieszFrequency (k : ι → ℤ) (d : ι → Fin 3) : ℤ :=
  ∑ i, rieszDigit (d i) * k i

private def rieszAmplitude (u : ι → ℂ) (d : ι → Fin 3) : ℂ :=
  ∏ i, rieszWeight (u i) (d i)

private theorem riesz_factor_expansion (u : ℂ) (k : ℤ) (t : AddCircle (1 : ℝ)) :
    (1 + (u * AddCircle.fourier k t).re : ℂ) =
      ∑ d : Fin 3, rieszWeight u d * AddCircle.fourier (rieszDigit d * k) t := by
  calc
    _ = conj u / 2 * conj (AddCircle.fourier k t) + 1 + u / 2 * AddCircle.fourier k t := by
      rw [Complex.re_eq_add_conj, map_mul]
      ring
    _ = _ := by
      simp [rieszDigit, rieszWeight, Fin.sum_univ_three, AddCircle.fourier_neg,
        AddCircle.fourier_zero, -Complex.mul_re, -AddCircle.fourier_apply]

open Classical in
private theorem rieszProduct_expansion (k : ι → ℤ) (u : ι → ℂ)
    (t : AddCircle (1 : ℝ)) :
    (rieszProduct k u t : ℂ) = ∑ d : ι → Fin 3,
      rieszAmplitude u d * AddCircle.fourier (rieszFrequency k d) t := by
  simp only [rieszProduct, Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_one]
  simp_rw [riesz_factor_expansion, Fintype.prod_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  unfold rieszFrequency
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, AddCircle.fourier_add, ih]

open Classical in
private theorem fourierCoeff_rieszProduct_expansion (k : ι → ℤ) (u : ι → ℂ) (m : ℤ) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) m =
      ∑ d : ι → Fin 3, if rieszFrequency k d = m then rieszAmplitude u d else 0 := by
  have he := funext (rieszProduct_expansion k u)
  rw [he]
  have hs : (fun t : AddCircle (1 : ℝ) ↦ ∑ d : ι → Fin 3,
      rieszAmplitude u d * AddCircle.fourier (rieszFrequency k d) t) =
      ∑ d : ι → Fin 3, fun t ↦ rieszAmplitude u d *
        AddCircle.fourier (rieszFrequency k d) t := by
        ext t
        simp only [Finset.sum_apply]
  rw [hs, AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply, AddCircle.fourierCoeff_const_mul,
      AddCircle.fourierCoeff_fourier, Pi.single_apply, mul_ite, mul_one, mul_zero, eq_comm]
  · intro d _
    exact (continuous_const.mul (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem rieszFrequency_injective {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j) :
    Function.Injective (rieszFrequency k) := by
  intro d e hde
  have he := Fin.eq_of_sum_mul_eq_of_two_mul_sum_Iio_lt hgap
    (fun i ↦ abs_rieszDigit_le_one (d i)) (fun i ↦ abs_rieszDigit_le_one (e i)) hde
  funext i
  have hi := congrFun he i
  apply Fin.ext
  dsimp [rieszDigit] at hi
  omega

private theorem fourierCoeff_rieszProduct_frequency {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (d : Fin n → Fin 3) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (rieszFrequency k d) =
      rieszAmplitude u d := by
  rw [fourierCoeff_rieszProduct_expansion, Finset.sum_eq_single d]
  · simp
  · intro e _ he
    have hne := (rieszFrequency_injective hgap).ne he
    simp only [hne, ite_false]
  · simp

/-- For separated positive frequencies, every signed frequency sum has its expected
Fourier coefficient: zero digits contribute one and nonzero digits contribute `uᵢ/2`
or its conjugate. -/
theorem fourierCoeff_rieszProduct_signed_sum {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (ε : Fin n → ℤ) (hε : ∀ i, -1 ≤ ε i ∧ ε i ≤ 1) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (∑ i, ε i * k i) =
      ∏ i, if ε i = 0 then 1 else if ε i = 1 then u i / 2 else conj (u i) / 2 := by
  let d : Fin n → Fin 3 := fun i ↦ ⟨(ε i + 1).toNat, by have := hε i; omega⟩
  have hd (i : Fin n) : rieszDigit (d i) = ε i := by
    have := hε i
    dsimp [rieszDigit, d]
    omega
  have hf : rieszFrequency k d = ∑ i, ε i * k i := by simp only [rieszFrequency, hd]
  rw [← hf, fourierCoeff_rieszProduct_frequency hgap]
  apply Finset.prod_congr rfl
  intro i _
  have hi : ε i = -1 ∨ ε i = 0 ∨ ε i = 1 := by have := hε i; omega
  rcases hi with hi | hi | hi
  · have hdi : d i = 0 := by apply Fin.ext; have := hd i; dsimp [rieszDigit] at this; omega
    simp [rieszWeight, hdi, hi]
  · have hdi : d i = 1 := by apply Fin.ext; have := hd i; dsimp [rieszDigit] at this; omega
    simp [rieszWeight, hdi, hi]
  · have hdi : d i = 2 := by apply Fin.ext; have := hd i; dsimp [rieszDigit] at this; omega
    simp [rieszWeight, hdi, hi]

/-- Every nonzero Fourier coefficient of a Riesz product is a signed sum of the
original frequencies. No separation or size assumption on the parameters is needed. -/
theorem exists_signed_sum_of_fourierCoeff_rieszProduct_ne_zero (k : ι → ℤ)
    (u : ι → ℂ) {m : ℤ}
    (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) m ≠ 0) :
    ∃ ε : ι → ℤ, (∀ i, -1 ≤ ε i ∧ ε i ≤ 1) ∧ ∑ i, ε i * k i = m := by
  classical
  rw [fourierCoeff_rieszProduct_expansion] at hm
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hf : rieszFrequency k d = m := by by_contra h; simp [h] at hd
  exact ⟨fun i ↦ rieszDigit (d i), fun i ↦ rieszDigit_bounds (d i), hf⟩

/-- A Riesz product at separated positive frequencies has constant Fourier coefficient one. -/
@[simp]
theorem fourierCoeff_rieszProduct_zero {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) 0 = 1 := by
  simpa using fourierCoeff_rieszProduct_signed_sum hgap u (fun _ ↦ 0) (by simp)

/-- The Haar integral of a Riesz product at separated positive frequencies is one. -/
theorem integral_rieszProduct {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) :
    ∫ t, rieszProduct k u t ∂AddCircle.haarAddCircle = 1 := by
  have h := fourierCoeff_rieszProduct_zero hgap u
  simp only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul,
    integral_complex_ofReal] at h
  exact_mod_cast h

/-- The coefficient at a positive defining frequency is half its parameter. -/
@[simp]
theorem fourierCoeff_rieszProduct_freq {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (j : Fin n) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (k j) = u j / 2 := by
  simpa [Pi.single_apply, Finset.prod_ite_eq'] using
    fourierCoeff_rieszProduct_signed_sum hgap u (Pi.single j 1) (by
      intro i
      by_cases h : i = j <;> simp [h])

/-- The coefficient at a negative defining frequency is half the conjugate parameter. -/
@[simp]
theorem fourierCoeff_rieszProduct_neg_freq {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (j : Fin n) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (-k j) = conj (u j) / 2 := by
  simpa [Pi.single_apply, Finset.prod_ite_eq'] using
    fourierCoeff_rieszProduct_signed_sum hgap u (Pi.single j (-1)) (by
      intro i
      by_cases h : i = j <;> simp [h])

/-- Every nonzero spectral frequency lies within the sum of the preceding frequencies
of one of the defining frequencies. -/
theorem exists_near_frequency_of_fourierCoeff_rieszProduct_ne_zero {n : ℕ} {k : Fin n → ℤ}
    (hk : ∀ i, 0 ≤ k i) (u : Fin n → ℂ) {m : ℤ} (hm0 : m ≠ 0)
    (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) m ≠ 0) :
    ∃ j, k j - ∑ i ∈ Finset.Iio j, k i ≤ |m| ∧
      |m| ≤ k j + ∑ i ∈ Finset.Iio j, k i := by
  obtain ⟨ε, hε, hf⟩ := exists_signed_sum_of_fourierCoeff_rieszProduct_ne_zero k u hm
  let s := Finset.univ.filter fun i ↦ ε i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    have he : ∀ i, ε i = 0 := by simpa [s] using h
    exact hm0 (by simpa [he] using hf.symm)
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image id hs
  have hjne : ε j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hjabs : |ε j| = 1 := by
    have := abs_le.mpr (hε j)
    have := abs_pos.mpr hjne
    omega
  have hz (i : Fin n) (hi : j < i) : ε i = 0 := by
    by_contra h
    exact (not_le_of_gt hi) (hmax i (by simp [s, h]))
  exact ⟨j, hf ▸ Fin.abs_sum_mul_bounds_of_forall_gt_eq_zero hk
    (fun i ↦ abs_le.mpr (hε i)) j hjabs hz⟩

/-- The nonzero spectrum of a sufficiently lacunary Riesz product lies in the strict
windows `(kⱼ/A, A kⱼ)`. The strictness includes the boundary value of the ratio bound. -/
theorem rieszProduct_spectrum {n : ℕ} {k : Fin (n + 1) → ℤ}
    (hk0 : 0 < k 0) {A B : ℝ} (hA : 1 < A)
    (hB : (2 * A - 1) / (A - 1) ≤ B)
    (hlac : ∀ i : Fin n, B * (k i.castSucc : ℝ) ≤ k i.succ)
    (u : Fin (n + 1) → ℂ) {m : ℤ} (hm0 : m ≠ 0)
    (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) m ≠ 0) :
    ∃ j, (k j : ℝ) / A < |(m : ℝ)| ∧ |(m : ℝ)| < A * k j := by
  have hBpos : 0 < B := by
    have : 1 < (2 * A - 1) / (A - 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hk : ∀ i, 0 < k i := by
    intro i
    induction i using Fin.induction with
    | zero => exact hk0
    | succ i ih =>
      have hi : (0 : ℝ) < k i.castSucc := by exact_mod_cast ih
      have := (mul_pos hBpos hi).trans_le (hlac i)
      exact_mod_cast this
  obtain ⟨j, hjl, hju⟩ :=
    exists_near_frequency_of_fourierCoeff_rieszProduct_ne_zero (fun i ↦ (hk i).le) u hm0 hm
  have hsum := Fin.sub_one_mul_sum_Iio_le_sub (fun i ↦ (k i : ℝ)) hlac j
  have hk0' : (0 : ℝ) < k 0 := by exact_mod_cast hk0
  have hS : (0 : ℝ) ≤ ∑ i ∈ Finset.Iio j, (k i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ by exact_mod_cast (hk i).le
  have hB' : 2 * A - 1 ≤ B * (A - 1) := (div_le_iff₀ (by linarith)).mp hB
  have hs : (B - 1) * (∑ i ∈ Finset.Iio j, (k i : ℝ)) < k j := by
    exact lt_of_le_of_lt hsum (by linarith)
  have hjl' : (k j : ℝ) - ∑ i ∈ Finset.Iio j, (k i : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast hjl
  have hju' : |(m : ℝ)| ≤ (k j : ℝ) + ∑ i ∈ Finset.Iio j, (k i : ℝ) := by
    exact_mod_cast hju
  have hsA : A * (∑ i ∈ Finset.Iio j, (k i : ℝ)) < (A - 1) * k j := by
    have hscaled := mul_lt_mul_of_pos_left hs (by linarith : 0 < A - 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hB') hS]
  refine ⟨j, (div_lt_iff₀ (by linarith)).mpr ?_, ?_⟩
  · nlinarith
  · nlinarith

end TauCeti
