/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Algebra.Order.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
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
three implies this condition by `Fin.sub_one_mul_sum_Iio_le_sub` and positivity of the
initial frequency. `rieszProduct_spectrum` supplies the strict windows needed to exclude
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

private def rieszWeight (u : ℂ) (d : Fin 3) : ℂ :=
  if d = 0 then conj u / 2 else if d = 1 then 1 else u / 2

private def rieszFrequency (k : ι → ℤ) (d : ι → Fin 3) : ℤ :=
  ∑ i, rieszDigit (d i) * k i

private def rieszAmplitude (u : ι → ℂ) (d : ι → Fin 3) : ℂ :=
  ∏ i, rieszWeight (u i) (d i)

private theorem riesz_factor_expansion (u : ℂ) (k : ℤ) (t : AddCircle (1 : ℝ)) :
    (1 + (u * AddCircle.fourier k t).re : ℂ) =
      ∑ d : Fin 3, rieszWeight u d * AddCircle.fourier (rieszDigit d * k) t := by
  rw [Fin.sum_univ_three]
  norm_num only [rieszDigit, rieszWeight, Fin.reduceEq, Fin.val_zero, Fin.val_one,
    Fin.val_two, Int.reduceSub, neg_one_mul, zero_mul, one_mul, ite_true, ite_false,
    AddCircle.fourier_zero, AddCircle.fourier_neg, mul_one]
  rw [Complex.re_eq_add_conj, map_mul]
  ring

open Classical in
private theorem rieszProduct_expansion (k : ι → ℤ) (u : ι → ℂ)
    (t : AddCircle (1 : ℝ)) :
    (rieszProduct k u t : ℂ) = ∑ d : ι → Fin 3,
      rieszAmplitude u d * AddCircle.fourier (rieszFrequency k d) t := by
  classical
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
  classical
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
    (hk : ∀ i, 0 < k i) (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j) :
    Function.Injective (rieszFrequency k) := by
  intro d e hde
  by_contra hne
  let s := Finset.univ.filter fun i ↦ d i ≠ e i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp (fun h ↦ hne (funext h))
    exact ⟨i, by simp [s, hi]⟩
  let j := s.max' hs
  have hj : d j ≠ e j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  let c : Fin n → ℤ := fun i ↦ rieszDigit (d i) - rieszDigit (e i)
  have hc (i : Fin n) : |c i| ≤ 2 := by
    dsimp [c, rieszDigit]
    rw [abs_le]
    omega
  have hcj : 1 ≤ |c j| := by
    have hj' : (d j).val ≠ (e j).val := fun h ↦ hj (Fin.ext h)
    have hne : c j ≠ 0 := by
      dsimp [c, rieszDigit]
      omega
    have := abs_pos.mpr hne
    omega
  have hzero (i : Fin n) (hi : j < i) : c i = 0 := by
    have hdi : d i = e i := by
      by_contra h
      have := s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (not_le_of_gt hi) this
    simp [c, hdi]
  have hsum : ∑ i, c i * k i = c j * k j + ∑ i ∈ Finset.Iio j, c i * k i := by
    rw [← Finset.sum_insert (f := fun i ↦ c i * k i) (by simp : j ∉ Finset.Iio j)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hji : j < i := by simpa using hi
    simp [hzero i hji]
  have hsum0 : ∑ i, c i * k i = 0 := by
    simpa [rieszFrequency, c, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hde
  have hb : |∑ i ∈ Finset.Iio j, c i * k i| ≤ 2 * ∑ i ∈ Finset.Iio j, k i := by
    calc
      _ ≤ ∑ i ∈ Finset.Iio j, |c i * k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iio j, 2 * k i := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_pos (hk i)]
        exact mul_le_mul_of_nonneg_right (hc i) (hk i).le
      _ = _ := (Finset.mul_sum ..).symm
  have heq : ∑ i ∈ Finset.Iio j, c i * k i = -(c j * k j) := by omega
  rw [heq, abs_neg, abs_mul, abs_of_pos (hk j)] at hb
  have := mul_le_mul_of_nonneg_right hcj (hk j).le
  have := hgap j
  linarith

private theorem fourierCoeff_rieszProduct_frequency {n : ℕ} {k : Fin n → ℤ}
    (hk : ∀ i, 0 < k i) (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (d : Fin n → Fin 3) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (rieszFrequency k d) =
      rieszAmplitude u d := by
  rw [fourierCoeff_rieszProduct_expansion, Finset.sum_eq_single d]
  · simp
  · intro e _ he
    have hne := (rieszFrequency_injective hk hgap).ne he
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
  have hk : ∀ i, 0 < k i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have : 0 ≤ ∑ j ∈ Finset.Iio i, k j :=
        Finset.sum_nonneg fun j hj ↦ (ih j (Finset.mem_Iio.mp hj)).le
      linarith [hgap i]
  let d : Fin n → Fin 3 := fun i ↦ ⟨(ε i + 1).toNat, by have := hε i; omega⟩
  have hd (i : Fin n) : rieszDigit (d i) = ε i := by
    have := hε i
    dsimp [rieszDigit, d]
    omega
  have hf : rieszFrequency k d = ∑ i, ε i * k i := by simp only [rieszFrequency, hd]
  rw [← hf, fourierCoeff_rieszProduct_frequency hk hgap]
  apply Finset.prod_congr rfl
  intro i _
  have hdi := hd i
  dsimp [rieszDigit] at hdi
  unfold rieszWeight
  split_ifs <;> simp_all <;> omega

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
  refine ⟨fun i ↦ rieszDigit (d i), fun i ↦ ?_, hf⟩
  have := (d i).isLt
  dsimp [rieszDigit]
  omega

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
theorem fourierCoeff_rieszProduct_pos {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (j : Fin n) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (k j) = u j / 2 := by
  simpa [Pi.single_apply, Finset.prod_ite_eq'] using
    fourierCoeff_rieszProduct_signed_sum hgap u (Pi.single j 1) (by
      intro i
      by_cases h : i = j <;> simp [h])

/-- The coefficient at a negative defining frequency is half the conjugate parameter. -/
@[simp]
theorem fourierCoeff_rieszProduct_neg {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    (u : Fin n → ℂ) (j : Fin n) :
    AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) (-k j) = conj (u j) / 2 := by
  simpa [Pi.single_apply, Finset.prod_ite_eq'] using
    fourierCoeff_rieszProduct_signed_sum hgap u (Pi.single j (-1)) (by
      intro i
      by_cases h : i = j <;> simp [h])

private theorem rieszFrequency_bounds {n : ℕ} {k : Fin n → ℤ}
    (hk : ∀ i, 0 < k i) (d : Fin n → Fin 3) (j : Fin n) (hj : d j ≠ 1)
    (hz : ∀ i, j < i → d i = 1) :
    k j - ∑ i ∈ Finset.Iio j, k i ≤ |rieszFrequency k d| ∧
      |rieszFrequency k d| ≤ k j + ∑ i ∈ Finset.Iio j, k i := by
  have hs : rieszFrequency k d = rieszDigit (d j) * k j +
      ∑ i ∈ Finset.Iio j, rieszDigit (d i) * k i := by
    unfold rieszFrequency
    rw [← Finset.sum_insert (f := fun i ↦ rieszDigit (d i) * k i) (by simp :
      j ∉ Finset.Iio j)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hji : j < i := by simpa using hi
    simp [hz i hji, rieszDigit]
  have hd : |rieszDigit (d j) * k j| = k j := by
    rw [abs_mul, abs_of_pos (hk j)]
    have he : |rieszDigit (d j)| = 1 := by
      have := (d j).isLt
      have hj' : (d j).val ≠ 1 := fun h ↦ hj (Fin.ext h)
      dsimp [rieszDigit]
      rcases (by omega : (d j : ℤ) - 1 = 1 ∨ (d j : ℤ) - 1 = -1) with he | he <;>
        simp [he]
    rw [he, one_mul]
  have hb : |∑ i ∈ Finset.Iio j, rieszDigit (d i) * k i| ≤ ∑ i ∈ Finset.Iio j, k i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hk i)]
    have hi : |rieszDigit (d i)| ≤ 1 := by
      have := (d i).isLt
      dsimp [rieszDigit]
      rw [abs_le]
      omega
    simpa using mul_le_mul_of_nonneg_right hi (hk i).le
  constructor
  · have h := abs_sub_abs_le_abs_sub (rieszDigit (d j) * k j) (rieszFrequency k d)
    have he : rieszDigit (d j) * k j - rieszFrequency k d =
        -(∑ i ∈ Finset.Iio j, rieszDigit (d i) * k i) := by rw [hs]; abel
    rw [he, abs_neg, hd] at h
    omega
  · have h := abs_add_le (rieszDigit (d j) * k j)
      (∑ i ∈ Finset.Iio j, rieszDigit (d i) * k i)
    rw [← hs, hd] at h
    omega

/-- Every nonzero spectral frequency lies within the sum of the preceding frequencies
of one of the defining frequencies. -/
theorem exists_near_frequency_of_fourierCoeff_rieszProduct_ne_zero {n : ℕ} {k : Fin n → ℤ}
    (hk : ∀ i, 0 < k i) (u : Fin n → ℂ) {m : ℤ} (hm0 : m ≠ 0)
    (hm : AddCircle.fourierCoeff (fun t ↦ (rieszProduct k u t : ℂ)) m ≠ 0) :
    ∃ j, k j - ∑ i ∈ Finset.Iio j, k i ≤ |m| ∧
      |m| ≤ k j + ∑ i ∈ Finset.Iio j, k i := by
  rw [fourierCoeff_rieszProduct_expansion] at hm
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hf : rieszFrequency k d = m := by by_contra h; simp [h] at hd
  let s := Finset.univ.filter fun i ↦ d i ≠ 1
  have hs : s.Nonempty := by
    by_contra h
    have he : ∀ i, d i = 1 := by simpa [s] using h
    have : rieszFrequency k d = 0 := by simp [rieszFrequency, he, rieszDigit]
    exact hm0 (hf.symm.trans this)
  let j := s.max' hs
  have hj : d j ≠ 1 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hz (i : Fin n) (hi : j < i) : d i = 1 := by
    by_contra h
    exact (not_le_of_gt hi) (s.le_max' i (by simp [s, h]))
  exact ⟨j, hf ▸ rieszFrequency_bounds hk d j hj hz⟩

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
    exists_near_frequency_of_fourierCoeff_rieszProduct_ne_zero hk u hm0 hm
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
