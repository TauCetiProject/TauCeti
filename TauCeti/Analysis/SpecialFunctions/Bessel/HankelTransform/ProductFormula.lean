/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Normalized
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChuVandermonde
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# The product formula for the normalized Bessel function

For `ν > −1/2`, `x, y > 0` and real `t`,

`∫ 𝔧_ν(z t) D_ν(x, y, z) dm_ν(z) = 𝔧_ν(x t) 𝔧_ν(y t)`,

where `𝔧_ν` is the normalized Bessel function, `D_ν` the triangle kernel and `m_ν` the Hankel
measure. This is the identity by which the translation with kernel `D_ν` becomes multiplication
under the normalized Hankel transform.

The substitution `z² = x² + y² + 2xyu` carries `D_ν(x, y, ·) dm_ν` to the probability measure on
`(−1, 1)` with density proportional to `(1 − u²)^{ν − 1/2}`; geometrically, `z` is the third side of
the triangle with sides `x`, `y`, and `u` is minus the cosine of the angle between them. The mean of
`z^{2k}` for this measure is

`k! (ν + 1)_k ∑_{j + l = k} x^{2j} y^{2l} / (j! (ν + 1)_j l! (ν + 1)_l)`,

by the even moments of `u` and the Chu–Vandermonde sum. Since
`𝔧_ν(w) = ∑ₖ (−w²/4)^k / (k! (ν + 1)_k)`, integration term by term gives the Cauchy product of the
series of `𝔧_ν(x t)` and `𝔧_ν(y t)`. This avoids Gegenbauer's addition theorem, from which the
formula is usually derived, and does not need a separate argument at `ν = 0`.

## Main results

* `TauCeti.integral_besselJNormalized_mul_hankelTriangleKernel`: the product formula.

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  (4.8), p. 67 (with their `μ = ν + 1/2`).
* The statement is that of the theorem of the same name in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Hankel/Convolution.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Set
open scoped Nat Real

namespace TauCeti

/-! ### The substitution `z² = x² + y² + 2xyu` -/

/-- The law of `u`: the probability measure with density proportional to `(1 − u²)^{ν − 1/2}` on
`(−1, 1)`. -/
private def angleMeasure (ν : ℝ) : Measure ℝ :=
  (betaMeasure (ν + 1 / 2) (ν + 1 / 2)).map fun u ↦ -1 + 2 * u

/-- The law of `u` is a probability measure. -/
private theorem isProbabilityMeasure_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) :
    IsProbabilityMeasure (angleMeasure ν) := by
  have h : 0 < ν + 1 / 2 := by linarith
  have := isProbabilityMeasureBeta h h
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 this

/-- The law of `u` is carried by `(−1, 1)`. -/
private theorem ae_angleMeasure (ν : ℝ) : ∀ᵐ u ∂angleMeasure ν, u ∈ Ioo (-1 : ℝ) 1 := by
  rw [angleMeasure, Probability.betaMeasure_map_centered_eq_withDensity,
    withDensity_indicator measurableSet_Ioo]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- Integration against the law of `u`. -/
private theorem integral_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) (g : ℝ → ℂ) :
    ∫ u, g u ∂angleMeasure ν =
      ∫ u in Ioo (-1) 1, ((1 - u ^ 2) ^ (ν - 1 / 2) / beta (1 / 2) (ν + 1 / 2)) • g u := by
  have hβ : 0 < beta (1 / 2) (ν + 1 / 2) := beta_pos (by norm_num) (by linarith)
  rw [angleMeasure, Probability.betaMeasure_map_centered_eq_withDensity,
    withDensity_indicator measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg h1 _) hβ.le)]
  ring_nf

/-- The third side `z = √(x² + y² + 2xyu)` of the triangle with sides `x`, `y` and angle of cosine
`−u` between them. -/
private def side (x y u : ℝ) : ℝ := √(x ^ 2 + y ^ 2 + 2 * x * y * u)

/-- The radicand of `side` lies strictly between `(x − y)²` and `(x + y)²`. -/
private theorem abs_sub_sq_lt {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    |x - y| ^ 2 < x ^ 2 + y ^ 2 + 2 * x * y * u ∧
      x ^ 2 + y ^ 2 + 2 * x * y * u < (x + y) ^ 2 := by
  have hxy := mul_pos hx hy
  rw [sq_abs]
  constructor <;> nlinarith [hu.1, hu.2]

private theorem side_mem {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    side x y u ∈ Ioo |x - y| (x + y) :=
  ⟨Real.lt_sqrt_of_sq_lt (abs_sub_sq_lt hx hy hu).1,
    (Real.sqrt_lt' (by positivity)).2 (abs_sub_sq_lt hx hy hu).2⟩

private theorem side_sq (x y : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    side x y u ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y * u := by
  have h : 0 ≤ (1 - u ^ 2) * y ^ 2 :=
    mul_nonneg (by nlinarith [hu.1, hu.2]) (sq_nonneg y)
  exact Real.sq_sqrt (by linarith [sq_nonneg (x + u * y)])

private theorem image_side {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    side x y '' Ioo (-1) 1 = Ioo |x - y| (x + y) := by
  refine Subset.antisymm (image_subset_iff.2 fun u hu ↦ side_mem hx hy hu) fun z hz ↦ ?_
  have hz0 : 0 < z := (abs_nonneg _).trans_lt hz.1
  have hxy : 0 < 2 * x * y := by positivity
  have h1 : (x - y) ^ 2 < z ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos hz0]; exact hz.1)
  have h2 : z ^ 2 < (x + y) ^ 2 := pow_lt_pow_left₀ hz.2 hz0.le two_ne_zero
  refine ⟨(z ^ 2 - x ^ 2 - y ^ 2) / (2 * x * y), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hxy]; linarith
  · rw [div_lt_iff₀ hxy]; linarith
  · rw [side, mul_div_cancel₀ _ hxy.ne', ← Real.sqrt_sq hz0.le]
    congr 1
    rw [Real.sqrt_sq hz0.le]
    ring

/-- The kernel, the density of the Hankel measure and the derivative of the substitution combine
to the density of the law of `u`. -/
private theorem kernel_side {ν x y u : ℝ} (hν : -1 < ν) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    x * y / side x y u * (side x y u ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) *
        hankelTriangleKernel ν x y (side x y u) =
      (1 - u ^ 2) ^ (ν - 1 / 2) / beta (1 / 2) (ν + 1 / 2) := by
  have hz : 0 < side x y u := (abs_nonneg _).trans_lt (side_mem hx hy hu).1
  have hsq := side_sq x y hu
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  rw [hankelTriangleKernel_of_lt ν (side_mem hx hy hu)]
  generalize side x y u = z at hz hsq
  have hΓ := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hheron : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) =
      (2 * (x * y)) ^ 2 * (1 - u ^ 2) := by
    linear_combination (-z ^ 2 + x ^ 2 + y ^ 2 - 2 * x * y * u) * hsq
  have harea : (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1) =
      (x * y) ^ (2 * ν) / (x * y) * (2 / 2 ^ (2 * ν)) * (1 - u ^ 2) ^ (ν - 1 / 2) := by
    rw [hheron, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show 2 * (x * y) * √(1 - u ^ 2) / 4 = x * y / 2 * √(1 - u ^ 2) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hu2.le,
      Real.rpow_sub_one (by positivity), Real.div_rpow (by positivity) zero_le_two,
      show 1 / 2 * (2 * ν - 1) = ν - 1 / 2 by ring]
    field_simp
  have h2 : (2 : ℝ) ^ (3 * ν - 1) = 2 ^ ν * 2 ^ (2 * ν) / 2 := by
    rw [Real.rpow_sub_one two_ne_zero, ← Real.rpow_add two_pos]
    ring_nf
  have hz2 : z ^ (2 * ν + 1) = z ^ (2 * ν) * z := Real.rpow_add_one hz.ne' _
  have hxyz : (x * y * z) ^ (-2 * ν) = ((x * y) ^ (2 * ν) * z ^ (2 * ν))⁻¹ := by
    rw [neg_mul, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hz.le]
  rw [harea, h2, hz2, hxyz, beta, show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring,
    Real.Gamma_one_half_eq]
  field_simp

/-- **The triangle kernel as a mean over the angle**: integration against `D_ν(x, y, ·) dm_ν` is
the mean of the values at the third side `z`, `z² = x² + y² + 2xyu`. -/
private theorem integral_mul_hankelTriangleKernel {ν x y : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x)
    (hy : 0 < y) (g : ℝ → ℂ) :
    ∫ z, g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν =
      ∫ u, g (side x y u) ∂angleMeasure ν := by
  have hsub : Ioo |x - y| (x + y) ⊆ Ioi 0 := fun z hz ↦ (abs_nonneg _).trans_lt hz.1
  have hderiv (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      HasDerivWithinAt (side x y) (x * y / side x y u) (Ioo (-1) 1) u := by
    have h0 := (sq_nonneg _).trans_lt (abs_sub_sq_lt hx hy hu).1
    have h := ((((hasDerivAt_id u).const_mul (2 * x * y)).const_add (x ^ 2 + y ^ 2)).sqrt
      h0.ne').hasDerivWithinAt (s := Ioo (-1) 1)
    refine h.congr_deriv ?_
    rw [side, id_eq]
    field_simp
  have hinj : InjOn (side x y) (Ioo (-1) 1) := fun u hu v hv h ↦ by
    have h' := congrArg (· ^ 2) h
    simp only [side_sq x y hu, side_sq x y hv, add_right_inj] at h'
    exact mul_left_cancel₀ (by positivity) h'
  rw [integral_hankelMeasure (by linarith), setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi hsub fun z hz ↦ by simp [hankelTriangleKernel_of_not ν hz.2],
    ← image_side hx hy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    integral_angleMeasure hν]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hz : 0 < side x y u := (abs_nonneg _).trans_lt (side_mem hx hy hu).1
  simp only [← kernel_side (show -1 < ν by linarith) hx hy hu, real_smul,
    abs_of_pos (div_pos (mul_pos hx hy) hz)]
  push_cast
  ring

/-! ### The moments of the third side -/

/-- The even moments of `u`: `(2i)! / (4^i i! (ν + 1)_i)`. -/
private theorem integral_pow_two_mul_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) (i : ℕ) :
    ∫ u, u ^ (2 * i) ∂angleMeasure ν =
      ((2 * i)! : ℝ) / (4 ^ i * i ! * (ascPochhammer ℝ i).eval (ν + 1)) := by
  have hpos : 0 < ν + 1 / 2 := by linarith
  have h := Probability.integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure (r := 0) hpos
    (by linarith) (2 * i)
  simp only [Real.rpow_zero, mul_one, even_two_mul, ↓reduceIte, add_zero] at h
  have hΓ := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hΓ' := Real.Gamma_pos_of_pos hpos
  have hp := ascPochhammer_pos i (ν + 1) (by linarith)
  have hg := Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul (x := ν + 1)
    (fun m h ↦ by linarith [m.cast_nonneg (α := ℝ)]) i
  rw [angleMeasure, h, beta, beta,
    show (((2 * i : ℕ) : ℝ) + 1) / 2 = i + 1 / 2 by push_cast; ring,
    show (i : ℝ) + 1 / 2 + (ν + 1 / 2) = ν + 1 + i by ring,
    show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring, hg, Real.Gamma_nat_add_half_eq_factorial,
    Real.Gamma_one_half_eq]
  generalize Real.Gamma (ν + 1 / 2) = G at hΓ'
  field_simp

/-- The odd moments of `u` vanish. -/
private theorem integral_pow_angleMeasure_of_not_even {ν : ℝ} (hν : -1 / 2 < ν) {m : ℕ}
    (hm : ¬Even m) : ∫ u, u ^ m ∂angleMeasure ν = 0 := by
  have h := Probability.integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure (r := 0)
    (show 0 < ν + 1 / 2 by linarith) (by linarith) m
  simpa only [angleMeasure, Real.rpow_zero, mul_one, hm, ↓reduceIte] using h

private theorem integrable_pow_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) (m : ℕ) :
    Integrable (fun u ↦ u ^ m) (angleMeasure ν) := by
  have h := (Probability.integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff (r := 0)
    (show 0 < ν + 1 / 2 by linarith) m).2 (by linarith)
  simpa only [angleMeasure, Real.rpow_zero, mul_one] using h

/-- The even part of the binomial expansion, integrated term by term. -/
private theorem integral_add_mul_pow_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) (P Q : ℝ) (k : ℕ) :
    ∫ u, (P + Q * u) ^ k ∂angleMeasure ν =
      ∑ i ∈ Finset.range (k / 2 + 1), Q ^ (2 * i) * P ^ (k - 2 * i) * k.choose (2 * i) *
        ((2 * i)! / (4 ^ i * i ! * (ascPochhammer ℝ i).eval (ν + 1))) := by
  have hexp (u : ℝ) : (P + Q * u) ^ k =
      ∑ m ∈ Finset.range (k + 1), Q ^ m * P ^ (k - m) * k.choose m * u ^ m := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp only [hexp]
  rw [integral_finsetSum _ fun m _ ↦ (integrable_pow_angleMeasure hν m).const_mul _]
  simp only [integral_const_mul]
  symm
  refine Finset.sum_of_injOn (2 * ·) (fun _ _ _ _ h ↦ by simpa using h) (fun i hi ↦ ?_)
    (fun m hm hm' ↦ ?_) fun i _ ↦ by rw [integral_pow_two_mul_angleMeasure hν]
  · simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
    omega
  · rw [integral_pow_angleMeasure_of_not_even hν, mul_zero]
    rintro ⟨i, rfl⟩
    refine hm' ⟨i, ?_, two_mul i⟩
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range] at hm ⊢
    omega

/-- **The moments of `z²`**: the mean of `(x² + y² + 2xyu)^k` over the angle is
`∑_{j + l = k} k! (ν + 1)_k / (j! (ν + 1)_j l! (ν + 1)_l) x^{2j} y^{2l}`. -/
private theorem integral_sq_side_pow_angleMeasure {ν : ℝ} (hν : -1 / 2 < ν) (x y : ℝ) (k : ℕ) :
    ∫ u, (x ^ 2 + y ^ 2 + 2 * x * y * u) ^ k ∂angleMeasure ν =
      k ! * (ascPochhammer ℝ k).eval (ν + 1) * ∑ p ∈ Finset.antidiagonal k,
        (x ^ 2) ^ p.1 / (p.1 ! * (ascPochhammer ℝ p.1).eval (ν + 1)) *
          ((y ^ 2) ^ p.2 / (p.2 ! * (ascPochhammer ℝ p.2).eval (ν + 1))) := by
  have hb : 0 < ν + 1 := by linarith
  let G (j l i : ℕ) : ℝ := (x ^ 2) ^ j * (y ^ 2) ^ l / (j ! * l !) *
    (j.choose i * l.descFactorial i / (ascPochhammer ℝ i).eval (ν + 1))
  have hG (j l i : ℕ) (h : l < i) : G j l i = 0 := by
    simp [G, Nat.descFactorial_eq_zero_iff_lt.2 h]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k / 2 + 1)) :
      (2 * x * y) ^ (2 * i) * (x ^ 2 + y ^ 2) ^ (k - 2 * i) * k.choose (2 * i) *
          ((2 * i)! / (4 ^ i * i ! * (ascPochhammer ℝ i).eval (ν + 1))) =
        k ! * ∑ p ∈ Finset.antidiagonal (k - 2 * i), G (p.1 + i) (p.2 + i) i := by
    have hik : 2 * i ≤ k := by rw [Finset.mem_range] at hi; omega
    have hp := (ascPochhammer_pos i (ν + 1) hb).ne'
    rw [Nat.cast_choose ℝ hik, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp' ↦ ?_
    have hpk : p ≤ k - 2 * i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp')
    generalize k - 2 * i = n at hpk ⊢
    have h1 : ((p + i).choose i : ℝ) = (p + i)! / (p ! * i !) := by
      rw [add_comm p, Nat.cast_add_choose ℝ, mul_comm (i ! : ℝ)]
    have h2 : ((n - p + i).descFactorial i : ℝ) = (n - p + i)! / (n - p)! := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left i (n - p))
    have h4 : (2 * x * y) ^ (2 * i) = 4 ^ i * ((x ^ 2) ^ i * (y ^ 2) ^ i) := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      ring
    simp only [G]
    rw [h1, h2, h4, Nat.cast_choose ℝ hpk, pow_add, pow_add]
    field_simp
  rw [integral_add_mul_pow_angleMeasure hν, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.Nat.sum_range_sum_antidiagonal_sub_two_mul k G, mul_assoc,
    Finset.mul_sum (a := Polynomial.eval _ _)]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := (ascPochhammer_pos p.1 (ν + 1) hb).ne'
  have h2 := (ascPochhammer_pos p.2 (ν + 1) hb).ne'
  have hcv := sum_choose_mul_descPochhammer_eval_div p.1 (p.2 : ℝ) h1
  simp only [descPochhammer_eval_eq_descFactorial] at hcv
  rw [Finset.sum_subset (Finset.range_mono (show min p.1 p.2 + 1 ≤ p.1 + 1 by omega))
      fun i hi hi' ↦ hG p.1 p.2 i (by simp only [Finset.mem_range] at hi hi'; omega),
    ← Finset.mul_sum, hcv, ← Finset.mem_antidiagonal.1 hp, add_comm p.1, ascPochhammer_add_eval]
  field_simp

/-! ### The product formula -/

/-- The power series of `𝔧_ν` at a real argument, with real coefficients. -/
private theorem hasSum_besselJNormalized_ofReal {ν : ℝ} (hν : -1 < ν) (w : ℝ) :
    HasSum (fun k : ℕ ↦
      (((-(w / 2) ^ 2) ^ k / (k ! * (ascPochhammer ℝ k).eval (ν + 1)) : ℝ) : ℂ))
      (besselJNormalized ν w) := by
  refine (hasSum_besselJNormalized ν w).congr_fun fun k ↦ ?_
  have hΓ := (Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)).ne'
  have hg := Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul (x := ν + 1)
    (fun m h ↦ by linarith [m.cast_nonneg (α := ℝ)]) k
  have hc : Real.Gamma (ν + 1) / (k ! * Real.Gamma (ν + 1 + k)) =
      1 / (k ! * (ascPochhammer ℝ k).eval (ν + 1)) := by
    rw [hg]
    field_simp
  rw [show (ν : ℂ) + 1 + k = ((ν + 1 + k : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal, Gamma_ofReal,
    div_eq_mul_one_div, mul_comm, ← hc]
  push_cast
  ring

/-- **The product formula over the angle**: the mean of `𝔧_ν(zt)`, `z² = x² + y² + 2xyu`, is
`𝔧_ν(xt) 𝔧_ν(yt)`. -/
private theorem integral_besselJNormalized_side {ν : ℝ} (hν : -1 / 2 < ν) (x y t : ℝ) :
    ∫ u, besselJNormalized ν (side x y u * t) ∂angleMeasure ν =
      besselJNormalized ν (x * t) * besselJNormalized ν (y * t) := by
  have := isProbabilityMeasure_angleMeasure hν
  let c (w : ℝ) (k : ℕ) : ℝ := (-(w / 2) ^ 2) ^ k / (k ! * (ascPochhammer ℝ k).eval (ν + 1))
  have hc (w : ℝ) : HasSum (fun k ↦ (c w k : ℂ)) (besselJNormalized ν w) :=
    hasSum_besselJNormalized_ofReal (by linarith) w
  let F (k : ℕ) (u : ℝ) : ℂ := ((c t k * (x ^ 2 + y ^ 2 + 2 * x * y * u) ^ k : ℝ) : ℂ)
  have hcF (w : ℝ) (k : ℕ) : c (w * t) k = c t k * (w ^ 2) ^ k := by
    simp only [c]
    rw [show -(w * t / 2) ^ 2 = -(t / 2) ^ 2 * w ^ 2 by ring, mul_pow]
    ring
  have hbound (k : ℕ) : ∀ᵐ u ∂angleMeasure ν, ‖F k u‖ ≤ ‖(c ((|x| + |y|) * t) k : ℂ)‖ := by
    filter_upwards [ae_angleMeasure ν] with u hu
    have h0 : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * u := side_sq x y hu ▸ sq_nonneg _
    have h : x * y * u ≤ |x| * |y| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
    simp only [F, hcF, norm_real, norm_mul, norm_pow, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (sq_nonneg (|x| + |y|))]
    gcongr
    nlinarith [sq_abs x, sq_abs y]
  have hint (k : ℕ) : Integrable (F k) (angleMeasure ν) :=
    .of_bound (by fun_prop) _ (hbound k)
  have hsum : Summable fun k ↦ ∫ u, ‖F k u‖ ∂angleMeasure ν := by
    refine (hc ((|x| + |y|) * t)).summable.norm.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun u ↦ norm_nonneg _) fun k ↦ ?_
    simpa using integral_mono_ae (hint k).norm (integrable_const _) (hbound k)
  have hFk (k : ℕ) : ∫ u, F k u ∂angleMeasure ν =
      ∑ p ∈ Finset.antidiagonal k, (c (x * t) p.1 : ℂ) * c (y * t) p.2 := by
    have hk := (ascPochhammer_pos k (ν + 1) (by linarith)).ne'
    simp only [F]
    rw [integral_complex_ofReal, integral_const_mul, integral_sq_side_pow_angleMeasure hν]
    norm_cast
    rw [← mul_assoc, show c t k * (k ! * (ascPochhammer ℝ k).eval (ν + 1)) = (-(t / 2) ^ 2) ^ k by
      simp only [c]; field_simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [hcF, c]
    rw [← Finset.mem_antidiagonal.1 hp, pow_add]
    ring
  have hside : ∀ᵐ u ∂angleMeasure ν, besselJNormalized ν (side x y u * t) = ∑' k, F k u := by
    filter_upwards [ae_angleMeasure ν] with u hu
    have h := (hc (side x y u * t)).tsum_eq
    simp only [hcF, side_sq x y hu, ofReal_mul (side x y u)] at h
    exact h.symm
  rw [integral_congr_ae hside, ← (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq]
  simp only [hFk]
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hc _).summable.norm
    (hc _).summable.norm, (hc _).tsum_eq, (hc _).tsum_eq, ofReal_mul, ofReal_mul]

/-- **The product formula for the normalized Bessel function**: for `ν > −1/2`, `x, y > 0` and
real `t`, `∫ 𝔧_ν(zt) D_ν(x, y, z) dm_ν(z) = 𝔧_ν(xt) 𝔧_ν(yt)`. -/
theorem integral_besselJNormalized_mul_hankelTriangleKernel {ν : ℝ} (hν : -1 / 2 < ν) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ∫ z, besselJNormalized ν (z * t) * hankelTriangleKernel ν x y z ∂hankelMeasure ν =
      besselJNormalized ν (x * t) * besselJNormalized ν (y * t) := by
  rw [← integral_besselJNormalized_side hν x y t,
    ← integral_mul_hankelTriangleKernel hν hx hy fun z ↦ besselJNormalized ν (z * t)]

end TauCeti
