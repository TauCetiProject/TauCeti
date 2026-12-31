/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The normalized Hankel transform

For real `ν`, the Hankel measure is `dm_ν(r) = r^{2ν+1} dr / (2^ν Γ(ν + 1))` on `(0, ∞)`, and the
normalized Hankel transform is `(T_ν f)(k) = ∫ 𝔧_ν(k r) f(r) dm_ν(r)`. For `ν > −1` and `k > 0` it
is `k^{−ν}` times the Hankel transform of order `ν` of `r ↦ r^ν f(r)`.

The triangle kernel `D_ν(x, y, z)` is, for the sides `x`, `y`, `z` of a nondegenerate triangle of
area `Δ`, `2^{3ν−1} Γ(ν + 1)² / (Γ(ν + 1/2) √π) · (x y z)^{−2ν} Δ^{2ν−1}`, and `0` otherwise. It is
the kernel of the translation and of the convolution that belong to the normalized transform.

## Main definitions

* `TauCeti.hankelMeasure`: the measure `dm_ν`.
* `TauCeti.hankelTransformNormalized`: the normalized Hankel transform.
* `TauCeti.hankelTriangleKernel`: the triangle kernel `D_ν`.

## Main results

* `TauCeti.hankelMeasure_eq_zero`, `TauCeti.hankelMeasure_absolutelyContinuous`,
  `TauCeti.ae_hankelMeasure_pos`: the measure is zero where `Γ(ν + 1) ≤ 0`, and is always carried
  by `(0, ∞)`.
* `TauCeti.integral_hankelMeasure`, `TauCeti.integrable_hankelMeasure_iff`,
  `TauCeti.hankelMeasure_Ioc_zero`: for `ν > −1`, integrals and integrability as weighted integrals
  over `(0, ∞)`, and the mass of `(0, a]`.
* `TauCeti.hankelTransformNormalized_zero`, `TauCeti.hankelTransformNormalized_add`,
  `TauCeti.hankelTransformNormalized_neg`,
  `TauCeti.hankelTransformNormalized_smul`, `TauCeti.hankelTransformNormalized_congr_ae`,
  `TauCeti.hankelTransformNormalized_neg_right`, `TauCeti.hankelTransformNormalized_zero_right`:
  linearity, dependence on `f` up to null sets, evenness and the value at `0`.
* `TauCeti.hankelTransformNormalized_eq_cpow_mul_hankelTransform`: the relation to
  `TauCeti.hankelTransform`.
* `TauCeti.hankelTriangleKernel_comm`, `TauCeti.hankelTriangleKernel_comm_right`,
  `TauCeti.hankelTriangleKernel_nonneg`, `TauCeti.hankelTriangleKernel_pos_iff`: the triangle kernel
  is symmetric in its three arguments, nonnegative for `ν ≥ −1/2`, and for `ν > −1/2` positive
  exactly on nondegenerate triangles.
  Outside them it vanishes (`TauCeti.hankelTriangleKernel_of_not`).

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  §4.2, pp. 66–67, (4.7) for the triangle kernel (with their `μ = ν + 1/2`).
* B. Braams, `lean-SFIT`, files `SFIT/Hankel/Basic/Convolution.lean` and
  `SFIT/Hankel/Convolution.lean`, <https://github.com/bjbraams/lean-SFIT>: the definitions, the
  bridge to the Hankel transform and the nonnegativity of the triangle kernel are adapted from
  there.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real ENNReal

namespace TauCeti

/-! ### The Hankel measure -/

/-- The **Hankel measure** `dm_ν(r) = r^{2ν+1} dr / (2^ν Γ(ν + 1))` on `(0, ∞)`. It is used for
`ν > −1`; where `Γ(ν + 1) ≤ 0` it is the zero measure. -/
def hankelMeasure (ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r ↦
    ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))

/-- The Hankel measure by its density on `(0, ∞)`. -/
theorem hankelMeasure_def (ν : ℝ) :
    hankelMeasure ν = (volume.restrict (Ioi 0)).withDensity fun r ↦
      ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) := (rfl)

/-- The Hankel measure is the zero measure where `Γ(ν + 1) ≤ 0`. -/
theorem hankelMeasure_eq_zero {ν : ℝ} (hν : Real.Gamma (ν + 1) ≤ 0) : hankelMeasure ν = 0 := by
  rw [hankelMeasure_def, withDensity_eq_zero_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact ENNReal.ofReal_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hν))

instance (ν : ℝ) : SigmaFinite (hankelMeasure ν) := by
  rw [hankelMeasure_def]
  infer_instance

/-- The Hankel measure is absolutely continuous with respect to Lebesgue measure on `(0, ∞)`. -/
theorem hankelMeasure_absolutelyContinuous (ν : ℝ) :
    hankelMeasure ν ≪ volume.restrict (Ioi 0) := by
  rw [hankelMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The Hankel measure is carried by `(0, ∞)`. -/
theorem ae_hankelMeasure_pos (ν : ℝ) : ∀ᵐ r ∂hankelMeasure ν, 0 < r :=
  (hankelMeasure_absolutelyContinuous ν).ae_le (ae_restrict_mem measurableSet_Ioi)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ℝ}

/-- The density of the Hankel measure is nonnegative at `r ≥ 0` for `ν > −1`. -/
private theorem hankelDensity_nonneg (hν : -1 < ν) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) := by
  have := Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)
  positivity

/-- Integration against the Hankel measure, for `ν > −1`:
`∫ f dm_ν = ∫₀^∞ (r^{2ν+1} / (2^ν Γ(ν + 1))) f(r) dr`. -/
theorem integral_hankelMeasure (hν : -1 < ν) (f : ℝ → E) :
    ∫ r, f r ∂hankelMeasure ν =
      ∫ r in Ioi 0, (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) • f r := by
  rw [hankelMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [ENNReal.toReal_ofReal (hankelDensity_nonneg hν (le_of_lt hr))]

/-- For `ν > −1`, a function is integrable against the Hankel measure of order `ν` exactly when its
product with `r^{2ν+1}` is integrable on `(0, ∞)`. -/
theorem integrable_hankelMeasure_iff (hν : -1 < ν) {f : ℝ → E} :
    Integrable f (hankelMeasure ν) ↔ IntegrableOn (fun r ↦ r ^ (2 * ν + 1) • f r) (Ioi 0) := by
  have hc : (2 ^ ν * Real.Gamma (ν + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by positivity)
      (Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)).ne')
  rw [hankelMeasure_def, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← IntegrableOn]
  refine Iff.trans ?_ (integrable_smul_iff hc _)
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (hankelDensity_nonneg hν (le_of_lt hr)), Pi.smul_apply,
    smul_smul]
  rw [div_eq_inv_mul]

/-- The mass of `(0, a]`: `m_ν((0, a]) = a^{2ν+2} / (2^{ν+1} Γ(ν + 2))` for `ν > −1` and
`a ≥ 0`. -/
theorem hankelMeasure_Ioc_zero (hν : -1 < ν) {a : ℝ} (ha : 0 ≤ a) :
    hankelMeasure ν (Ioc 0 a) =
      ENNReal.ofReal (a ^ (2 * ν + 2) / (2 ^ (ν + 1) * Real.Gamma (ν + 2))) := by
  have hν' : -1 < 2 * ν + 1 := by linarith
  have hν₁ : ν + 1 ≠ 0 := by linarith
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))
      (Ioc 0 a) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' hν')).div_const _
  let density := fun r : ℝ ↦ r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))
  have hmass : hankelMeasure ν (Ioc 0 a) = ENNReal.ofReal (∫ r in Ioc 0 a, density r) := by
    rw [hankelMeasure_def, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hankelDensity_nonneg hν hr.1.le)).symm
  have heval : (∫ r in Ioc 0 a, density r) =
      a ^ (2 * ν + 2) / (2 ^ (ν + 1) * Real.Gamma (ν + 2)) := by
    unfold density
    rw [integral_div, ← intervalIntegral.integral_of_le ha, integral_rpow (.inl hν'),
      Real.zero_rpow (by linarith), sub_zero, div_div]
    have hΓ : Real.Gamma (ν + 2) = (ν + 1) * Real.Gamma (ν + 1) := by
      convert Real.Gamma_add_one hν₁ using 2
      ring
    rw [hΓ, Real.rpow_add_one two_ne_zero]
    ring_nf
  rw [hmass, heval]

end Integral

/-! ### The normalized Hankel transform -/

/-- The **normalized Hankel transform** `(T_ν f)(k) = ∫ 𝔧_ν(k r) f(r) dm_ν(r)`. It is a Bochner
integral, so it is `0` where the integrand is not integrable. -/
def hankelTransformNormalized (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν

/-- The defining integral of the normalized Hankel transform. -/
theorem hankelTransformNormalized_def (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f k =
      ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν := (rfl)

/-- The normalized Hankel transform of the zero function vanishes. -/
@[simp]
theorem hankelTransformNormalized_zero (ν k : ℝ) : hankelTransformNormalized ν 0 k = 0 := by
  simp [hankelTransformNormalized_def]

/-- The normalized Hankel transform commutes with negation. -/
@[simp]
theorem hankelTransformNormalized_neg (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν (-f) k = -hankelTransformNormalized ν f k := by
  simp only [hankelTransformNormalized_def, ← integral_neg, Pi.neg_apply, mul_neg]

/-- The normalized Hankel transform is additive where the integrals of both functions converge
absolutely. -/
theorem hankelTransformNormalized_add {ν k : ℝ} {f g : ℝ → ℂ}
    (hf : Integrable (fun r : ℝ ↦ besselJNormalized ν (k * r) * f r) (hankelMeasure ν))
    (hg : Integrable (fun r : ℝ ↦ besselJNormalized ν (k * r) * g r) (hankelMeasure ν)) :
    hankelTransformNormalized ν (f + g) k =
      hankelTransformNormalized ν f k + hankelTransformNormalized ν g k := by
  simp only [hankelTransformNormalized_def, ← integral_add hf hg, Pi.add_apply, mul_add]

/-- The normalized Hankel transform of a scalar multiple. -/
@[simp]
theorem hankelTransformNormalized_smul (ν : ℝ) (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν (c • f) k = c * hankelTransformNormalized ν f k := by
  simp only [hankelTransformNormalized_def, ← integral_const_mul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- Functions that agree almost everywhere for the Hankel measure have the same normalized Hankel
transform. -/
theorem hankelTransformNormalized_congr_ae {ν : ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[hankelMeasure ν] g) :
    hankelTransformNormalized ν f = hankelTransformNormalized ν g := by
  funext k
  rw [hankelTransformNormalized_def, hankelTransformNormalized_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with r hr
  rw [hr]

/-- The normalized Hankel transform is an even function. -/
@[simp]
theorem hankelTransformNormalized_neg_right (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f (-k) = hankelTransformNormalized ν f k := by
  simp only [hankelTransformNormalized_def, ofReal_neg, neg_mul, besselJNormalized_neg]

/-- The value at `0` of the normalized Hankel transform is the integral against the Hankel
measure. -/
@[simp]
theorem hankelTransformNormalized_zero_right (ν : ℝ) (f : ℝ → ℂ) :
    hankelTransformNormalized ν f 0 = ∫ r, f r ∂hankelMeasure ν := by
  rcases eq_or_ne (Real.Gamma (ν + 1)) 0 with h | h
  · simp [hankelTransformNormalized_def, hankelMeasure_eq_zero h.le]
  · have h' : Gamma ((ν : ℂ) + 1) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add, Gamma_ofReal]
      exact ofReal_ne_zero.mpr h
    simp [hankelTransformNormalized_def, besselJNormalized_zero_right h']

/-- The kernel identity behind the relation of the two Hankel transforms: for `k, r > 0`,
`(r^{2ν+1} / (2^ν Γ(ν + 1))) 𝔧_ν(k r) = k^{−ν} r^ν J_ν(k r) r`, if `Γ(ν + 1) ≠ 0`. -/
private theorem hankelDensity_mul_besselJNormalized {ν k r : ℝ} (hν : Real.Gamma (ν + 1) ≠ 0)
    (hk : 0 < k) (hr : 0 < r) :
    ((r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) : ℝ) : ℂ) * besselJNormalized ν (k * r) =
      (k : ℂ) ^ (-(ν : ℂ)) * ((r : ℂ) ^ (ν : ℂ) * besselJ ν (k * r) * r) := by
  -- all powers have positive real bases: compute with real powers and cast the result
  have hreal : r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) *
      (Real.Gamma (ν + 1) * (k * r / 2) ^ (-ν)) = k ^ (-ν) * (r ^ ν * r) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.mul_rpow hk.le hr.le,
      Real.rpow_neg zero_le_two, Real.rpow_neg hr.le, Real.rpow_add_one hr.ne', two_mul,
      Real.rpow_add hr]
    field_simp
  rw [besselJNormalized_eq_mul_besselJ _ (by exact_mod_cast (mul_pos hk hr).ne'),
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by rw [ofReal_add, ofReal_one], Gamma_ofReal,
    show (k : ℂ) * r / 2 = ((k * r / 2 : ℝ) : ℂ) by
      rw [ofReal_div, ofReal_mul, ofReal_ofNat],
    ← ofReal_neg,
    ← ofReal_cpow (by positivity), ← ofReal_cpow hk.le, ← ofReal_cpow hr.le]
  have hcast := congrArg ((↑) : ℝ → ℂ) hreal
  simp only [ofReal_mul] at hcast
  linear_combination besselJ ν (k * r) * hcast

/-- **The normalized transform as a Hankel transform**: for `ν > −1` and `k > 0`,
`(T_ν f)(k) = k^{−ν} (H_ν (r^ν f))(k)`. No integrability is needed: the two integrands are
proportional on `(0, ∞)`. -/
theorem hankelTransformNormalized_eq_cpow_mul_hankelTransform {ν : ℝ} (hν : -1 < ν) (f : ℝ → ℂ)
    {k : ℝ} (hk : 0 < k) :
    hankelTransformNormalized ν f k =
      (k : ℂ) ^ (-(ν : ℂ)) * hankelTransform ν (fun r ↦ (r : ℂ) ^ (ν : ℂ) * f r) k := by
  have hΓ := (Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)).ne'
  rw [hankelTransformNormalized_def, integral_hankelMeasure hν, hankelTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [real_smul]
  linear_combination f r * hankelDensity_mul_besselJNormalized hΓ hk hr

/-! ### The triangle kernel -/

/-- The **triangle kernel**
`D_ν(x, y, z) = 2^{3ν−1} Γ(ν + 1)² / (Γ(ν + 1/2) √π) · (x y z)^{−2ν} Δ^{2ν−1}` for
`|x − y| < z < x + y`, where `Δ` is the area of the triangle with sides `x`, `y`, `z` by Heron's
formula, and `0` otherwise. -/
def hankelTriangleKernel (ν x y z : ℝ) : ℝ :=
  if |x - y| < z ∧ z < x + y then
    2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * √π) *
      (x * y * z) ^ (-2 * ν) *
        (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1)
  else 0

/-- The defining formula of the triangle kernel. -/
theorem hankelTriangleKernel_def (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z =
      if |x - y| < z ∧ z < x + y then
        2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * √π) *
          (x * y * z) ^ (-2 * ν) *
            (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1)
      else 0 := (rfl)

/-- The value of the triangle kernel on the sides of a nondegenerate triangle. -/
theorem hankelTriangleKernel_of_lt {x y z : ℝ} (ν : ℝ) (h : |x - y| < z ∧ z < x + y) :
    hankelTriangleKernel ν x y z =
      2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * √π) *
        (x * y * z) ^ (-2 * ν) *
          (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1) := by
  rw [hankelTriangleKernel_def, ite_eq_left h]

/-- The triangle kernel vanishes unless its arguments are the sides of a nondegenerate triangle. -/
theorem hankelTriangleKernel_of_not {x y z : ℝ} (ν : ℝ) (h : ¬(|x - y| < z ∧ z < x + y)) :
    hankelTriangleKernel ν x y z = 0 := by
  rw [hankelTriangleKernel_def, ite_eq_right h]

/-- The triangle kernel is symmetric in its first two arguments. -/
theorem hankelTriangleKernel_comm (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z = hankelTriangleKernel ν y x z := by
  simp only [hankelTriangleKernel_def, abs_sub_comm x y, add_comm x y, mul_comm x y]
  congr 5
  ring

/-- The triangle kernel is symmetric in its last two arguments; with
`TauCeti.hankelTriangleKernel_comm` it is symmetric in all three. -/
theorem hankelTriangleKernel_comm_right (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z = hankelTriangleKernel ν x z y := by
  have h : (|x - y| < z ∧ z < x + y) ↔ (|x - z| < y ∧ y < x + z) := by
    simp only [abs_lt]
    constructor <;> rintro ⟨⟨_, _⟩, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  simp only [hankelTriangleKernel_def, h, mul_right_comm x y z]
  congr 5
  ring

/-- For `ν ≥ −1/2` the triangle kernel is nonnegative. -/
theorem hankelTriangleKernel_nonneg {ν : ℝ} (hν : -1 / 2 ≤ ν) (x y z : ℝ) :
    0 ≤ hankelTriangleKernel ν x y z := by
  rw [hankelTriangleKernel_def]
  split_ifs with h
  · obtain ⟨⟨h₁, h₂⟩, _⟩ := And.imp_left abs_lt.mp h
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have := Real.Gamma_nonneg_of_nonneg (show 0 ≤ ν + 1 / 2 by linarith)
    positivity
  · exact le_rfl

/-- For `ν > −1/2` the triangle kernel is positive exactly when its arguments are the sides of a
nondegenerate triangle. -/
theorem hankelTriangleKernel_pos_iff {ν x y z : ℝ} (hν : -1 / 2 < ν) :
    0 < hankelTriangleKernel ν x y z ↔ |x - y| < z ∧ z < x + y := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h.ne' (hankelTriangleKernel_of_not ν hn), fun h ↦ ?_⟩
  rw [hankelTriangleKernel_def, ite_eq_left h]
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := And.imp_left abs_lt.mp h
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hx' : 0 < -x + y + z := by linarith
  have hy' : 0 < x - y + z := by linarith
  have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  positivity

end TauCeti
