/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rational integrals on the half-line

For all real `a` and `c`,

`∫_{y > 0} y² / ((y² + a²) (y² + c²)) dy = π / (2 (|a| + |c|))`,

where for `a = c = 0` the integrand is not integrable and both sides are zero.

The integrand is the product of the two functions `y / (y² + a²)` and `y / (y² + c²)`, and
integrals of this shape arise when two Lorentzian line shapes are paired on the half-line. It
depends on `a` and `c` only through their squares, so one may take `a, c ≥ 0`. For `a ≠ c` partial
fractions then give the antiderivative `(c arctan (y / c) - a arctan (y / a)) / (c² - a²)`, and
for `a = c > 0` the antiderivative is `arctan (y / a) / (2 a) - y / (2 (y² + a²))`. The integrand
is nonnegative, so integrability comes for free from the limits of these antiderivatives at
infinity.

We also evaluate the shifted inverse-power family `∫_{t > 0} 1 / (a + t) ^ (j + 2) dt =
1 / ((j + 1) * a ^ (j + 1))` for `0 ≤ a` and `j : ℕ`, characterizing integrability on `(0, ∞)` by
`0 < a`, as well as its complex slit-plane extension
`∫_{u > 0} 1 / (u + z) ^ (j + 2) du = 1 / ((j + 1) * z ^ (j + 1))` for `z ∈ Complex.slitPlane`.

Finally, for `c > 0` and `z ≠ 0` with `c + z` in the slit plane,
`∫_c^∞ t⁻¹ (t + z)⁻¹ dt = z⁻¹ (log (c + z) - log c)` with the principal logarithm, from the
antiderivative `z⁻¹ (log t - log (t + z))`, which tends to `0` at `+∞`. This is the model
integral of the Stieltjes transform of `t⁻¹`, which diverges at `0`.

With `t = y + b` and `r = -(b + x)`, the negative of the real integral of `1 / (t (t + r))`
gives the tail integral of the kernel `1 / (x - y)` against `1 / (b + y)`.

## Main results

* `TauCeti.hasDerivAt_mul_arctan_div`: `a arctan (y / a)` is an antiderivative of
  `a² / (y² + a²)` for every real `a`;
* `TauCeti.tendsto_mul_arctan_div`: `a arctan (y / a)` tends to `|a| π / 2` at infinity;
* `TauCeti.integrableOn_sq_div_sq_add_sq_mul_sq_add_sq_iff`: `y² / ((y² + a²) (y² + c²))` is
  integrable on `(0, ∞)` iff `a` and `c` are not both zero;
* `TauCeti.integral_Ioi_sq_div_sq_add_sq_mul_sq_add_sq`: the value of that integral;
* `TauCeti.integral_Ioi_inv_sq_add_sq`: `∫_{y > 0} (y² + a²)⁻¹ dy = π / (2 |a|)` for every real `a`,
  where for `a = 0` both sides are zero by convention;
* `TauCeti.integrableOn_Ioi_one_div_add_pow_iff` and `TauCeti.integral_Ioi_one_div_add_pow`:
  integrability criterion and exact value of `∫_{t > 0} 1 / (a + t) ^ (j + 2) dt`;
* `TauCeti.integrableOn_Ioi_one_div_ofReal_add_pow` and
  `TauCeti.integral_Ioi_one_div_ofReal_add_pow`: integrability and exact value of
  `∫_{u > 0} 1 / (u + z) ^ (j + 2) du` on `Complex.slitPlane`;
* `TauCeti.integrableOn_Ioi_inv_mul_inv_add` and `TauCeti.integral_Ioi_inv_mul_inv_add`:
  integrability and exact value `z⁻¹ (log (c + z) - log c)` of `∫_c^∞ t⁻¹ (t + z)⁻¹ dt` for `c > 0`
  and `c + z ∈ Complex.slitPlane`, the value formula also for `z ≠ 0`;
* `TauCeti.integrableOn_Ioi_one_div_mul_add` and `TauCeti.integral_Ioi_one_div_mul_add`: the real
  case `∫_c^∞ 1 / (t (t + r)) dt = (log (c + r) - log c) / r` for `c > 0`, `c + r > 0` and
  `r ≠ 0`.
* `TauCeti.hasDerivAt_inv_add_mul_log_add_sub_log_sub` gives the antiderivative
  `(b + x)⁻¹ (log (b + y) - log (x - y))` of `(x - y)⁻¹ (b + y)⁻¹` for `x ≠ -b` and `y ≠ -b, x`.
* `TauCeti.integrableOn_Ioi_inv_sub_mul_inv_add` gives integrability on `(a, ∞)` for
  `x < a` and `-b < a`, including `x = -b`.
* `TauCeti.integral_Ioi_inv_sub_mul_inv_add` evaluates this integral for `x ≠ -b`,
  `x < a` and `-b < a` as `-(b + x)⁻¹ (log (b + a) - log (x - a))`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- `a arctan (y / a)` is an antiderivative of `a² / (y² + a²)`, for every real `a`; both sides
vanish when `a = 0`. -/
theorem hasDerivAt_mul_arctan_div (a y : ℝ) :
    HasDerivAt (fun y ↦ a * arctan (y / a)) (a ^ 2 / (y ^ 2 + a ^ 2)) y := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hasDerivAt_const y (0 : ℝ)
  refine (((hasDerivAt_id y).div_const a).arctan.const_mul a).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- For every real `a`, `a arctan (y / a)` tends to `|a| π / 2` as `y → ∞`. -/
theorem tendsto_mul_arctan_div (a : ℝ) :
    Tendsto (fun y ↦ a * arctan (y / a)) atTop (𝓝 (|a| * (π / 2))) := by
  have key (y : ℝ) : a * arctan (y / a) = |a| * arctan (y / |a|) := by
    rcases abs_choice a with h | h <;> simp [h, div_neg, arctan_neg]
  simp_rw [key]
  rcases (abs_nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  exact ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const ha)).const_mul |a|

/-- An antiderivative of `y² / ((y² + a²) (y² + c²))` on `[0, ∞)` vanishing at `0`, with limit
`π / (2 (a + c))` at infinity. -/
private theorem exists_antiderivative {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : 0 < a + c) :
    ∃ G : ℝ → ℝ, ContinuousWithinAt G (Ici 0) 0 ∧
      (∀ y ∈ Ioi (0 : ℝ), HasDerivAt G (y ^ 2 / ((y ^ 2 + a ^ 2) * (y ^ 2 + c ^ 2))) y) ∧
      Tendsto G atTop (𝓝 (π / (2 * (a + c)))) ∧ G 0 = 0 := by
  rcases ne_or_eq a c with hne | rfl
  · -- Partial fractions:
    -- `y² / ((y² + a²)(y² + c²)) = (c² / (y² + c²) - a² / (y² + a²)) / (c² - a²)`.
    have hd : c ^ 2 - a ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by linarith) (sub_ne_zero.mpr hne.symm)
    refine ⟨fun y ↦ (c * arctan (y / c) - a * arctan (y / a)) / (c ^ 2 - a ^ 2), ?_, fun y hy ↦ ?_,
      ?_, by simp⟩
    · exact Continuous.continuousWithinAt (by fun_prop)
    · have hy : 0 < y := hy
      refine (((hasDerivAt_mul_arctan_div c y).sub (hasDerivAt_mul_arctan_div a y)).div_const
        (c ^ 2 - a ^ 2)).congr_deriv ?_
      have h₁ : y ^ 2 + a ^ 2 ≠ 0 := by positivity
      have h₂ : y ^ 2 + c ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    · convert ((tendsto_mul_arctan_div c).sub (tendsto_mul_arctan_div a)).div_const
        (c ^ 2 - a ^ 2) using 2
      rw [abs_of_nonneg ha, abs_of_nonneg hc, eq_div_iff hd, sq_sub_sq]
      field_simp
      ring
  · -- Equal parameters: `y² / (y² + a²)² = d/dy (arctan (y / a) / (2 a) - y / (2 (y² + a²)))`.
    have ha' : 0 < a := by linarith
    refine ⟨fun y ↦ a * arctan (y / a) / (2 * a ^ 2) - y / (2 * (y ^ 2 + a ^ 2)), ?_,
      fun y _ ↦ ?_, ?_, by simp⟩
    · refine Continuous.continuousWithinAt (Continuous.sub (by fun_prop) ?_)
      exact continuous_id.div (by fun_prop) fun y ↦ by positivity
    · have h₁ : y ^ 2 + a ^ 2 ≠ 0 := by positivity
      have hq : HasDerivAt (fun y : ℝ ↦ 2 * (y ^ 2 + a ^ 2)) (2 * (2 * y)) y := by
        simpa using (((hasDerivAt_id y).pow 2).add_const (a ^ 2)).const_mul 2
      refine (((hasDerivAt_mul_arctan_div a y).div_const (2 * a ^ 2)).sub
        ((hasDerivAt_id y).div hq (by positivity))).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    · have hlim : Tendsto (fun y : ℝ ↦ y / (2 * (y ^ 2 + a ^ 2))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          tendsto_inv_atTop_zero ?_ ?_
        · filter_upwards [eventually_ge_atTop 0] with y hy
          positivity
        · filter_upwards [eventually_gt_atTop 0] with y hy
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy]
          nlinarith
      convert ((tendsto_mul_arctan_div a).div_const (2 * a ^ 2)).sub hlim using 2
      rw [abs_of_nonneg ha]
      field_simp
      ring

/-- The function `y² / ((y² + a²) (y² + c²))` is integrable on `(0, ∞)` exactly when `a` and `c`
are not both zero. -/
theorem integrableOn_sq_div_sq_add_sq_mul_sq_add_sq_iff {a c : ℝ} :
    IntegrableOn (fun y : ℝ ↦ y ^ 2 / ((y ^ 2 + a ^ 2) * (y ^ 2 + c ^ 2))) (Ioi 0) ↔
      a ≠ 0 ∨ c ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hac
    obtain ⟨rfl, rfl⟩ := hac
    refine not_integrableOn_Ioi_rpow (-2) (h.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi)
    have hy : 0 < y := hy
    rw [rpow_neg hy.le, rpow_two]
    field_simp
    ring
  · have hac : 0 < |a| + |c| := by rcases h with h | h <;> positivity
    obtain ⟨G, hcont, hderiv, hlim, -⟩ := exists_antiderivative (abs_nonneg a) (abs_nonneg c) hac
    simp only [sq_abs] at hderiv
    exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun y _ ↦ by positivity) hlim

/-- For all real `a` and `c`,
`∫_{y > 0} y² / ((y² + a²) (y² + c²)) dy = π / (2 (|a| + |c|))`. When `a = c = 0` the integrand
is not integrable and both sides are zero. -/
theorem integral_Ioi_sq_div_sq_add_sq_mul_sq_add_sq (a c : ℝ) :
    ∫ y in Ioi 0, y ^ 2 / ((y ^ 2 + a ^ 2) * (y ^ 2 + c ^ 2)) = π / (2 * (|a| + |c|)) := by
  by_cases h : a ≠ 0 ∨ c ≠ 0
  · have hac : 0 < |a| + |c| := by rcases h with h | h <;> positivity
    obtain ⟨G, hcont, hderiv, hlim, hG⟩ := exists_antiderivative (abs_nonneg a) (abs_nonneg c) hac
    simp only [sq_abs] at hderiv
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun y _ ↦ by positivity) hlim, hG,
      sub_zero]
  · rw [integral_undef (mt integrableOn_sq_div_sq_add_sq_mul_sq_add_sq_iff.mp h)]
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by simpa using h
    simp

/-- `∫_{y > 0} (y² + a²)⁻¹ dy = π / (2 |a|)` for every real `a`. For `a = 0` the integrand `y⁻²` is
not integrable and both sides are `0` by convention. -/
theorem integral_Ioi_inv_sq_add_sq (a : ℝ) :
    ∫ y in Ioi 0, (y ^ 2 + a ^ 2)⁻¹ = π / (2 * |a|) := by
  have h := integral_Ioi_sq_div_sq_add_sq_mul_sq_add_sq a 0
  rw [abs_zero, add_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
  field_simp
  simp

/-- The shifted inverse power `1 / (a + t) ^ (j + 2)` is integrable on `(0, ∞)` if and only if
`0 < a`: for `a ≤ 0` the pole `t = -a` lies in `[0, ∞)` and has order `j + 2 ≥ 2`. -/
theorem integrableOn_Ioi_one_div_add_pow_iff {a : ℝ} {j : ℕ} :
    IntegrableOn (fun t : ℝ ↦ 1 / (a + t) ^ (j + 2)) (Ioi 0) ↔ 0 < a := by
  have himg : (fun t : ℝ ↦ a + t) '' Ioi (0 : ℝ) = Ioi a := by
    rw [image_const_add_Ioi, add_zero]
  have htr : IntegrableOn (fun t : ℝ ↦ 1 / (a + t) ^ (j + 2)) (Ioi 0) ↔
      IntegrableOn (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi a) := by
    rw [← himg, (measurePreserving_add_left volume a).integrableOn_image
      (measurableEmbedding_addLeft a)]
    simp only [Function.comp_def]
  rw [htr]
  have hrpow {c : ℝ} (hc : 0 ≤ c) :
      IntegrableOn (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi c) ↔
        IntegrableOn (fun u : ℝ ↦ u ^ (-(j + 2 : ℝ))) (Ioi c) :=
    integrableOn_congr_fun (fun u hu ↦ by
      have hu0 : 0 < u := hc.trans_lt hu
      rw [show -(j + 2 : ℝ) = -(((j + 2 : ℕ) : ℝ)) by push_cast; ring, rpow_neg hu0.le,
        rpow_natCast, one_div]) measurableSet_Ioi
  refine ⟨fun h ↦ ?_, fun ha ↦ (hrpow ha.le).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) ha)⟩
  by_contra! ha
  exact not_integrableOn_Ioi_rpow (-(j + 2 : ℝ))
    ((hrpow le_rfl).mp (h.mono_set (Ioi_subset_Ioi ha)))

/-- For `0 ≤ a` and `j : ℕ`, `∫_{t > 0} 1 / (a + t) ^ (j + 2) dt = 1 / ((j + 1) * a ^ (j + 1))`
(at `a = 0` the integrand is not integrable and both sides vanish). -/
theorem integral_Ioi_one_div_add_pow {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    ∫ t : ℝ in Ioi 0, 1 / (a + t) ^ (j + 2) = 1 / ((j + 1 : ℝ) * a ^ (j + 1)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [integral_undef (mt integrableOn_Ioi_one_div_add_pow_iff.mp (lt_irrefl 0))]
    simp [zero_pow (Nat.succ_ne_zero j)]
  · have himg : (fun t : ℝ ↦ a + t) '' Ioi (0 : ℝ) = Ioi a := by
      rw [image_const_add_Ioi, add_zero]
    rw [← (measurePreserving_add_left volume a).setIntegral_image_emb
      (measurableEmbedding_addLeft a) (fun u : ℝ ↦ 1 / u ^ (j + 2)) (Ioi 0), himg]
    have hcongr : ∫ u : ℝ in Ioi a, 1 / u ^ (j + 2) =
        ∫ u : ℝ in Ioi a, u ^ (-(j + 2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hu0 : 0 < u := ha'.trans hu
        rw [show -(j + 2 : ℝ) = -(((j + 2 : ℕ) : ℝ)) by push_cast; ring, rpow_neg hu0.le,
          rpow_natCast, one_div]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) ha',
      show -(j + 2 : ℝ) + 1 = -(((j + 1 : ℕ) : ℝ)) by push_cast; ring,
      rpow_neg ha'.le, rpow_natCast]
    push_cast
    field_simp [ha'.ne']

/-- For `z ∈ Complex.slitPlane` and `j : ℕ`, `u ↦ 1 / (u + z) ^ (j + 2)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_Ioi_one_div_ofReal_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) (j : ℕ) :
    IntegrableOn (fun u : ℝ ↦ 1 / ((u : ℂ) + z) ^ (j + 2)) (Ioi 0) :=
  integrableOn_div_ofReal_add_pow_of_norm_le aestronglyMeasurable_const (M := (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by norm_num) hz (by omega)

/-- For `z ∈ Complex.slitPlane` and `j : ℕ`,
`∫_{u > 0} 1 / (u + z) ^ (j + 2) du = 1 / ((j + 1) * z ^ (j + 1))`. -/
theorem integral_Ioi_one_div_ofReal_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) (j : ℕ) :
    ∫ u in Ioi (0 : ℝ), 1 / ((u : ℂ) + z) ^ (j + 2) =
      1 / (((j + 1 : ℕ) : ℂ) * z ^ (j + 1)) := by
  let F : ℝ → ℂ := fun t ↦ -(((j + 1 : ℕ) : ℂ))⁻¹ / ((t : ℂ) + z) ^ (j + 1)
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt F (1 / ((u : ℂ) + z) ^ (j + 2)) u := fun u hu ↦ by
    have hne : (u : ℂ) + z ≠ 0 :=
      Complex.slitPlane_ne_zero (ofReal_add_mem_slitPlane hz (mem_Ici.mp hu))
    refine ((TauCeti.hasDerivAt_ofReal_add u z).const_div_pow hne
      (-(((j + 1 : ℕ) : ℂ))⁻¹) (j + 1)).congr_deriv ?_
    have hj1c : (((j + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [Nat.add_assoc]
    field_simp
  have htend : Tendsto F atTop (𝓝 0) := by
    have hF : F = fun t : ℝ ↦
        (-(((j + 1 : ℕ) : ℂ))⁻¹) * ((t : ℂ) + z) ^ (-(((j + 1 : ℕ) : ℝ) : ℂ)) := by
      ext t
      simp only [F, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast,
        div_eq_mul_inv]
    rw [hF]
    simpa using (Complex.tendsto_ofReal_add_cpow_neg z
      (by exact_mod_cast Nat.succ_pos j : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))).const_mul
      (-(((j + 1 : ℕ) : ℂ))⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_one_div_ofReal_add_pow hz j) htend
  simpa [F, div_eq_mul_inv, mul_comm] using h

/-- For `t ≥ c`, `t + z` is the translate of `c + z` by `t - c ≥ 0`. -/
private theorem ofReal_sub_add_ofReal_add (t c : ℝ) (z : ℂ) :
    ((t - c : ℝ) : ℂ) + ((c : ℂ) + z) = (t : ℂ) + z := by
  push_cast
  ring

/-- For real `c + r > 0`, the complex number `c + r` lies in the slit plane. -/
private theorem ofReal_add_ofReal_mem_slitPlane {c r : ℝ} (hcr : 0 < c + r) :
    (c : ℂ) + (r : ℂ) ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_add]
  exact Complex.ofReal_mem_slitPlane.mpr hcr

/-- The real kernel `1 / (t (t + r))`, cast to `ℂ`, is `t⁻¹ (t + r)⁻¹`. -/
private theorem ofReal_one_div_mul_add (t r : ℝ) :
    ((1 / (t * (t + r)) : ℝ) : ℂ) = (t : ℂ)⁻¹ * ((t : ℂ) + (r : ℂ))⁻¹ := by
  push_cast
  rw [one_div, mul_inv]

/-- For `c > 0` and `c + z` in the slit plane, `t ↦ t⁻¹ (t + z)⁻¹` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_inv_mul_inv_add {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : (c : ℂ) + z ∈ Complex.slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹) (Ioi c) := by
  obtain ⟨C, hC, hCz⟩ := exists_norm_inv_ofReal_add_le hz
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul
    (C * (c + 1))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      (t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : c < t)
    have ht0 : 0 < t := hc.trans ht
    have hinv : ‖((t : ℂ) + z)⁻¹‖ ≤ C * (1 + (t - c))⁻¹ := by
      simpa only [ofReal_sub_add_ofReal_add] using hCz (t - c) (sub_nonneg.mpr ht.le)
    -- `(1 + (t - c))⁻¹ ≤ (c + 1) t⁻¹`, since `t ≤ (c + 1) (1 + (t - c))`
    have hle : (1 + (t - c))⁻¹ ≤ (c + 1) * t⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ht0]
      nlinarith [mul_pos hc (sub_pos.mpr ht)]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le, Real.rpow_neg ht0.le,
      Real.rpow_two]
    calc t⁻¹ * ‖((t : ℂ) + z)⁻¹‖ ≤ t⁻¹ * (C * ((c + 1) * t⁻¹)) := by
          gcongr
          exact hinv.trans (by gcongr)
      _ = C * (c + 1) * (t ^ 2)⁻¹ := by rw [sq, mul_inv]; ring

/-- **The Stieltjes transform of `t⁻¹` on `(c, ∞)`.** For `c > 0` and `z ≠ 0` with `c + z` in
the slit plane, `∫_c^∞ t⁻¹ (t + z)⁻¹ dt = z⁻¹ (log (c + z) - log c)`, with the principal
logarithm. -/
theorem integral_Ioi_inv_mul_inv_add {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : (c : ℂ) + z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    ∫ t in Ioi c, (t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹ =
      z⁻¹ * (Complex.log (c + z) - Complex.log c) := by
  have hmem {t : ℝ} (ht : c ≤ t) : (t : ℂ) + z ∈ Complex.slitPlane := by
    simpa only [ofReal_sub_add_ofReal_add] using ofReal_add_mem_slitPlane hz (sub_nonneg.mpr ht)
  -- the antiderivative `z⁻¹ (log t - log (t + z))` tends to `0` at `+∞`
  have hderiv : ∀ t ∈ Ici c, HasDerivAt
      (fun t : ℝ ↦ z⁻¹ * (Complex.log (t : ℂ) - Complex.log ((t : ℂ) + z)))
      ((t : ℂ)⁻¹ * ((t : ℂ) + z)⁻¹) t := by
    intro t (ht : c ≤ t)
    have ht0 : 0 < t := hc.trans_le ht
    have h₁ := HasDerivAt.clog_real (Complex.ofRealCLM.hasDerivAt (x := t))
      (Complex.ofReal_mem_slitPlane.mpr ht0)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at h₁
    have h₂ := HasDerivAt.clog_real (hasDerivAt_ofReal_add t z) (hmem ht)
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have htz : (t : ℂ) + z ≠ 0 := Complex.slitPlane_ne_zero (hmem ht)
    refine ((h₁.sub h₂).const_mul z⁻¹).congr_deriv ?_
    field_simp
    ring
  have hlim : Tendsto (fun t : ℝ ↦ z⁻¹ * (Complex.log (t : ℂ) - Complex.log ((t : ℂ) + z)))
      atTop (𝓝 0) := by
    have h := ((Complex.tendsto_log_add_sub_log z Real.pi_pos).comp
      (Complex.tendsto_ofReal_atTop_cobounded_sector le_rfl)).const_mul (-z⁻¹)
    rw [mul_zero] at h
    exact h.congr fun t ↦ by simp only [Function.comp_apply]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_inv_mul_inv_add hc hz)
    hlim]
  ring

/-- For `c > 0` and `c + r > 0`, `t ↦ 1 / (t (t + r))` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_one_div_mul_add {c r : ℝ} (hc : 0 < c) (hcr : 0 < c + r) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t * (t + r))) (Ioi c) := by
  refine (integrableOn_Ioi_inv_mul_inv_add hc (ofReal_add_ofReal_mem_slitPlane hcr)).re.congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [← ofReal_one_div_mul_add, RCLike.re_to_complex, Complex.ofReal_re]

/-- The real case of `TauCeti.integral_Ioi_inv_mul_inv_add`: for `c > 0`, `c + r > 0` and
`r ≠ 0`, `∫_c^∞ 1 / (t (t + r)) dt = (log (c + r) - log c) / r`. -/
theorem integral_Ioi_one_div_mul_add {c r : ℝ} (hc : 0 < c) (hcr : 0 < c + r) (hr : r ≠ 0) :
    ∫ t in Ioi c, 1 / (t * (t + r)) = (Real.log (c + r) - Real.log c) / r := by
  have h := integral_Ioi_inv_mul_inv_add hc (ofReal_add_ofReal_mem_slitPlane hcr)
    (Complex.ofReal_ne_zero.mpr hr)
  simp only [← ofReal_one_div_mul_add, integral_complex_ofReal] at h
  refine Complex.ofReal_injective (h.trans ?_)
  rw [← Complex.ofReal_add, ← Complex.ofReal_log hc.le, ← Complex.ofReal_log hcr.le]
  push_cast
  ring

/-- The antiderivative `y ↦ (b + x)⁻¹ (log (b + y) - log (x - y))` of
`y ↦ (x - y)⁻¹ (b + y)⁻¹`, for `y ≠ -b, x` and `x ≠ -b`. -/
theorem hasDerivAt_inv_add_mul_log_add_sub_log_sub {b x y : ℝ} (hx : b + x ≠ 0) (hy : b + y ≠ 0)
    (hxy : x - y ≠ 0) :
    HasDerivAt (fun y => (b + x)⁻¹ * (Real.log (b + y) - Real.log (x - y)))
      ((x - y)⁻¹ * (b + y)⁻¹) y := by
  have h := ((((hasDerivAt_id' y).const_add b).log hy).sub
    (((hasDerivAt_id' y).const_sub x).log hxy)).const_mul (b + x)⁻¹
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem inv_sub_mul_inv_add_eq_neg_comp_add (b x : ℝ) :
    (fun y => (x - y)⁻¹ * (b + y)⁻¹) =
      fun y => -(1 / ((y + b) * (y + b + -(b + x)))) := by
  funext y
  rw [add_comm y b, show b + y + -(b + x) = -(x - y) by ring]
  simp only [one_div, mul_inv_rev, inv_neg, neg_mul, neg_neg]

/-- For `-b < a` and `x < a`, the product `(x - y)⁻¹ (b + y)⁻¹` is integrable on `(a, ∞)`,
including when `x = -b`. -/
theorem integrableOn_Ioi_inv_sub_mul_inv_add {b x a : ℝ} (ha : -b < a) (hxa : x < a) :
    IntegrableOn (fun y => (x - y)⁻¹ * (b + y)⁻¹) (Ioi a) := by
  rw [inv_sub_mul_inv_add_eq_neg_comp_add]
  exact ((integrableOn_Ioi_comp_add_right_iff (c := b)).2
    (integrableOn_Ioi_one_div_mul_add (r := -(b + x)) (by linarith) (by linarith))).neg

/-- For `x ≠ -b`, `-b < a` and `x < a`, the integral of `(x - y)⁻¹ (b + y)⁻¹` over `(a, ∞)`
is `-(b + x)⁻¹ (log (b + a) - log (x - a))`, where `Real.log (x - a) = Real.log (a - x)`. -/
theorem integral_Ioi_inv_sub_mul_inv_add {b x a : ℝ} (hx : b + x ≠ 0) (ha : -b < a)
    (hxa : x < a) :
    ∫ y in Ioi a, (x - y)⁻¹ * (b + y)⁻¹ =
      -((b + x)⁻¹ * (Real.log (b + a) - Real.log (x - a))) := by
  have hc : 0 < a + b := by linarith
  have hcr : 0 < a + b + -(b + x) := by linarith
  rw [inv_sub_mul_inv_add_eq_neg_comp_add, integral_neg,
    integral_comp_add_right_Ioi (fun t => 1 / (t * (t + -(b + x))))]
  rw [integral_Ioi_one_div_mul_add hc hcr (neg_ne_zero.mpr hx)]
  rw [show a + b + -(b + x) = -(x - a) by ring, Real.log_neg_eq_log, add_comm a b]
  rw [div_eq_mul_inv, inv_neg]
  ring

end TauCeti
