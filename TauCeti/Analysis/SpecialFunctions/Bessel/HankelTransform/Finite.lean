/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.Calculus.Deriv.Endpoint
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Kernel
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The finite Hankel transform and the Bessel operator

The finite Hankel transform of order `ν` on `(0, a)` is

`finiteHankelTransform ν a f k = ∫ r in 0..a, f r * J_ν (k r) * r`.

It turns the Bessel operator `Δ_ν f = f'' + r⁻¹ f' - ν² r⁻² f` into multiplication by `-k²`, up to
a boundary term at `a`. At a frequency `k = α / a` with `J_ν(α) = 0` the boundary term involves only
the value `f a`, and not the derivative.

## Main definitions

* `TauCeti.finiteHankelTransform`: the finite Hankel transform.

## Main results

* `TauCeti.finiteHankelTransform_zero_radius`: the transform vanishes when the radius is zero.
* `TauCeti.finiteHankelTransform_add`, `TauCeti.finiteHankelTransform_sub`,
  `TauCeti.finiteHankelTransform_const_mul`, `TauCeti.finiteHankelTransform_neg`: linearity, with
  `TauCeti.intervalIntegrable_finiteHankelTransform_integrand` for the integrability hypotheses
  of the first two (for `f` continuous on `(0, a]` and bounded near `0`).
* `TauCeti.finiteHankelTransform_besselOperator_eq`: for `f` twice differentiable on `(0, a]` and
  bounded near `0`, an order `ν` with `0 < re ν` or `ν = 0`, and every real `k` for which the
  integrand on the left is integrable,
  `𝓗 (Δ_ν f) k = -k² 𝓗 f k + J_ν(ka) (a f'(a) - ν f(a)) + k a J_{ν+1}(ka) f(a)`.
* `TauCeti.finiteHankelTransform_besselOperator`: for real `ν ≥ 0` and `J_ν(α) = 0`, at `k = α / a`,
  `𝓗 (Δ_ν f) k = -k² 𝓗 f k + a k f(a) J_{ν+1}(α)`.

No pointwise bound on `f'` or `r f'` near `0` is assumed. The boundary term at `0` has a limit
because the integral converges, and a nonzero limit would contradict the boundedness of `f`.

## Implementation notes

We use `Complex.hasDerivAt_besselJ_wronskian` in adjacent orders, which works for either sign of
the frequency. The factorization `J_ν(z) = z ^ ν * E_ν(z²)` controls the kernel at the origin.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, (8-4-7), p. 446, and (8-4-16), p. 448.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, (13.3.3)-(13.3.5), p. 504.

The definition and the plan of the proof (the weighted Wronskian of `f` and `J_ν(kr)`) are adapted
from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
`SFIT/Hankel/FiniteHankel.lean`.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

/-- The **finite Hankel transform** of order `ν` on `(0, a)`,
`finiteHankelTransform ν a f k = ∫ r in 0..a, f r * J_ν (k r) * r`. It is `0` at every `k` for
which the integrand is not integrable. -/
noncomputable def finiteHankelTransform (ν : ℂ) (a : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..a, f r * besselJ ν (k * r) * r

/-- The defining integral of the finite Hankel transform. -/
theorem finiteHankelTransform_def (ν : ℂ) (a : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν a f k = ∫ r in (0 : ℝ)..a, f r * besselJ ν (k * r) * r := by
  rw [finiteHankelTransform]

/-- The finite Hankel transform on the empty interval is `0`. -/
@[simp]
theorem finiteHankelTransform_zero_radius (ν : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν 0 f k = 0 := by
  rw [finiteHankelTransform_def, intervalIntegral.integral_same]

/-- The finite Hankel transform of the zero function is `0`. -/
@[simp]
theorem finiteHankelTransform_zero_fun (ν : ℂ) (a k : ℝ) :
    finiteHankelTransform ν a 0 k = 0 := by
  simp [finiteHankelTransform_def]

/-- The finite Hankel transform is additive when both integrands are interval integrable. -/
theorem finiteHankelTransform_add {ν : ℂ} {a k : ℝ} {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun r ↦ f r * besselJ ν (k * r) * r) volume 0 a)
    (hg : IntervalIntegrable (fun r ↦ g r * besselJ ν (k * r) * r) volume 0 a) :
    finiteHankelTransform ν a (f + g) k =
      finiteHankelTransform ν a f k + finiteHankelTransform ν a g k := by
  simp only [finiteHankelTransform_def, Pi.add_apply, add_mul, intervalIntegral.integral_add hf hg]

/-- The finite Hankel transform is subtractive when both integrands are interval integrable. -/
theorem finiteHankelTransform_sub {ν : ℂ} {a k : ℝ} {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun r ↦ f r * besselJ ν (k * r) * r) volume 0 a)
    (hg : IntervalIntegrable (fun r ↦ g r * besselJ ν (k * r) * r) volume 0 a) :
    finiteHankelTransform ν a (f - g) k =
      finiteHankelTransform ν a f k - finiteHankelTransform ν a g k := by
  simp only [finiteHankelTransform_def, Pi.sub_apply, sub_mul, intervalIntegral.integral_sub hf hg]

/-- A constant factor pulls out of the finite Hankel transform. -/
@[simp]
theorem finiteHankelTransform_const_mul (ν : ℂ) (a : ℝ) (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν a (fun r ↦ c * f r) k = c * finiteHankelTransform ν a f k := by
  simp only [finiteHankelTransform_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- The finite Hankel transform commutes with complex scalar multiplication. -/
@[simp]
theorem finiteHankelTransform_smul (ν : ℂ) (a : ℝ) (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν a (c • f) k = c • finiteHankelTransform ν a f k :=
  finiteHankelTransform_const_mul ν a c f k

/-- The finite Hankel transform commutes with negation. -/
@[simp]
theorem finiteHankelTransform_neg (ν : ℂ) (a : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν a (-f) k = -finiteHankelTransform ν a f k := by
  simp only [finiteHankelTransform_def, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]

/-- At frequency `0` and nonzero order the finite Hankel transform vanishes, since `J_ν(0) = 0`. -/
@[simp]
theorem finiteHankelTransform_zero_right {ν : ℂ} (hν : ν ≠ 0) (a : ℝ) (f : ℝ → ℂ) :
    finiteHankelTransform ν a f 0 = 0 := by
  simp [finiteHankelTransform_def, besselJ_zero, hν]

/-- At order and frequency zero the kernel reduces to the radial weight. -/
@[simp]
theorem finiteHankelTransform_zero_zero (a : ℝ) (f : ℝ → ℂ) :
    finiteHankelTransform 0 a f 0 = ∫ r in (0 : ℝ)..a, f r * r := by
  simp [finiteHankelTransform_def, besselJ_zero]

/-- Profiles equal almost everywhere between the endpoints have equal finite Hankel transforms. -/
theorem finiteHankelTransform_congr_ae {ν : ℂ} {a : ℝ} {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (uIoc 0 a)] g) :
    finiteHankelTransform ν a f = finiteHankelTransform ν a g := by
  ext k
  rw [finiteHankelTransform_def, finiteHankelTransform_def]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [h] with r hr using by rw [hr]

/-- The finite Hankel transform depends only on the values of the function on `(0, a]`, when
`0 ≤ a`. -/
theorem finiteHankelTransform_congr {ν : ℂ} {a : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℂ}
    (h : EqOn f g (Ioc 0 a)) : finiteHankelTransform ν a f = finiteHankelTransform ν a g := by
  apply finiteHankelTransform_congr_ae
  rw [uIoc_of_le ha]
  exact h.aeEq (by simp)

/-! ### The weighted Wronskian -/

variable {ν : ℂ} {a k : ℝ} {f f' f'' : ℝ → ℂ}

/-- For positive real part of the order the Bessel factor tends to zero at the origin. -/
private theorem tendsto_besselJ_mul_zero (hν : 0 < ν.re) (k : ℝ) :
    Tendsto (fun r : ℝ ↦ besselJ ν (k * r)) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun r : ℝ ↦ (k : ℂ) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (k : ℂ)
  have hp := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hν).tendsto.comp hz
  have hn : ν ≠ 0 := by rintro rfl; simp at hν
  simp only [besselJ_eq_cpow_mul_besselJEntire]
  simpa [Function.comp_def, zero_cpow hn] using
    hp.mul (((differentiable_besselJEntire ν).continuous.tendsto _).comp (hz.pow 2))

/-- The Bessel factor stays bounded at the origin even for purely imaginary orders. -/
private theorem isBoundedUnder_besselJ_mul (hν : 0 ≤ ν.re) (k : ℝ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r : ℝ ↦ ‖besselJ ν (k * r)‖) := by
  have hc : Continuous fun r : ℝ ↦ besselJEntire ν ((k * (r : ℂ)) ^ 2) :=
    (differentiable_besselJEntire ν).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (hc.norm.tendsto 0).isBoundedUnder_le
  refine ⟨Real.exp (Real.pi * |ν.im|) * C, eventually_map.2 ?_⟩
  have hz : ∀ᶠ r : ℝ in 𝓝 0, ‖(k : ℂ) * r‖ < 1 :=
    (show Continuous (fun r : ℝ ↦ ‖(k : ℂ) * r‖) by fun_prop).continuousAt.eventually_lt_const
      (by simp)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_map.1 hC, hz] with r hr hr1
  rw [besselJ_eq_cpow_mul_besselJEntire, norm_mul]
  refine mul_le_mul ((norm_cpow_le_mul_exp _ _).trans ?_) hr (norm_nonneg _) (by positivity)
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (norm_nonneg _) hr1.le hν)

/-- If `f` is bounded near `0` and the Wronskian has a limit at `0⁺`, the limit is `0`: the function
`u = J_ν f` is bounded and `r u' = W + 2 (ν J_ν f - k r J_{ν+1} f)` has the same limit. -/
private theorem wronskian_limit_eq_zero (hν : 0 < ν.re ∨ ν = 0) (ha : 0 < a)
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) {L : ℂ}
    (hL : Tendsto (fun r : ℝ ↦ besselJ ν (k * r) * (r * f' r - ν * f r) +
      k * r * besselJ (ν + 1) (k * r) * f r) (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) a := Ioc_mem_nhdsGT ha
  have h₁ : Tendsto (fun r : ℝ ↦ ν * besselJ ν (k * r) * f r) (𝓝[>] 0) (𝓝 0) := by
    rcases hν with hν | rfl
    · exact (by simpa using (tendsto_besselJ_mul_zero hν k).const_mul ν :
        Tendsto _ _ (𝓝 (0 : ℂ))).zero_mul_isBoundedUnder_le hb
    · simp
  have h₂ : Tendsto (fun r : ℝ ↦ k * r * besselJ (ν + 1) (k * r) * f r) (𝓝[>] 0) (𝓝 0) := by
    have hre : 0 < (ν + 1).re := by
      rcases hν with hν | rfl
      · simpa using hν.trans (lt_add_one _)
      · simp
    have hr : Tendsto (fun r : ℝ ↦ (k : ℂ) * r) (𝓝[>] 0) (𝓝 ((k : ℂ) * (0 : ℝ))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact (by simpa using hr.mul (tendsto_besselJ_mul_zero hre k) :
      Tendsto _ _ (𝓝 (0 : ℂ))).zero_mul_isBoundedUnder_le hb
  refine eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero
    (f := fun r ↦ besselJ ν (k * r) * f r)
    (hmem.mono fun r hr ↦ hasDerivAt_besselJ_mul ν k hr.1.ne' (hf r hr)) ?_ ?_
  · have h := hL.add ((h₁.sub h₂).const_mul 2)
    rw [sub_zero, mul_zero, add_zero] at h
    refine h.congr' (hmem.mono fun r hr ↦ ?_)
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.1.ne'
    simp only [real_smul]
    field_simp
    ring
  · have hre : 0 ≤ ν.re := by rcases hν with hν | rfl; exacts [hν.le, le_rfl]
    have h := ((isBoundedUnder_besselJ_mul hre k).isBigO_one ℝ).mul (hb.isBigO_one ℝ)
    exact (Asymptotics.isBigO_one_iff ℝ).mp (h.congr_right fun _ ↦ mul_one 1)

/-- The integrand of the finite Hankel transform of a function continuous on `(0, a]` and bounded
near `0` is interval integrable on `0..a`, for `0 ≤ re ν` and every real `k`. -/
theorem intervalIntegrable_finiteHankelTransform_integrand (hν : 0 ≤ ν.re) (ha : 0 ≤ a)
    (hf : ContinuousOn f (Ioc 0 a)) (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) (k : ℝ) :
    IntervalIntegrable (fun r ↦ f r * besselJ ν (k * r) * r) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  have hcont : ContinuousOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioc 0 a) := by
    simp_rw [mul_assoc, mul_comm (besselJ _ _)]
    exact hf.mul fun r hr ↦
      (hasDerivAt_ofReal_mul_besselJ_mul ν k hr.1.ne').continuousAt.continuousWithinAt
  have hid : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ ((↑) : ℝ → ℂ)) :=
    (continuous_ofReal.norm.tendsto 0 |>.mono_left nhdsWithin_le_nhds).isBoundedUnder_le
  have h := (hb.isBigO_one ℝ).mul ((isBoundedUnder_besselJ_mul hν k).isBigO_one ℝ)
  have hbdd := (Asymptotics.isBigO_one_iff ℝ).mp
    ((h.mul (hid.isBigO_one ℝ)).congr_right fun _ ↦ by simp)
  -- Near `0` the integrand is bounded, and away from `0` it is continuous on a compact interval.
  rcases ha.eq_or_lt with rfl | ha
  · simp
  obtain ⟨s, hs, hint⟩ := Measure.FiniteAtFilter.integrableAtFilter (μ := volume)
    ⟨_, Ioc_mem_nhdsGT ha, hcont.aestronglyMeasurable measurableSet_Ioc⟩
    (volume.finiteAt_nhdsWithin 0 (Ioi 0)) hbdd
  obtain ⟨b, hb0, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have hsub : Icc b a ⊆ Ioc 0 a := Icc_subset_Ioc hb0 le_rfl
  exact ((hint.mono_set hbs).union (hcont.mono hsub).integrableOn_Icc).mono_set
    Ioc_subset_Ioc_union_Icc

/-! ### The rule for the Bessel operator -/

/-- **The finite Hankel transform of the Bessel operator.** Let `0 < re ν` or `ν = 0`, let `f` be
twice differentiable on `(0, a]` and bounded near `0`, and let `k` be a real number for which the
integrand of the transform of `Δ_ν f = f'' + r⁻¹ f' - ν² r⁻² f` is integrable. Then
`𝓗 (Δ_ν f) k = -k² 𝓗 f k + J_ν(ka) (a f'(a) - ν f(a)) + k a J_{ν+1}(ka) f(a)`. -/
theorem finiteHankelTransform_besselOperator_eq (hν : 0 < ν.re ∨ ν = 0) (ha : 0 ≤ a) {k : ℝ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f))
    (hint : IntegrableOn (fun r : ℝ ↦
      (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r) (Ioc 0 a)) :
    finiteHankelTransform ν a (fun r ↦ f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) k =
      -(k : ℂ) ^ 2 * finiteHankelTransform ν a f k +
        (besselJ ν (k * a) * (a * f' a - ν * f a) + k * a * besselJ (ν + 1) (k * a) * f a) := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne ν 0 with rfl | hn
    · simp
    · simp [besselJ_zero, hn]
  have hre : 0 ≤ ν.re := by rcases hν with hν | rfl; exacts [hν.le, le_rfl]
  have hI := intervalIntegrable_finiteHankelTransform_integrand hre ha.le
    (fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt) hb k
  have hJ := hI.const_mul ((k : ℂ) ^ 2)
  have hlim := tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioc ha
    (fun r hr ↦ hasDerivAt_besselJ_wronskian ν k hr.1.ne' (hf r hr) (hf' r hr))
    (hint.add ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 hJ))
  have h0 := wronskian_limit_eq_zero hν ha hf hb hlim
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hint) hJ,
    intervalIntegral.integral_const_mul] at h0
  rw [finiteHankelTransform_def, finiteHankelTransform_def]
  linear_combination -h0

/-- **The finite Hankel transform of the Bessel operator at a zero of `J_ν`.** Let `0 ≤ ν`, let
`J_ν(α) = 0`, and let `f` be twice differentiable on `(0, a]` and bounded near `0`, such that the
integrand of the transform of `Δ_ν f = f'' + r⁻¹ f' - ν² r⁻² f` at `k = α / a` is integrable. Then
`𝓗 (Δ_ν f) k = -k² 𝓗 f k + a k f(a) J_{ν+1}(α)`. -/
theorem finiteHankelTransform_besselOperator {ν : ℝ} (hν : 0 ≤ ν) {α : ℝ} (ha : 0 ≤ a)
    (hzα : besselJ ν α = 0)
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hb : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C)
    (hint : IntegrableOn (fun r : ℝ ↦
      (f'' r + f' r / r - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (α / a * r) * r)
      (Ioc 0 a)) :
    finiteHankelTransform ν a (fun r ↦ f'' r + f' r / r - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r)
        (α / a) =
      -((α / a : ℝ) : ℂ) ^ 2 * finiteHankelTransform ν a f (α / a) +
        a * (α / a : ℝ) * f a * besselJ (ν + 1) α := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hν' : 0 < (ν : ℂ).re ∨ (ν : ℂ) = 0 := by
    simpa [eq_comm] using hν.lt_or_eq
  have hka : ((α / a : ℝ) : ℂ) * a = α := by
    rw [← ofReal_mul, div_mul_cancel₀ α ha.ne']
  obtain ⟨C, δ, hδ, hC⟩ := hb
  have h := finiteHankelTransform_besselOperator_eq hν' ha.le hf hf'
    ⟨C, eventually_map.2 (eventually_of_mem (Ioo_mem_nhdsGT hδ) hC)⟩ (k := α / a)
    (by simpa only [ofReal_div] using hint)
  rw [h, hka, hzα, mul_comm (a : ℂ) ((α / a : ℝ) : ℂ), hka]
  ring

end TauCeti
