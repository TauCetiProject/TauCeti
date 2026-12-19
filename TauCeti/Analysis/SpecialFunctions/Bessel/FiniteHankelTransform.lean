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
import TauCeti.Analysis.Normed.Ring.Basic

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

* `TauCeti.finiteHankelTransform_add`, `TauCeti.finiteHankelTransform_sub`,
  `TauCeti.finiteHankelTransform_const_mul`, `TauCeti.finiteHankelTransform_neg`: linearity, with
  `TauCeti.intervalIntegrable_finiteHankelTransform_integrand` for the integrability hypotheses
  of the first two (for `f` continuous on `(0, a]` and bounded near `0`).
* `TauCeti.finiteHankelTransform_besselOperator_add`: for `f` twice differentiable on `(0, a]` and
  bounded near `0`, an order `ν` with `0 < re ν` or `ν = 0`, and every real `k` for which the
  integrand on the left is integrable,
  `𝓗 (Δ_ν f) k = -k² 𝓗 f k + J_ν(ka) (a f'(a) - ν f(a)) + k a J_{ν+1}(ka) f(a)`.
* `TauCeti.finiteHankelTransform_besselOperator`: for real `ν ≥ 0` and `J_ν(α) = 0`, at `k = α / a`,
  `𝓗 (Δ_ν f) k = -k² 𝓗 f k + a k f(a) J_{ν+1}(α)`.

No pointwise bound on `f'` or `r f'` near `0` is assumed. The boundary term at `0` has a limit
because the integral converges, and a nonzero limit would contradict the boundedness of `f`.

## Implementation notes

For `r > 0` we write `J_ν(kr) = k ^ ν * (r ^ ν * E_ν(k² r²))` with the entire function
`E_ν = TauCeti.besselJEntire ν`. The second factor is smooth in `r > 0` for every `k`, so the proof
does not have to distinguish the sign of `k`.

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
theorem finiteHankelTransform_zero_right (ν : ℂ) (f : ℝ → ℂ) (k : ℝ) :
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

/-- The finite Hankel transform commutes with negation. -/
@[simp]
theorem finiteHankelTransform_neg (ν : ℂ) (a : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    finiteHankelTransform ν a (-f) k = -finiteHankelTransform ν a f k := by
  simp only [finiteHankelTransform_def, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]

/-- At frequency `0` and nonzero order the finite Hankel transform vanishes, since `J_ν(0) = 0`. -/
@[simp]
theorem finiteHankelTransform_apply_zero {ν : ℂ} (hν : ν ≠ 0) (a : ℝ) (f : ℝ → ℂ) :
    finiteHankelTransform ν a f 0 = 0 := by
  simp [finiteHankelTransform_def, besselJ_zero, hν]

/-- The finite Hankel transform depends only on the values of the function on `(0, a]`, when
`0 ≤ a`. -/
theorem finiteHankelTransform_congr {ν : ℂ} {a : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℂ}
    (h : EqOn f g (Ioc 0 a)) : finiteHankelTransform ν a f = finiteHankelTransform ν a g := by
  ext k
  rw [finiteHankelTransform_def, finiteHankelTransform_def]
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
  rw [h (by rwa [uIoc_of_le ha] at hr)]

/-! ### The kernel as a function of the radius -/

/-- The kernel `r ^ m * E_m(c r²)`, a multiple of `J_m(k r)` for `c = k²`. -/
private noncomputable def kernel (m c : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ m * besselJEntire m (c * (r : ℂ) ^ 2)

/-- The defining formula of the kernel. -/
private theorem kernel_def (m c : ℂ) (r : ℝ) :
    kernel m c r = (r : ℂ) ^ m * besselJEntire m (c * (r : ℂ) ^ 2) := by
  rw [kernel]

/-- The factorization `J_m(k r) = k ^ m K_m(r)` with `c = k²`, for `0 ≤ r` and any `k`. -/
private theorem besselJ_mul_ofReal (m k : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    besselJ m (k * r) = k ^ m * kernel m (k ^ 2) r := by
  rw [besselJ_eq_cpow_mul_besselJEntire, kernel_def, mul_comm k, ofReal_mul_cpow hr, mul_pow,
    mul_comm (_ ^ 2)]
  ring

/-- The recurrence `K_m' = (m / r) K_m - c K_{m+1}` of the kernel. -/
private theorem hasDerivAt_kernel (m c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (kernel m c) (m / r * kernel m c r - c * kernel (m + 1) c r) r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ m) (m * (r : ℂ) ^ (m - 1) * 1) r :=
    (hasDerivAt_id' (r : ℂ)).cpow_const (.inl (by simpa using hr))
  have hsq : HasDerivAt (fun z : ℂ ↦ c * z ^ 2) (c * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 (r : ℂ)).const_mul c
  have h := (hpow.mul ((hasDerivAt_besselJEntire m _).comp (r : ℂ) hsq)).comp_ofReal
  rw [funext (kernel_def m c), kernel_def]
  refine h.congr_deriv ?_
  rw [cpow_sub _ _ hr0, cpow_add _ _ hr0, cpow_one]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The contiguous relation `r K_m = 2 (m + 1) K_{m+1} - c r K_{m+2}` of the kernel. -/
private theorem mul_kernel (m c : ℂ) (r : ℝ) :
    r * kernel m c r = 2 * (m + 1) * kernel (m + 1) c r - c * r * kernel (m + 1 + 1) c r := by
  rcases eq_or_ne (r : ℂ) 0 with hr0 | hr0
  · -- at `r = 0` both sides vanish: `K_{m+1}(0) = 0` unless `m + 1 = 0`
    rcases eq_or_ne (m + 1) 0 with hm | hm
    · simp [hr0, hm]
    · simp [hr0, kernel_def, zero_cpow hm]
  rw [kernel_def, kernel_def, kernel_def, besselJEntire_eq_mul_sub_mul m, cpow_add _ _ hr0,
    cpow_add _ _ hr0, cpow_add _ _ hr0, cpow_one, add_assoc m 1 1, one_add_one_eq_two]
  ring

/-- The entire factor of the kernel is continuous at `0`. -/
private theorem tendsto_besselJEntire_kernel (m c : ℂ) :
    Tendsto (fun r : ℝ ↦ besselJEntire m (c * (r : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 (besselJEntire m 0)) := by
  have h : Continuous fun r : ℝ ↦ besselJEntire m (c * (r : ℂ) ^ 2) :=
    (differentiable_besselJEntire m).continuous.comp (by fun_prop)
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For `0 < re m` the kernel tends to `0` at `0⁺`. -/
private theorem tendsto_kernel_zero {m : ℂ} (hm : 0 < m.re) (c : ℂ) :
    Tendsto (kernel m c) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ m) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_cpow_const_of_re_pos (z := ((0 : ℝ) : ℂ)) (by simp) hm).comp
      continuous_ofReal.continuousAt
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
    simpa [ContinuousAt, zero_cpow hm0, Function.comp_def] using
      h.tendsto.mono_left nhdsWithin_le_nhds
  rw [funext (kernel_def m c)]
  simpa using hpow.mul (tendsto_besselJEntire_kernel m c)

/-- For `0 ≤ re m` the kernel is bounded near `0⁺`, since `‖r ^ m‖ = r ^ re m ≤ 1` for
`0 < r ≤ 1`. -/
private theorem isBoundedUnder_kernel {m : ℂ} (hm : 0 ≤ m.re) (c : ℂ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ kernel m c) := by
  obtain ⟨C, hC⟩ := (tendsto_besselJEntire_kernel m c).norm.isBoundedUnder_le
  refine ⟨C, eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 hC, Ioo_mem_nhdsGT one_pos] with r hr hr1
  rw [Function.comp_apply, kernel_def, norm_mul, norm_cpow_eq_rpow_re_of_pos hr1.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hr1.1.le hr1.2.le hm)).trans hr

/-! ### The weighted Wronskian -/

variable {ν c : ℂ} {a : ℝ} {f f' f'' : ℝ → ℂ}

/-- The weighted Wronskian of `f` and the kernel, with the derivative of the kernel eliminated. -/
private noncomputable def wronskian (ν c : ℂ) (f f' : ℝ → ℂ) (r : ℝ) : ℂ :=
  kernel ν c r * (r * f' r - ν * f r) + c * r * kernel (ν + 1) c r * f r

/-- By Bessel's equation the derivative of the Wronskian is `r K_ν (Δ_ν f + c f)`. -/
private theorem hasDerivAt_wronskian {r : ℝ} (hr : 0 < r) (hf : HasDerivAt f (f' r) r)
    (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (wronskian ν c f f')
      ((f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * kernel ν c r * r +
        c * (f r * kernel ν c r * r)) r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := (hasDerivAt_id (r : ℂ)).comp_ofReal
  have h := ((hasDerivAt_kernel ν c hr).mul ((hid.mul hf').sub (hf.const_mul ν))).add
    (((hid.const_mul c).mul (hasDerivAt_kernel (ν + 1) c hr)).mul hf)
  refine h.congr_deriv ?_
  have hrec := mul_kernel ν c r
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  linear_combination (-(c * r * f r)) * hrec

/-- If `f` is bounded near `0` and the Wronskian has a limit at `0⁺`, the limit is `0`: the function
`u = K_ν f` is bounded and `r u' = W + 2 (ν K_ν f - c r K_{ν+1} f)` has the same limit. -/
private theorem wronskian_limit_eq_zero (hν : 0 < ν.re ∨ ν = 0) (ha : 0 < a)
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) {L : ℂ}
    (hL : Tendsto (wronskian ν c f f') (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) a := Ioc_mem_nhdsGT ha
  have h₁ : Tendsto (fun r ↦ ν * kernel ν c r * f r) (𝓝[>] 0) (𝓝 0) := by
    rcases hν with hν | rfl
    · exact (by simpa using (tendsto_kernel_zero hν c).const_mul ν :
        Tendsto _ _ (𝓝 (0 : ℂ))).zero_mul_isBoundedUnder_le hb
    · simp
  have h₂ : Tendsto (fun r : ℝ ↦ c * r * kernel (ν + 1) c r * f r) (𝓝[>] 0) (𝓝 0) := by
    have hre : 0 < (ν + 1).re := by
      rcases hν with hν | rfl
      · simpa using hν.trans (lt_add_one _)
      · simp
    have hr : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝 (c * (0 : ℝ))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact (by simpa using hr.mul (tendsto_kernel_zero hre c) :
      Tendsto _ _ (𝓝 (0 : ℂ))).zero_mul_isBoundedUnder_le hb
  refine eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero
    (f := fun r ↦ kernel ν c r * f r)
    (hmem.mono fun r hr ↦ (hasDerivAt_kernel ν c hr.1).mul (hf r hr)) ?_ ?_
  · have h := hL.add ((h₁.sub h₂).const_mul 2)
    rw [sub_zero, mul_zero, add_zero] at h
    refine h.congr' (hmem.mono fun r hr ↦ ?_)
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.1.ne'
    simp only [wronskian, real_smul]
    field_simp
    ring
  · have hre : 0 ≤ ν.re := by rcases hν with hν | rfl; exacts [hν.le, le_rfl]
    exact (isBoundedUnder_kernel hre c).norm_mul hb

/-- The integrand of the transform of a function bounded near `0` is integrable. -/
private theorem integrableOn_mul_kernel_mul (hν : 0 ≤ ν.re)
    (hf : ContinuousOn f (Ioc 0 a)) (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) :
    IntegrableOn (fun r : ℝ ↦ f r * kernel ν c r * r) (Ioc 0 a) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ f r * kernel ν c r * r) (Ioc 0 a) :=
    (hf.mul fun r hr ↦ (hasDerivAt_kernel ν c hr.1).continuousAt.continuousWithinAt).mul
      continuous_ofReal.continuousOn
  have hid : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ ((↑) : ℝ → ℂ)) :=
    (continuous_ofReal.norm.tendsto 0 |>.mono_left nhdsWithin_le_nhds).isBoundedUnder_le
  have hbdd := (hb.norm_mul (isBoundedUnder_kernel hν c)).norm_mul hid
  -- Near `0` the integrand is bounded, and away from `0` it is continuous on a compact interval.
  rcases le_or_gt a 0 with ha | ha
  · simp [Ioc_eq_empty ha.not_gt]
  obtain ⟨s, hs, hint⟩ := Measure.FiniteAtFilter.integrableAtFilter (μ := volume)
    ⟨_, Ioc_mem_nhdsGT ha, hcont.aestronglyMeasurable measurableSet_Ioc⟩
    (volume.finiteAt_nhdsWithin 0 (Ioi 0)) hbdd
  obtain ⟨b, hb0, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have hsub : Icc b a ⊆ Ioc 0 a := fun r hr ↦ ⟨lt_of_lt_of_le hb0 hr.1, hr.2⟩
  refine ((hint.mono_set hbs).union (hcont.mono hsub).integrableOn_Icc).mono_set fun r hr ↦ ?_
  rcases le_total r b with h | h
  · exact .inl ⟨hr.1, h⟩
  · exact .inr ⟨h, hr.2⟩

/-- The integrand of the finite Hankel transform of a function continuous on `(0, a]` and bounded
near `0` is interval integrable on `0..a`, for `0 ≤ re ν` and every real `k`. -/
theorem intervalIntegrable_finiteHankelTransform_integrand (hν : 0 ≤ ν.re) (ha : 0 ≤ a)
    (hf : ContinuousOn f (Ioc 0 a)) (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f)) (k : ℝ) :
    IntervalIntegrable (fun r ↦ f r * besselJ ν (k * r) * r) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  have h := (integrableOn_mul_kernel_mul (c := (k : ℂ) ^ 2) hν hf hb).const_mul ((k : ℂ) ^ ν)
  refine IntegrableOn.congr_fun h (fun r hr ↦ ?_) measurableSet_Ioc
  rw [besselJ_mul_ofReal ν k hr.1.le]
  ring

/-- The integrated Wronskian identity. -/
private theorem integral_besselOperator_mul_kernel (hν : 0 < ν.re ∨ ν = 0) (ha : 0 ≤ a)
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f))
    (hint : IntegrableOn (fun r : ℝ ↦
      (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * kernel ν c r * r) (Ioc 0 a)) :
    ∫ r in (0 : ℝ)..a, (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * kernel ν c r * r =
      -c * (∫ r in (0 : ℝ)..a, f r * kernel ν c r * r) + wronskian ν c f f' a := by
  rcases ha.eq_or_lt with rfl | ha
  · -- at `a = 0` the Wronskian is `-ν K_ν(0) f(0) = 0`
    rcases eq_or_ne ν 0 with rfl | hν₀
    · simp [wronskian]
    · simp [wronskian, kernel_def, zero_cpow hν₀]
  have hre : 0 ≤ ν.re := by rcases hν with hν | rfl; exacts [hν.le, le_rfl]
  have hI := integrableOn_mul_kernel_mul (c := c) hre
    (fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt) hb
  have hW : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt (wronskian ν c f f') _ r := fun r hr ↦
    hasDerivAt_wronskian hr.1 (hf r hr) (hf' r hr)
  have hlim := tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioc ha hW (hint.add (hI.const_mul c))
  have h0 := wronskian_limit_eq_zero hν ha hf hb hlim
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hint)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 (hI.const_mul c)),
    intervalIntegral.integral_const_mul] at h0
  linear_combination -h0

/-! ### The rule for the Bessel operator -/

/-- **The finite Hankel transform of the Bessel operator.** Let `0 < re ν` or `ν = 0`, let `f` be
twice differentiable on `(0, a]` and bounded near `0`, and let `k` be a real number for which the
integrand of the transform of `Δ_ν f = f'' + r⁻¹ f' - ν² r⁻² f` is integrable. Then
`𝓗 (Δ_ν f) k = -k² 𝓗 f k + J_ν(ka) (a f'(a) - ν f(a)) + k a J_{ν+1}(ka) f(a)`. -/
theorem finiteHankelTransform_besselOperator_add (hν : 0 < ν.re ∨ ν = 0) (ha : 0 ≤ a) {k : ℝ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ f))
    (hint : IntegrableOn (fun r : ℝ ↦
      (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) * besselJ ν (k * r) * r) (Ioc 0 a)) :
    finiteHankelTransform ν a (fun r ↦ f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) k =
      -(k : ℂ) ^ 2 * finiteHankelTransform ν a f k +
        (besselJ ν (k * a) * (a * f' a - ν * f a) + k * a * besselJ (ν + 1) (k * a) * f a) := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hν with hν | rfl
    · have hν₀ : ν ≠ 0 := fun h ↦ by simp [h] at hν
      simp [besselJ_zero, hν₀]
    · simp
  rcases eq_or_ne ((k : ℂ) ^ ν) 0 with hk | hk
  · obtain ⟨hk, hν₀⟩ := (cpow_eq_zero_iff _ _).1 hk
    obtain rfl := ofReal_eq_zero.1 hk
    simp [finiteHankelTransform_apply_zero hν₀, besselJ_zero, hν₀]
  -- Factor `k ^ ν` out of the kernel `J_ν(kr)`.
  have hfac (g : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
      g r * besselJ ν (k * r) * r = (k : ℂ) ^ ν * (g r * kernel ν ((k : ℂ) ^ 2) r * r) := by
    rw [besselJ_mul_ofReal ν k hr]
    ring
  have htrans (g : ℝ → ℂ) : finiteHankelTransform ν a g k =
      (k : ℂ) ^ ν * ∫ r in (0 : ℝ)..a, g r * kernel ν ((k : ℂ) ^ 2) r * r := by
    rw [finiteHankelTransform_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ hfac g ?_
    rw [uIcc_of_le ha.le] at hr
    exact hr.1
  have hint' : IntegrableOn (fun r : ℝ ↦ (f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) *
      kernel ν ((k : ℂ) ^ 2) r * r) (Ioc 0 a) := by
    refine (integrable_const_mul_iff hk.isUnit _).1 (hint.congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioc)
    exact hfac (fun r ↦ f'' r + f' r / r - ν ^ 2 / (r : ℂ) ^ 2 * f r) hr.1.le
  have hsucc : (k : ℂ) * a * besselJ (ν + 1) (k * a) =
      (k : ℂ) ^ ν * ((k : ℂ) ^ 2 * a * kernel (ν + 1) ((k : ℂ) ^ 2) a) := by
    rcases eq_or_ne (k : ℂ) 0 with hk₀ | hk₀
    · simp [hk₀]
    · rw [besselJ_mul_ofReal _ _ ha.le, cpow_add _ _ hk₀, cpow_one]
      ring
  rw [htrans, htrans, integral_besselOperator_mul_kernel hν ha.le hf hf' hb hint', hsucc,
    besselJ_mul_ofReal ν k ha.le, wronskian]
  ring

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
  have h := finiteHankelTransform_besselOperator_add hν' ha.le hf hf'
    ⟨C, eventually_map.2 (eventually_of_mem (Ioo_mem_nhdsGT hδ) hC)⟩ (k := α / a)
    (by simpa only [ofReal_div] using hint)
  rw [h, hka, hzα, mul_comm (a : ℂ) ((α / a : ℝ) : ℂ), hka]
  ring

end TauCeti
