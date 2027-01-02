/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.FractionalCalculus.Semigroup
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Continuity, differentiability and the elementary bound of the Riemann–Liouville integral

For the Riemann–Liouville fractional integral
`I^μ f(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) f(t) dt` (`TauCeti.fractionalIntegral`), the substitution
`t = x - x v` gives `I^μ f(x) = x^μ Γ(μ)⁻¹ ∫₀¹ v^(μ - 1) f(x - x v) dv` for `x ≥ 0`. The kernel
`v^(μ - 1)` no longer depends on `x`, so for `μ > 0` dominated convergence with the integrable
majorant `M v^(μ - 1)` gives the continuity of `I^μ f`, and the same majorant, with
`∫₀¹ v^(μ - 1) dv = 1/μ` and `μ Γ(μ) = Γ(μ + 1)`, gives the bound `M x^μ / Γ(μ + 1)`. The bound is
attained by `f = 1`. For `μ ≥ 1` no continuity of `f` is needed: on `[0, T]`, `I^μ f` is the
primitive of `f` or, by the semigroup law, of `I^(μ - 1) f`, so it is continuous for `f` integrable
on `(0, T]`, and `I^(μ + 1) f` has derivative `I^μ f` on `(0, T)`.

## Main results

* `TauCeti.fractionalIntegral_eq_rpow_smul_integral`: the substitution formula above, for every
  `x` and every order `μ`.
* `TauCeti.norm_fractionalIntegral_le`: for `μ > 0` and `x ≥ 0`, if `‖f‖ ≤ M` on `(0, x)`, then
  `‖I^μ f(x)‖ ≤ M x^μ / Γ(μ + 1)`.
* `TauCeti.continuousOn_fractionalIntegral`: for `μ ≥ 0` and `f` continuous on `[0, T]`, `I^μ f`
  is continuous on `[0, T]` (for `μ = 0` through Mathlib's `Γ(0)⁻¹ = 0`, which makes `I^0 f`
  vanish).
* `TauCeti.continuousOn_fractionalIntegral_of_one_le`: for `μ ≥ 1` and `f` integrable on
  `(0, T]`, `I^μ f` is continuous on `[0, T]`.
* `TauCeti.hasStrictDerivAt_fractionalIntegral_add_one` gives the strict derivative
  `(I^(μ + 1) f)' = I^μ f` for `μ > 0` and integrable `f` at interior points where `I^μ f`
  is continuous. This gives the differentiation step in the Riemann–Liouville inverse laws.
* `TauCeti.hasStrictDerivAt_fractionalIntegral_add_one_of_continuousOn`: for `μ > 0` and `f`
  continuous on `[0, T]`, `(I^(μ + 1) f)' = I^μ f` on `(0, T)`.
* `TauCeti.hasStrictDerivAt_fractionalIntegral_add_one_of_one_le`: for `μ ≥ 1` and integrable
  `f` on `(0, T]`, `(I^(μ + 1) f)' = I^μ f` on `(0, T)`.
* `IntervalIntegrable.ae_hasDerivAt_fractionalIntegral_one` gives `(I^1 f)' = f` almost everywhere
  between `0` and `T` in either orientation for interval-integrable Banach-valued data.
* `MeasureTheory.IntegrableOn.ae_hasDerivAt_fractionalIntegral_one`: for `f` integrable on
  `(0, T]` with values in a Banach space, `(I^1 f)' = f` almost everywhere on `(0, T]`.

## References

* The strict derivative proof adapts B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
  `SFIT/FractionalIntegral/RiemannLiouville.lean`,
  `hasDerivAt_riemannLiouvilleIntegral_natCast_add_one`.
* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.2, p. 14, proof p. 15.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `t = x - x v` in the fractional integral: for every `x` and every order `μ`,
`I^μ f(x) = x^μ Γ(μ)⁻¹ ∫₀¹ v^(μ - 1) f(x - x v) dv`. For `x < 0` both sides use Mathlib's real
power of a negative base. -/
theorem fractionalIntegral_eq_rpow_smul_integral (μ : ℝ) (f : ℝ → E) (x : ℝ) :
    fractionalIntegral μ f x =
      x ^ μ • (Real.Gamma μ)⁻¹ • ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- at `x = 0` both sides vanish: through `0 ^ μ = 0` for `μ ≠ 0`, through `Γ(0)⁻¹ = 0` else
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · simp [fractionalIntegral_def, Real.zero_rpow hμ]
  have hsub : ∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) • f t =
      x • ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) • f (x - x * v) := by
    have h := intervalIntegral.integral_comp_sub_mul (fun t ↦ (x - t) ^ (μ - 1) • f t) hx
      (a := 0) (b := 1) (d := x)
    simp only [mul_zero, mul_one, sub_zero, sub_self, sub_sub_cancel] at h
    rw [h, smul_inv_smul₀ hx]
  have hfac : ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) • f (x - x * v) =
      x ^ (μ - 1) • ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    rw [mul_comm x v, Real.mul_rpow_of_nonneg_left hv.1, mul_smul]
    exact smul_comm _ _ _
  have hpow : x * x ^ (μ - 1) = x ^ μ := by
    rw [mul_comm, ← Real.rpow_add_one hx, sub_add_cancel]
  simp only [fractionalIntegral_def, hsub, hfac, smul_smul, ← hpow]
  congr 1
  ring

/-- The elementary bound of the fractional integral: for `μ > 0` and `x ≥ 0`, if `‖f t‖ ≤ M` for
`0 < t < x`, then `‖I^μ f(x)‖ ≤ M x^μ / Γ(μ + 1)`. No measurability of `f` is needed. -/
theorem norm_fractionalIntegral_le {μ x M : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) {f : ℝ → E}
    (hf : ∀ t ∈ Ioo 0 x, ‖f t‖ ≤ M) :
    ‖fractionalIntegral μ f x‖ ≤ M * x ^ μ / Real.Gamma (μ + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hμ.ne']
  have hint : ‖∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)‖ ≤ M / μ := by
    calc _ ≤ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const M)
          -- the endpoint `v = 1`, where `x - x v = 0`, is a null set
          filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with v hv1 hv
          have hv1 : v < 1 := lt_of_le_of_ne hv.2 hv1
          rw [norm_smul_of_nonneg (Real.rpow_nonneg hv.1.le _)]
          refine mul_le_mul_of_nonneg_left (hf _ ⟨?_, ?_⟩) (Real.rpow_nonneg hv.1.le _)
          · nlinarith
          · nlinarith [hv.1]
      _ = M / μ := by
          rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow hμ.ne', div_eq_inv_mul]
  have hΓ := Real.Gamma_pos_of_pos hμ
  rw [fractionalIntegral_eq_rpow_smul_integral μ f x, norm_smul_of_nonneg
    (Real.rpow_nonneg hx.le _), norm_smul_of_nonneg (inv_nonneg.2 hΓ.le), Real.Gamma_add_one hμ.ne']
  calc x ^ μ * ((Real.Gamma μ)⁻¹ * ‖∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)‖)
      ≤ x ^ μ * ((Real.Gamma μ)⁻¹ * (M / μ)) := by gcongr
    _ = M * x ^ μ / (μ * Real.Gamma μ) := by field_simp

/-- The fractional integral of order `μ ≥ 0` of a function continuous on `[0, T]` is continuous
on `[0, T]`. For `μ = 0` this holds because `I^0 f` vanishes identically, through Mathlib's
`Γ(0)⁻¹ = 0`. -/
theorem continuousOn_fractionalIntegral {μ T : ℝ} (hμ : 0 ≤ μ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (fractionalIntegral μ f) (Icc 0 T) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · exact (continuousOn_const (c := (0 : E))).congr fun x _ ↦ fractionalIntegral_zero f x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  -- `x - x v` stays in `[0, T]` for `x ∈ [0, T]` and `v ∈ [0, 1]`
  have hmem : ∀ x ∈ Icc 0 T, MapsTo (fun v : ℝ ↦ x - x * v) (Icc 0 1) (Icc 0 T) :=
    fun x hx v hv ↦ ⟨by nlinarith [hx.1, hv.2], by nlinarith [hx.1, hx.2, hv.1]⟩
  have hG : ContinuousOn (fun x ↦ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)) (Icc 0 T) := by
    intro x hx
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun v ↦ v ^ (μ - 1) * M) ?_ ?_
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [uIoc_of_le zero_le_one]
      refine (Measurable.aestronglyMeasurable (by fun_prop)).smul ?_
      exact ((hf.comp (by fun_prop) (hmem y hy)).aestronglyMeasurable measurableSet_Icc).mono_set
        Ioc_subset_Icc_self
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine ae_of_all _ fun v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hv
      rw [norm_smul_of_nonneg (Real.rpow_nonneg hv.1.le _)]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem y hy (Ioc_subset_Icc_self hv)))
        (Real.rpow_nonneg hv.1.le _)
    · refine ae_of_all _ fun v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hv
      exact continuousWithinAt_const.smul ((hf _ (hmem x hx (Ioc_subset_Icc_self hv))).comp
        (f := fun y ↦ y - y * v) (by fun_prop) fun y hy ↦ hmem y hy (Ioc_subset_Icc_self hv))
  exact ((Real.continuous_rpow_const hμ.le).continuousOn.smul (continuousOn_const.smul hG)).congr
    fun x _ ↦ fractionalIntegral_eq_rpow_smul_integral μ f x

/-- For `μ ≥ 1` and `f` integrable on `(0, T]`, the fractional integral `I^μ f` is continuous on
`[0, T]`. -/
theorem continuousOn_fractionalIntegral_of_one_le {μ T : ℝ} (hμ : 1 ≤ μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) : ContinuousOn (fractionalIntegral μ f) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  -- on `[0, T]`, `I^μ f` is the primitive of `f` (for `μ = 1`) or of `I^(μ - 1) f` (for `μ > 1`)
  obtain ⟨g, hg, hfg⟩ : ∃ g : ℝ → E, IntegrableOn g (Ioc 0 T) ∧
      EqOn (fractionalIntegral μ f) (fun x ↦ ∫ t in (0 : ℝ)..x, g t) (Icc 0 T) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · exact ⟨f, hf, fun x _ ↦ fractionalIntegral_one f x⟩
    refine ⟨fractionalIntegral (μ - 1) f, integrableOn_fractionalIntegral (by linarith) hf,
      fun x hx ↦ ?_⟩
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp [fractionalIntegral_def]
    have h := fractionalIntegral_fractionalIntegral (ν := μ - 1) one_pos (by linarith) hf
      (Or.inl (by linarith)) ⟨hx0, hx.2⟩
    rw [add_sub_cancel, fractionalIntegral_one] at h
    exact h.symm
  refine ContinuousOn.congr ?_ hfg
  have hg' : IntegrableOn g (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).2 hg
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hg'

/-- For positive `μ` and integrable data, `I^(μ + 1) f` has strict derivative `I^μ f`
at each interior point where the latter is continuous. -/
theorem hasStrictDerivAt_fractionalIntegral_add_one {μ T x : ℝ} (hμ : 0 < μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T)
    (hc : ContinuousAt (fractionalIntegral μ f) x) :
    HasStrictDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [fractionalIntegral_of_not_completeSpace hE]
    exact hasStrictDerivAt_const x 0
  have hi := integrableOn_fractionalIntegral hμ.le hf
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
    (hi.mono_set (Ioc_subset_Ioc_right hx.2.le))
  refine (intervalIntegral.integral_hasStrictDerivAt_right hi'
    ⟨Ioc 0 T, Ioc_mem_nhds hx.1 hx.2, hi.aestronglyMeasurable⟩
    hc).congr_of_eventuallyEq ?_
  -- `I^(μ + 1) f = I^1 I^μ f` on `(0, T)`
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [add_comm μ 1, ← fractionalIntegral_one, fractionalIntegral_fractionalIntegral one_pos
    hμ hf (Or.inl (by linarith)) (Ioo_subset_Ioc_self hy)]

/-- For `μ > 0` and `f` continuous on `[0, T]`, `I^(μ + 1) f` has strict derivative `I^μ f`
throughout `(0, T)`. -/
theorem hasStrictDerivAt_fractionalIntegral_add_one_of_continuousOn {μ T x : ℝ} (hμ : 0 < μ)
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasStrictDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x :=
  hasStrictDerivAt_fractionalIntegral_add_one hμ
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hx
    ((continuousOn_fractionalIntegral hμ.le hf).continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- At orders `μ ≥ 1` integrability alone gives strict differentiability of `I^(μ + 1) f`
with derivative `I^μ f` throughout `(0, T)`. -/
theorem hasStrictDerivAt_fractionalIntegral_add_one_of_one_le {μ T x : ℝ} (hμ : 1 ≤ μ)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasStrictDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x :=
  hasStrictDerivAt_fractionalIntegral_add_one (one_pos.trans_le hμ) hf hx
    ((continuousOn_fractionalIntegral_of_one_le hμ hf).continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- For Banach-space-valued integrable data, `I^1 f` has derivative `f` almost everywhere
between `0` and `T`, in either orientation. -/
theorem _root_.IntervalIntegrable.ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E]
    {T : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ x ∂(volume.restrict (uIcc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rw [funext (fractionalIntegral_one f)]
  filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_uIcc] with x hx hxT
  exact hx hxT 0 left_mem_uIcc

/-- For Banach-space-valued data integrable on `(0, T]`, `I^1 f` has derivative `f`
almost everywhere on that interval. -/
theorem _root_.MeasureTheory.IntegrableOn.ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E]
    {T : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have hfI : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf
  exact ae_restrict_of_ae_restrict_of_subset (by
    rw [uIcc_of_le hT.le]
    exact Ioc_subset_Icc_self)
    hfI.ae_hasDerivAt_fractionalIntegral_one

end TauCeti
