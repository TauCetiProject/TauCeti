/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Weakly singular Duhamel integrals

Let `S t : Y →L[ℝ] X`, `t > 0`, be a strongly continuous family of operators with the singular
bound `‖S t‖ ≤ C t ^ (-a)`, `a < 1`, as given by the smoothing estimates of a parabolic equation.
Let `f : ℝ → Y` be a forcing term such that `s ↦ s ^ b • f s` is continuous on `[0, T]`, where
`0 < b < 1`; that is, `f` is continuous on `(0, T]` and `s ^ b ‖f s‖ → 0` as `s → 0⁺`. This file
studies the Duhamel integral

`D t = ∫ s in 0..t, S (t - s) (f s)`.

The substitution `s = t τ` moves the interval of integration to `[0, 1]` and gives, with the
integrable kernel `τ ^ (-b) (1 - τ) ^ (-a)`, the scale-invariant estimate

`‖t ^ (a + b - 1) • D t‖ ≤ ∫₀¹ C τ ^ (-b) (1 - τ) ^ (-a) ‖(t τ) ^ b • f (t τ)‖ dτ`.

Dominated convergence then shows that `t ↦ t ^ (a + b - 1) • D t` is again continuous on `[0, T]`,
with value `0` at `t = 0`. These are the estimates that close the fixed-point argument for
semilinear parabolic equations with data in a scale-invariant space, in function spaces with a
time weight.

The last result is a uniqueness statement of Grönwall type for the same kernels. If
`φ t ≤ ∫₀¹ k τ (α (t τ) φ (t τ)) dτ` with `k` integrable, `α` continuous and `α 0 = 0`, then
`φ = 0`. No smallness of `α` away from `0` is needed.

## Main results

* `TauCeti.intervalIntegrable_clm_apply_of_norm_le_rpow`: the Duhamel integral converges.
* `TauCeti.norm_rpow_smul_integral_clm_apply_le`: the scale-invariant estimate, and
  `TauCeti.norm_rpow_smul_integral_clm_apply_le_beta`: the bound with the constant
  `C * Β(1 - b, 1 - a)`.
* `TauCeti.continuousOn_rpow_smul_integral_clm_apply`: the weighted Duhamel integral is
  continuous up to `t = 0`.
* `TauCeti.eqOn_zero_of_le_integral_mul_comp_mul`: the uniqueness statement.

## References

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, Lecture Notes in Mathematics
  840, Springer (1981), Chapter 7, for weakly singular integral inequalities.
* T. Kato, *Strong `Lᵖ`-solutions of the Navier–Stokes equation in `ℝᵐ`*, Math. Z. 187 (1984),
  471–480, for the use of the time weights.
-/

public section

namespace TauCeti

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

section Duhamel

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {S : ℝ → Y →L[ℝ] X} {f : ℝ → Y} {a b C T t : ℝ}

/-- The kernel `τ ^ (-b) * (1 - τ) ^ (-a)` is the integrand of a beta integral. -/
private theorem intervalIntegrable_kernel (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-b) * (1 - τ) ^ (-a)) volume 0 1 := by
  simpa only [sub_sub_cancel_left] using intervalIntegrable_rpow_mul_one_sub_rpow
    (sub_pos.2 hb) (sub_pos.2 ha) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- The Duhamel integrand after the substitution `s = t τ`, with the time weight. -/
private theorem rpow_smul_clm_apply_eq (ht : 0 < t) {τ : ℝ} (hτ : 0 < τ) :
    (t ^ (a + b)) • S (t - t * τ) (f (t * τ)) =
      (τ ^ (-b) * t ^ a) • S (t * (1 - τ)) ((t * τ) ^ b • f (t * τ)) := by
  rw [map_smul, smul_smul, mul_one_sub, Real.mul_rpow ht.le hτ.le, Real.rpow_add ht,
    Real.rpow_neg hτ.le]
  congr 1
  field_simp

/-- The scale-invariant pointwise bound on the Duhamel integrand. -/
private theorem norm_rpow_smul_clm_apply_le (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (ht : 0 < t) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ‖(t ^ (a + b)) • S (t - t * τ) (f (t * τ))‖ ≤
      C * (τ ^ (-b) * (1 - τ) ^ (-a) * ‖(t * τ) ^ b • f (t * τ)‖) := by
  have hτ1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have hτb : 0 < τ ^ (-b) := Real.rpow_pos_of_pos hτ.1 _
  have _ : 0 < t ^ a := Real.rpow_pos_of_pos ht _
  rw [rpow_smul_clm_apply_eq ht hτ.1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc τ ^ (-b) * t ^ a * ‖S (t * (1 - τ)) ((t * τ) ^ b • f (t * τ))‖
      ≤ τ ^ (-b) * t ^ a * (C * (t * (1 - τ)) ^ (-a) * ‖(t * τ) ^ b • f (t * τ)‖) := by
        gcongr
        exact (S _).le_of_opNorm_le (hSC _ (by positivity)) _
    _ = _ := by
        rw [Real.mul_rpow ht.le hτ1.le, Real.rpow_neg ht.le]
        field_simp

/-- A point `t τ` with `t ∈ [0, T]` and `τ ∈ (0, 1]` lies in `[0, T]`. -/
private theorem mul_mem_Icc (ht : t ∈ Icc 0 T) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    t * τ ∈ Icc 0 T :=
  ⟨mul_nonneg ht.1 hτ.1, (mul_le_of_le_one_right ht.1 hτ.2).trans ht.2⟩

/-- The constant of the singular bound is nonnegative. -/
private theorem nonneg_of_norm_le_rpow (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a)) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (hSC 1 one_pos)

/-- A strongly continuous family with the singular bound is jointly continuous on `t > 0`. -/
private theorem continuousWithinAt_clm_apply (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a)) {Z : Type*} [TopologicalSpace Z] {u : Set Z}
    {z₀ : Z} {r : Z → ℝ} {g : Z → Y} (hr : ContinuousWithinAt r u z₀) (hr₀ : 0 < r z₀)
    (hg : ContinuousWithinAt g u z₀) :
    ContinuousWithinAt (fun z ↦ S (r z) (g z)) u z₀ := by
  have hlt : Tendsto (fun z ↦ C * r z ^ (-a)) (𝓝[u] z₀) (𝓝 (C * r z₀ ^ (-a))) :=
    (hr.rpow_const (.inl hr₀.ne')).const_mul C
  refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (C := C * r z₀ ^ (-a) + 1) ?_
    (((hS (g z₀)).continuousAt (Ioi_mem_nhds hr₀)).tendsto.comp hr) hg
  filter_upwards [hlt.eventually_le_const (lt_add_one _), hr.eventually_const_lt hr₀] with z hz hz₀
  exact (hSC _ hz₀).trans hz

/-- The kernel is nonnegative on `[0, 1]`. -/
private theorem kernel_nonneg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ τ ^ (-b) * (1 - τ) ^ (-a) :=
  mul_nonneg (Real.rpow_nonneg hτ.1 _) (Real.rpow_nonneg (sub_nonneg.2 hτ.2) _)

/-- A bound on the weighted forcing gives a bound by a multiple of the kernel. -/
private theorem kernel_mul_norm_le (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a)) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 T, ‖s ^ b • f s‖ ≤ M) (ht : t ∈ Icc 0 T) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    C * (τ ^ (-b) * (1 - τ) ^ (-a) * ‖(t * τ) ^ b • f (t * τ)‖) ≤
      C * (τ ^ (-b) * (1 - τ) ^ (-a) * M) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _ (mul_mem_Icc ht hτ))
    (kernel_nonneg hτ)) (nonneg_of_norm_le_rpow hSC)

/-- The rescaled weighted forcing is continuous in the time variable. -/
private theorem continuousWithinAt_comp_mul
    (hf : ContinuousOn (fun s ↦ s ^ b • f s) (Icc 0 T)) (ht : t ∈ Icc 0 T) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContinuousWithinAt (fun t ↦ (t * τ) ^ b • f (t * τ)) (Icc 0 T) t :=
  (hf _ (mul_mem_Icc ht hτ)).comp (f := (· * τ)) (by fun_prop) fun _ hs ↦ mul_mem_Icc hs hτ

/-- A multiple of the kernel by a rescaled continuous function is integrable. -/
private theorem intervalIntegrable_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (ha : a < 1) (hb : b < 1) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ C * (τ ^ (-b) * (1 - τ) ^ (-a) * g (t * τ))) volume 0 1 := by
  refine ((intervalIntegrable_kernel ha hb).mul_continuousOn ?_).const_mul C
  rw [uIcc_of_le zero_le_one]
  exact hg.comp (by fun_prop) fun τ hτ ↦ mul_mem_Icc ht hτ

/-- The time weight moves inside the Duhamel integral under the substitution `s = t τ`. -/
private theorem rpow_smul_integral_clm_apply_eq (ht : 0 < t) :
    t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s) =
      ∫ τ in 0..1, t ^ (a + b) • S (t - t * τ) (f (t * τ)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s ↦ S (t - s) (f s)) t
  rw [mul_zero, mul_one] at h
  rw [← h, smul_smul, intervalIntegral.integral_smul, ← Real.rpow_add_one ht.ne', sub_add_cancel]

/-- **The scale-invariant estimate for a weakly singular Duhamel integral.** Let
`‖S t‖ ≤ C t ^ (-a)` for `t > 0`, with `a < 1`, let `b < 1`, and let `‖s ^ b • f s‖ ≤ g s` for
`s ∈ [0, t]`, where `t ≥ 0` and `g` is continuous on `[0, t]`. Then the norm of
`t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)` is at most
`∫₀¹ C τ ^ (-b) (1 - τ) ^ (-a) g (t τ) dτ`. -/
theorem norm_rpow_smul_integral_clm_apply_le (ha : a < 1) (hb : b < 1)
    (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a)) (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 t)) (hfg : ∀ s ∈ Icc 0 t, ‖s ^ b • f s‖ ≤ g s) :
    ‖t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)‖ ≤
      ∫ τ in 0..1, C * (τ ^ (-b) * (1 - τ) ^ (-a) * g (t * τ)) := by
  have hC := nonneg_of_norm_le_rpow hSC
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hfg' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(t * τ) ^ b • f (t * τ)‖ ≤ g (t * τ) := fun τ hτ ↦
    hfg _ (mul_mem_Icc ht' hτ)
  rcases ht.eq_or_lt with rfl | ht₀
  · rw [intervalIntegral.integral_same, smul_zero, norm_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
      mul_nonneg hC (mul_nonneg (kernel_nonneg hτ) ((norm_nonneg _).trans (hfg' τ hτ)))
  rw [rpow_smul_integral_clm_apply_eq ht₀]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (intervalIntegrable_bound hg ha hb ht')
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with τ hτ1 hτ
  have hτ' := Ioc_subset_Icc_self hτ
  exact (norm_rpow_smul_clm_apply_le hSC ht₀ ⟨hτ.1, hτ.2.lt_of_ne hτ1⟩).trans <|
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfg' τ hτ') (kernel_nonneg hτ')) hC

/-- **The Duhamel integral in weighted spaces.** Let `‖S t‖ ≤ C t ^ (-a)` for `t > 0`, with
`a < 1`, let `b < 1`, and let `‖s ^ b • f s‖ ≤ M` for `s ∈ [0, t]`, where `t ≥ 0`. Then
`‖t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)‖ ≤ C Β(1 - b, 1 - a) M`. -/
theorem norm_rpow_smul_integral_clm_apply_le_beta (ha : a < 1) (hb : b < 1)
    (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a)) (ht : 0 ≤ t) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 t, ‖s ^ b • f s‖ ≤ M) :
    ‖t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)‖ ≤ C * beta (1 - b) (1 - a) * M := by
  refine (norm_rpow_smul_integral_clm_apply_le ha hb hSC ht continuousOn_const hM).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, ← mul_assoc,
    ← integral_rpow_mul_one_sub_rpow (sub_pos.2 hb) (sub_pos.2 ha)]
  simp only [sub_sub_cancel_left]

variable (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
  (hf : ContinuousOn (fun s ↦ s ^ b • f s) (Icc 0 T))

include hS hSC hf

/-- The rescaled Duhamel integrand is almost everywhere strongly measurable: it is continuous on
`(0, 1)`. -/
private theorem aestronglyMeasurable_integrand (ht : t ∈ Ioc 0 T) :
    AEStronglyMeasurable (fun τ ↦ t ^ (a + b) • S (t - t * τ) (f (t * τ)))
      (volume.restrict (Ι 0 1)) := by
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine (ContinuousOn.congr (f := fun τ ↦
    (τ ^ (-b) * t ^ a) • S (t * (1 - τ)) ((t * τ) ^ b • f (t * τ))) ?_
    fun τ (hτ : τ ∈ Ioo (0 : ℝ) 1) ↦ rpow_smul_clm_apply_eq ht.1 hτ.1).aestronglyMeasurable
      measurableSet_Ioo
  intro τ hτ
  have hmem : MapsTo (t * ·) (Ioo (0 : ℝ) 1) (Icc 0 T) := fun σ hσ ↦
    mul_mem_Icc (Ioc_subset_Icc_self ht) (Ioo_subset_Icc_self hσ)
  refine ((continuousWithinAt_id.rpow_const (.inl hτ.1.ne')).mul_const _).smul
    (continuousWithinAt_clm_apply hS hSC (by fun_prop) (mul_pos ht.1 (sub_pos.2 hτ.2)) ?_)
  exact (hf _ (hmem hτ)).comp (by fun_prop) hmem

/-- **Convergence of a weakly singular Duhamel integral.** Let `S` be strongly continuous on
`(0, ∞)` with `‖S t‖ ≤ C t ^ (-a)`, and let `s ↦ s ^ b • f s` be continuous on `[0, T]`, where
`a, b < 1`. Then `s ↦ S (t - s) (f s)` is integrable on `[0, t]` for every `t ∈ [0, T]`. -/
theorem intervalIntegrable_clm_apply_of_norm_le_rpow (ha : a < 1) (hb : b < 1)
    (ht : t ∈ Icc 0 T) : IntervalIntegrable (fun s ↦ S (t - s) (f s)) volume 0 t := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact .refl
  have h : IntervalIntegrable (fun τ ↦ t ^ (a + b) • S (t - t * τ) (f (t * τ))) volume 0 1 := by
    refine (intervalIntegrable_bound (C := C) hf.norm ha hb ht).mono_fun'
      (aestronglyMeasurable_integrand hS hSC hf ⟨ht₀, ht.2⟩) ?_
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact norm_rpow_smul_clm_apply_le hSC ht₀ hτ
  have h' := (h.smul (t ^ (a + b))⁻¹)
  simp only [Pi.smul_def, inv_smul_smul₀ (Real.rpow_pos_of_pos ht₀ _).ne'] at h'
  rw [← zero_div t, ← div_self ht₀.ne'] at h'
  exact (IntervalIntegrable.comp_mul_left_iff (f := fun s ↦ S (t - s) (f s)) ht₀.ne').1 h'

/-- Continuity of the weighted Duhamel integral at a positive time, by dominated convergence for
the rescaled integrands. -/
private theorem continuousWithinAt_rpow_smul_integral_of_pos (ha : a < 1) (hb : b < 1)
    (ht : t ∈ Ioc 0 T) :
    ContinuousWithinAt (fun t ↦ t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)) (Icc 0 T) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hev : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Ioc 0 T :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds ht.1))).mono fun s hs ↦ ⟨hs.2, hs.1.2⟩
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun t ↦
    ∫ τ in 0..1, t ^ (a + b) • S (t - t * τ) (f (t * τ))) ?_
    (hev.mono fun s hs ↦ rpow_smul_integral_clm_apply_eq hs.1)
    (rpow_smul_integral_clm_apply_eq ht.1)
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun τ ↦ C * (τ ^ (-b) * (1 - τ) ^ (-a) * M))
    (hev.mono fun s hs ↦ aestronglyMeasurable_integrand hS hSC hf hs) ?_
    (((intervalIntegrable_kernel ha hb).mul_const M).const_mul C) ?_
  · filter_upwards [hev] with s hs
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with τ hτ1 hτ
    rw [uIoc_of_le zero_le_one] at hτ
    exact (norm_rpow_smul_clm_apply_le hSC hs.1 ⟨hτ.1, hτ.2.lt_of_ne hτ1⟩).trans
      (kernel_mul_norm_le hSC hM (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self hτ))
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with τ hτ1 hτ
    rw [uIoc_of_le zero_le_one] at hτ
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun t ↦
      (τ ^ (-b) * t ^ a) • S (t * (1 - τ)) ((t * τ) ^ b • f (t * τ))) ?_
      (hev.mono fun s hs ↦ rpow_smul_clm_apply_eq hs.1 hτ.1) (rpow_smul_clm_apply_eq ht.1 hτ.1)
    exact ((continuousWithinAt_id.rpow_const (.inl ht.1.ne')).const_mul _).smul
      (continuousWithinAt_clm_apply hS hSC (by fun_prop)
        (mul_pos ht.1 (sub_pos.2 (hτ.2.lt_of_ne hτ1)))
        (continuousWithinAt_comp_mul hf (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hτ)))

/-- **Continuity of a weakly singular Duhamel integral up to the initial time.** Let `S` be
strongly continuous on `(0, ∞)` with `‖S t‖ ≤ C t ^ (-a)`, and let `s ↦ s ^ b • f s` be continuous
on `[0, T]`, where `a < 1` and `0 < b < 1`. Then
`t ↦ t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)` is continuous on `[0, T]`. Its value at `0`
is `0`. -/
theorem continuousOn_rpow_smul_integral_clm_apply (ha : a < 1) (hb₀ : 0 < b) (hb : b < 1) :
    ContinuousOn (fun t ↦ t ^ (a + b - 1) • ∫ s in 0..t, S (t - s) (f s)) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  intro t₀ ht₀
  rcases ht₀.1.eq_or_lt with rfl | hpos
  swap
  · exact continuousWithinAt_rpow_smul_integral_of_pos hS hSC hf ha hb ⟨hpos, ht₀.2⟩
  -- At `t = 0` the scale-invariant estimate tends to `0`, because the weighted forcing does.
  rw [ContinuousWithinAt, intervalIntegral.integral_same, smul_zero]
  refine squeeze_zero_norm' (a := fun t ↦ ∫ τ in 0..1,
    C * (τ ^ (-b) * (1 - τ) ^ (-a) * ‖(t * τ) ^ b • f (t * τ)‖))
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      norm_rpow_smul_integral_clm_apply_le ha hb hSC ht.1
        (hf.norm.mono (Icc_subset_Icc_right ht.2)) fun _ _ ↦ le_rfl) ?_
  have hlim : ContinuousWithinAt (fun t ↦ ∫ τ in 0..1,
      C * (τ ^ (-b) * (1 - τ) ^ (-a) * ‖(t * τ) ^ b • f (t * τ)‖)) (Icc 0 T) 0 := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun τ ↦ C * (τ ^ (-b) * (1 - τ) ^ (-a) * M))
      (eventually_mem_nhdsWithin.mono fun t ht ↦
        (intervalIntegrable_bound hf.norm ha hb ht).aestronglyMeasurable_restrict_uIoc)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ .of_forall fun τ hτ ↦ ?_)
      (((intervalIntegrable_kernel ha hb).mul_const M).const_mul C) (.of_forall fun τ hτ ↦ ?_)
    all_goals
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ' := Ioc_subset_Icc_self hτ
    · rw [Real.norm_of_nonneg (mul_nonneg (nonneg_of_norm_le_rpow hSC)
        (mul_nonneg (kernel_nonneg hτ') (norm_nonneg _)))]
      exact kernel_mul_norm_le hSC hM ht hτ'
    · exact ((continuousWithinAt_comp_mul hf ht₀ hτ').norm.const_mul _).const_mul C
  simpa [ContinuousWithinAt, Real.zero_rpow hb₀.ne'] using hlim

end Duhamel

/-- The exponentially weighted integrals `∫₀¹ |k τ| exp (-L δ (1 - τ)) dτ`, `δ > 0`, tend to `0` as
`L → ∞`. -/
private theorem tendsto_integral_abs_mul_exp {k : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hk : IntervalIntegrable k volume 0 1) :
    Tendsto (fun L : ℕ ↦ ∫ τ in (0 : ℝ)..1, |k τ| * Real.exp (-(L * (δ * (1 - τ)))))
      atTop (𝓝 0) := by
  have hzero : ∫ _ in (0 : ℝ)..1, (0 : ℝ) = 0 := intervalIntegral.integral_zero
  refine Eq.subst (motive := fun z ↦ Tendsto _ atTop (𝓝 z)) hzero ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun τ ↦ |k τ|)
    (.of_forall fun L ↦ (hk.abs.mul_continuousOn
      (by fun_prop)).aestronglyMeasurable_restrict_uIoc) ?_ hk.abs ?_
  · refine .of_forall fun L ↦ .of_forall fun τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ
    rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    have := sub_nonneg.2 hτ.2
    positivity
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with τ hτ1 hτ
    rw [uIoc_of_le zero_le_one] at hτ
    have hpos : 0 < δ * (1 - τ) := mul_pos hδ (sub_pos.2 (hτ.2.lt_of_ne hτ1))
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)).const_mul |k τ|

/-- A large exponential weight makes the integral operator with kernel `|k τ| |α (t τ)|` a
contraction: near `t = 0` because `α` is small there, and away from `t = 0` because of the
weight. -/
private theorem exists_integral_mul_exp_le {k α : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk : IntervalIntegrable k volume 0 1) (hα : ContinuousOn α (Icc 0 T)) (hα₀ : α 0 = 0) :
    ∃ L : ℕ, ∃ θ < 1, ∀ t ∈ Icc 0 T,
      ∫ τ in 0..1, |k τ| * (|α (t * τ)| * Real.exp (-(L * (t * (1 - τ))))) ≤ θ := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (left_mem_Icc.2 hT))
  set K := ∫ τ in (0 : ℝ)..1, |k τ|
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  obtain ⟨δ, hδ, hαδ⟩ : ∃ δ > 0, ∀ t ∈ Icc 0 T, t < δ → |α t| ≤ (2 * (K + 1))⁻¹ := by
    have hlim : Tendsto (fun t ↦ |α t|) (𝓝[Icc 0 T] 0) (𝓝 0) := by
      simpa [hα₀] using (hα 0 (left_mem_Icc.2 hT)).tendsto.abs
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hlim.eventually_le_const (by positivity : 0 < (2 * (K + 1))⁻¹))
    refine ⟨δ, hδ, fun t ht htδ ↦ hsub ⟨?_, ht⟩⟩
    rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
  -- Away from `0` the exponentially weighted integral of `|k|` is small for large `L`.
  obtain ⟨L, hL⟩ := (((tendsto_integral_abs_mul_exp hδ hk).const_mul A).eventually_lt_const
    (by simp : A * 0 < 1 / 2)).exists
  refine ⟨L, 1 / 2, by norm_num, fun t ht ↦ ?_⟩
  have hint : IntervalIntegrable
      (fun τ ↦ |k τ| * (|α (t * τ)| * Real.exp (-(L * (t * (1 - τ)))))) volume 0 1 := by
    refine hk.abs.mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    exact (hα.comp (by fun_prop) fun τ hτ ↦ mul_mem_Icc ht hτ).abs.mul (by fun_prop)
  rcases lt_or_ge t δ with htδ | htδ
  · calc ∫ τ in 0..1, |k τ| * (|α (t * τ)| * Real.exp (-(L * (t * (1 - τ)))))
        ≤ ∫ τ in (0 : ℝ)..1, |k τ| * (2 * (K + 1))⁻¹ := by
          refine intervalIntegral.integral_mono_on zero_le_one hint (hk.abs.mul_const _)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2
            (neg_nonpos.2 ?_))).trans (hαδ _ (mul_mem_Icc ht hτ)
              ((mul_le_of_le_one_right ht.1 hτ.2).trans_lt htδ))
          exact mul_nonneg L.cast_nonneg (mul_nonneg ht.1 (sub_nonneg.2 hτ.2))
      _ = K * (2 * (K + 1))⁻¹ := intervalIntegral.integral_mul_const _ _
      _ ≤ 1 / 2 := by
          field_simp
          linarith
  · calc ∫ τ in 0..1, |k τ| * (|α (t * τ)| * Real.exp (-(L * (t * (1 - τ)))))
        ≤ ∫ τ in (0 : ℝ)..1, A * (|k τ| * Real.exp (-(L * (δ * (1 - τ))))) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint
            ((hk.abs.mul_continuousOn (by fun_prop)).const_mul A) fun τ hτ ↦ ?_
          rw [mul_left_comm A]
          have := sub_nonneg.2 hτ.2
          gcongr
          exact hA _ (mul_mem_Icc ht hτ)
      _ ≤ 1 / 2 := by
          rw [intervalIntegral.integral_const_mul]
          exact hL.le

/-- The pointwise bound on the integrand used in `eqOn_zero_of_le_integral_mul_comp_mul`. -/
private theorem exp_mul_le {κ α φ m L t τ : ℝ} (hφ₀ : 0 ≤ φ)
    (hφ : φ ≤ Real.exp (L * (t * τ)) * m) :
    Real.exp (-(L * t)) * (κ * (α * φ)) ≤
      |κ| * (|α| * Real.exp (-(L * (t * (1 - τ))))) * m := by
  have hexp : Real.exp (-(L * (t * (1 - τ)))) =
      Real.exp (-(L * t)) * Real.exp (L * (t * τ)) := by
    rw [← Real.exp_add]
    ring_nf
  calc Real.exp (-(L * t)) * (κ * (α * φ))
      ≤ Real.exp (-(L * t)) * (|κ| * (|α| * φ)) := by
        rw [← mul_assoc κ, ← mul_assoc |κ|, ← abs_mul]
        gcongr
        exact le_abs_self _
    _ ≤ Real.exp (-(L * t)) * (|κ| * (|α| * (Real.exp (L * (t * τ)) * m))) := by gcongr
    _ = _ := by
        rw [hexp]
        ring

/-- **Uniqueness for scale-invariant integral inequalities.** Let `k` be integrable on `[0, 1]`,
let `α` and `φ` be continuous on `[0, T]` with `α 0 = 0` and `φ` nonnegative, and suppose that
`φ t ≤ ∫₀¹ k τ (α (t τ) φ (t τ)) dτ` for every `t ∈ [0, T]`. Then `φ = 0` on `[0, T]`.

The condition `α 0 = 0` cannot be dropped: for `α = 1`, constant `k = 1 + r` with `r > 0` and
`φ t = t ^ r`, the inequality is an equality. -/
theorem eqOn_zero_of_le_integral_mul_comp_mul {k α φ : ℝ → ℝ} {T : ℝ}
    (hk : IntervalIntegrable k volume 0 1) (hα : ContinuousOn α (Icc 0 T)) (hα₀ : α 0 = 0)
    (hφ : ContinuousOn φ (Icc 0 T)) (hφ₀ : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ ∫ τ in 0..1, k τ * (α (t * τ) * φ (t * τ))) :
    EqOn φ 0 (Icc 0 T) := by
  rcases (Icc 0 T).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨L, θ, hθ, hLθ⟩ := exists_integral_mul_exp_le (nonempty_Icc.1 hne) hk hα hα₀
  -- Evaluate the inequality at a maximum `t₀` of `exp (-L t) φ t`.
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (f := fun t ↦ Real.exp (-(L * t)) * φ t) ((by fun_prop : ContinuousOn _ _).mul hφ)
  set m := Real.exp (-(L * t₀)) * φ t₀
  have hm₀ : 0 ≤ m := mul_nonneg (Real.exp_nonneg _) (hφ₀ _ ht₀)
  have hle : ∀ t ∈ Icc 0 T, φ t ≤ Real.exp (L * t) * m := fun t ht ↦ by
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact hmax ht
  have hcomp : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) →
      ContinuousOn (fun τ ↦ g (t₀ * τ)) (uIcc 0 1) := fun hg ↦ by
    rw [uIcc_of_le zero_le_one]
    exact hg.comp (by fun_prop) fun τ hτ ↦ mul_mem_Icc ht₀ hτ
  have key : m ≤ θ * m := by
    calc m ≤ Real.exp (-(L * t₀)) * ∫ τ in 0..1, k τ * (α (t₀ * τ) * φ (t₀ * τ)) :=
          mul_le_mul_of_nonneg_left (h t₀ ht₀) (Real.exp_nonneg _)
      _ ≤ ∫ τ in 0..1, |k τ| * (|α (t₀ * τ)| * Real.exp (-(L * (t₀ * (1 - τ))))) * m := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hk.mul_continuousOn ((hcomp hα).mul (hcomp hφ))).const_mul _)
            ((hk.abs.mul_continuousOn ((hcomp hα).abs.mul (by fun_prop))).mul_const m)
            fun τ hτ ↦ ?_
          have hτ₀ := mul_mem_Icc ht₀ hτ
          exact exp_mul_le (hφ₀ _ hτ₀) (hle _ hτ₀)
      _ ≤ θ * m := by
          rw [intervalIntegral.integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hLθ t₀ ht₀) hm₀
  have hm : m = 0 := by nlinarith
  intro t ht
  have := hle t ht
  rw [hm, mul_zero] at this
  exact le_antisymm this (hφ₀ t ht)

end TauCeti
