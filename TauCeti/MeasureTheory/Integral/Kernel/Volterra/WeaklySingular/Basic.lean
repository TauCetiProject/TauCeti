/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Weakly singular Volterra equations of the second kind

Let `α < 1`, let `K` be a kernel with values in the bounded operators of a real normed space `E`,
continuous on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}`, and let `g` be continuous on `[0, T]` with
values in `E`. The Volterra equation

`y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds`, `t ∈ [0, T]`,

has exactly one continuous solution. No smallness of `K` or `T` is assumed. For `0 < α < 1` the
kernel `(t - s)^(-α) K(t, s)` is unbounded, but integrable, at the diagonal `s = t`; for `α ≤ 0` it
is continuous.

The integral is a continuous function of `t`, by the substitution `s = t τ`, so the right-hand side
of the equation is a map of `C([0, T], E)`. After multiplication of the equation by `exp (-L t)` the
kernel acquires the factor `exp (-L (t - s))`, and the bound
`∫₀ᵗ (t - s)^(-α) exp (-L (t - s)) ds ≤ L^(α - 1) Γ(1 - α)`
(from Euler's integral, `TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_le`) makes this map a
contraction for large `L`.

For real-valued `K` and `g`, the solution is also given by a resolvent kernel: there is `Q`
continuous on the triangle with

`y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) Q(t, s) g(s) ds`

for every real-valued `g` continuous on `[0, T]`. The resolvent kernel `(t - s)^(-α) Q(t, s)`
satisfies the resolvent equation
`R(t, s) = (t - s)^(-α) K(t, s) + ∫ₛᵗ (t - v)^(-α) K(t, v) R(v, s) dv`. After the substitution
`v = s + (t - s) τ`, this is the equation
`Q(t, s) = K(t, s) + (t - s)^(1 - α) ∫₀¹ τ^(-α) (1 - τ)^(-α) K(t, v) Q(v, s) dτ` for `Q`, whose
right-hand side is continuous on the whole triangle. The weight `exp (-L (t - s))` makes it a
contraction in the continuous functions on the triangle. The solution formula follows from the
resolvent equation by Fubini's theorem on the triangle `0 ≤ w ≤ s ≤ t`, where
`(t - s)^(-α) (s - w)^(-α)` is the integrand of a convolution of two integrable functions, hence
integrable on the triangle.

## Main results

* `TauCeti.integral_mul_sub_rpow_smul`: the substitution `s = c τ`, `c ≥ 0`, in
  `∫₀ᶜᵗ (c t - s)^p F(s) ds`.
* `TauCeti.continuousOn_integral_sub_rpow_smul`: for `F` continuous on the triangle,
  `t ↦ ∫₀ᵗ (t - s)^(-α) F(t, s) ds` is continuous on `[0, T]`.
* `TauCeti.volterra_weaklySingular_existsUnique_solution_clm`: the equation has exactly one
  continuous solution.
* `TauCeti.volterra_weaklySingular_existsUnique_solution`: the same for real-valued kernels.
* `TauCeti.exists_volterra_weaklySingular_resolvent`: for real-valued kernels, a continuous `Q`
  whose resolvent kernel `(t - s)^(-α) Q(t, s)` satisfies the resolvent equation.
* `TauCeti.integral_integral_swap_sub_rpow`: Fubini's theorem on the triangle for the
  integrand `(t - s)^(-α) (s - w)^(-β) H(s, w)`.
* `TauCeti.volterra_weaklySingular_resolvent_solution`: for real-valued kernels, the solution
  formula given by such a `Q`.
* `TauCeti.volterra_weaklySingular_existsUnique`: for real-valued kernels, unique solvability, with
  the solution given by the resolvent kernel.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Theorem 6.1.2, p. 343, where the resolvent kernel
  is the sum of the iterated kernels.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Weakly singular integrals over `[0, t]` -/

/-- Scaling of a weakly singular Volterra integral: for `c ≥ 0`, the substitution `s = c τ` gives
`∫₀ᶜᵗ (c t - s)^p F(s) ds = c^(p + 1) ∫₀ᵗ (t - τ)^p F(c τ) dτ`, for every real exponent `p`. -/
theorem integral_mul_sub_rpow_smul (p : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (F : ℝ → E) :
    ∫ s in 0..c * t, (c * t - s) ^ p • F s =
      c ^ (p + 1) • ∫ s in 0..t, (t - s) ^ p • F (c * s) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul, intervalIntegral.integral_same]
    rcases eq_or_ne p (-1) with rfl | hp
    · -- The power `(t - s)⁻¹` is not integrable, so both sides are zero.
      have h0 : ∫ s in 0..t, (t - s) ^ (-1 : ℝ) = 0 := by
        rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-1 : ℝ)), sub_self, sub_zero]
        rcases eq_or_ne t 0 with rfl | ht
        · exact intervalIntegral.integral_same
        · refine intervalIntegral.integral_undef ?_
          simp [Real.rpow_neg_one, intervalIntegrable_inv_iff, ht.symm]
      by_cases hE : CompleteSpace E
      · rw [intervalIntegral.integral_smul_const, h0, zero_smul, smul_zero]
      · simp [intervalIntegral, integral_of_not_completeSpace hE]
    · rw [Real.zero_rpow (by grind), zero_smul]
  have hpow (x : ℝ) : (c * x) ^ p = c ^ p * x ^ p := by
    rcases le_or_gt 0 x with hx | hx
    · exact Real.mul_rpow hc.le hx
    · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hc hx), Real.rpow_def_of_neg hx,
        Real.rpow_def_of_pos hc, Real.log_mul hc.ne' hx.ne, add_mul, Real.exp_add, mul_assoc]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t)
    (fun s ↦ (c * t - s) ^ p • F s) c
  rw [mul_zero] at h
  simp only [← h, ← mul_sub, hpow, mul_smul, intervalIntegral.integral_smul]
  rw [Real.rpow_add_one hc.ne', mul_comm, mul_smul]

/-- **Continuity of weakly singular Volterra integrals.** If `F` is continuous on the triangle
`{(t, s) | 0 ≤ s ≤ t ≤ T}` and `α < 1`, then `t ↦ ∫₀ᵗ (t - s)^(-α) F(t, s) ds` is continuous on
`[0, T]`. -/
theorem continuousOn_integral_sub_rpow_smul (hα : α < 1) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle T)) :
    ContinuousOn (fun t ↦ ∫ s in 0..t, (t - s) ^ (-α) • F t s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hF
  have hmem {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      (t, t * τ) ∈ volterraTriangle T :=
    mem_volterraTriangle.2 ⟨mul_nonneg ht.1 hτ.1, mul_le_of_le_one_right ht.1 hτ.2, ht.2⟩
  have hk : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (-α)) volume 0 1 :=
    intervalIntegrable_sub_rpow (by linarith) 0 1
  -- The substitution `s = t τ` moves the integral to `[0, 1]`.
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ s in 0..t, (t - s) ^ (-α) • F t s =
      t ^ (1 - α) • ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (-α) • F t (t * τ) := by
    simpa only [mul_one, neg_add_eq_sub] using integral_mul_sub_rpow_smul (-α) ht.1 1 (F t)
  refine ContinuousOn.congr ?_ fun t ht ↦ hsub ht
  refine (continuousOn_id.rpow_const fun _ _ ↦ .inr (by linarith)).smul fun t₀ ht₀ ↦ ?_
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun τ ↦ (1 - τ) ^ (-α) * M) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ .of_forall fun τ hτ ↦ ?_) (hk.mul_const M)
    (.of_forall fun τ hτ ↦ ?_)
  · refine (hk.smul_continuousOn (g := fun τ ↦ F t (t * τ)) ?_).aestronglyMeasurable_restrict_uIoc
    rw [uIcc_of_le zero_le_one]
    exact hF.comp (f := fun τ ↦ (t, t * τ)) (by fun_prop) fun τ hτ ↦ hmem ht hτ
  all_goals
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ' := Ioc_subset_Icc_self hτ
  · have h0 := Real.rpow_nonneg (sub_nonneg.2 hτ.2) (-α)
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hM _ (hmem ht hτ')) h0
  · exact ((hF _ (hmem ht₀ hτ')).comp (f := fun t ↦ (t, t * τ)) (by fun_prop)
      fun t ht ↦ hmem ht hτ').const_smul _

/-! ### The equation with a contractive kernel -/

/-- The slice `s ↦ H(t, s)` of a kernel continuous on the triangle is continuous on `[0, t]`. -/
private theorem continuousOn_slice {F : Type*} [TopologicalSpace F] {H : ℝ → ℝ → F}
    (hH : ContinuousOn (Function.uncurry H) (volterraTriangle T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (H t) (uIcc 0 t) := by
  rw [uIcc_of_le ht.1]
  exact hH.comp (f := fun s ↦ (t, s)) (by fun_prop) fun s hs ↦
    mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩

/-- The integral operators with a weakly singular kernel are Lipschitz in the sup norm, with the
integral of the norm of the kernel as constant. -/
private theorem dist_integral_sub_rpow_smul_le (hα : α < 1) {t : ℝ} (ht : 0 ≤ t)
    {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (uIcc 0 t)) {f h : ℝ → E} (hf : Continuous f)
    (hh : Continuous h) {C : ℝ} (hC : ∀ s, dist (f s) (h s) ≤ C) :
    dist (∫ s in 0..t, (t - s) ^ (-α) • A s (f s)) (∫ s in 0..t, (t - s) ^ (-α) • A s (h s)) ≤
      (∫ s in 0..t, (t - s) ^ (-α) * ‖A s‖) * C := by
  have hk : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume 0 t :=
    intervalIntegrable_sub_rpow (by linarith) 0 t
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (hk.smul_continuousOn (hA.clm_apply hf.continuousOn))
    (hk.smul_continuousOn (hA.clm_apply hh.continuousOn)), ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun s hs ↦ ?_)
    ((hk.mul_continuousOn hA.norm).mul_const _)
  have h0 := Real.rpow_nonneg (sub_nonneg.2 hs.2) (-α)
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg h0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((A s).le_opNorm_of_le ?_) h0
  rw [← dist_eq_norm]
  exact hC s

/-- The equation has exactly one continuous solution when the integrals of the norm of the kernel
are at most `1 / 2`, by Banach's fixed-point theorem in `C([0, T], E)`. -/
private theorem existsUnique_of_integral_norm_le_half [CompleteSpace E] (hT : 0 ≤ T) (hα : α < 1)
    {H : ℝ → ℝ → E →L[ℝ] E} (hH : ContinuousOn (Function.uncurry H) (volterraTriangle T))
    (hbound : ∀ t ∈ Icc 0 T, ∫ s in 0..t, (t - s) ^ (-α) * ‖H t s‖ ≤ 1 / 2) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ y : ℝ → E, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • H t s (y s)) ∧
      ∀ u : ℝ → E, ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Icc 0 T, u t = g t + ∫ s in 0..t, (t - s) ^ (-α) • H t s (u s)) →
        EqOn u y (Icc 0 T) := by
  have hcont {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t ↦ g t + ∫ s in 0..t, (t - s) ^ (-α) • H t s (f s)) (Icc 0 T) :=
    hg.add (continuousOn_integral_sub_rpow_smul hα (hH.clm_apply
      (hf.comp continuousOn_snd fun p hp ↦ by
        obtain ⟨h1, h2, h3⟩ := mem_volterraTriangle.1 hp
        exact ⟨h1, h2.trans h3⟩)))
  -- The right-hand side of the equation as a map of `C([0, T], E)`.
  let Φ (z : C(Icc 0 T, E)) : C(Icc 0 T, E) := ⟨(Icc 0 T).domRestrict
    fun t ↦ g t + ∫ s in 0..t, (t - s) ^ (-α) • H t s (IccExtend hT z s),
    (hcont z.continuous.Icc_extend'.continuousOn).domRestrict⟩
  have hΦapply (z : C(Icc 0 T, E)) (t : Icc 0 T) :
      Φ z t = g t + ∫ s in 0..t, ((t : ℝ) - s) ^ (-α) • H t s (IccExtend hT z s) := rfl
  have hΦ : ContractingWith (1 / 2) Φ := by
    refine ⟨NNReal.half_lt_self one_ne_zero, .of_dist_le_mul fun z w ↦ ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).2 fun ⟨t, ht⟩ ↦ ?_
    rw [hΦapply, hΦapply, dist_add_left]
    exact (dist_integral_sub_rpow_smul_le hα ht.1 (continuousOn_slice hH ht)
      z.continuous.Icc_extend' w.continuous.Icc_extend' fun s ↦
        ContinuousMap.dist_apply_le_dist _).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) dist_nonneg)
  obtain ⟨z, hz, huniq⟩ : ∃ z, Function.IsFixedPt Φ z ∧ ∀ w, Function.IsFixedPt Φ w → w = z :=
    ⟨_, hΦ.fixedPoint_isFixedPt, fun _ h ↦ hΦ.fixedPoint_unique h⟩
  refine ⟨IccExtend hT z, z.continuous.Icc_extend'.continuousOn, fun t ht ↦ ?_,
    fun u hu hueq t ht ↦ ?_⟩
  · rw [IccExtend_of_mem hT _ ht]
    exact (DFunLike.congr_fun hz ⟨t, ht⟩).symm.trans (hΦapply _ _)
  · have hfix : Function.IsFixedPt Φ ⟨(Icc 0 T).domRestrict u, hu.domRestrict⟩ := by
      ext ⟨t, ht⟩
      rw [hΦapply, ContinuousMap.coe_mk, domRestrict_apply, hueq t ht]
      refine congrArg (g t + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le ht.1] at hs
      simp only [IccExtend_of_mem hT _ ⟨hs.1, hs.2.trans ht.2⟩, domRestrict_apply]
    rw [IccExtend_of_mem hT _ ht, ← huniq _ hfix, ContinuousMap.coe_mk, domRestrict_apply]

/-! ### The general equation -/

/-- For `α < 1` and any constant `C`, `C (1 / L)^(1 - α) ≤ 1 / 2` for some `L > 0`, since
`(1 / L)^(1 - α) → 0` as `L → ∞`. -/
private theorem exists_pos_mul_one_div_rpow_le_half (hα : α < 1) (C : ℝ) :
    ∃ L > 0, C * (1 / L) ^ (1 - α) ≤ 1 / 2 := by
  have hlim : Tendsto (fun L : ℝ ↦ C * (1 / L) ^ (1 - α)) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).rpow_const
      (p := 1 - α) (.inr (by linarith))).const_mul C
    simpa [Real.zero_rpow (by linarith : 1 - α ≠ 0)] using h
  exact ((eventually_gt_atTop 0).and (hlim.eventually_le_const one_half_pos)).exists

/-- For a kernel `K` continuous on the triangle and large `L`, the integrals of
`(t - s)^(-α) exp (-L (t - s)) ‖K(t, s)‖` over `[0, t]` are at most `1 / 2`. -/
private theorem exists_integral_norm_exp_smul_le_half (hα : α < 1) {K : ℝ → ℝ → E →L[ℝ] E}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T,
      ∫ s in 0..t, (t - s) ^ (-α) * ‖Real.exp (-(L * (t - s))) • K t s‖ ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  obtain ⟨L, hL, hLM⟩ := exists_pos_mul_one_div_rpow_le_half hα (Real.Gamma (1 - α) * max M 0)
  refine ⟨L, fun t ht ↦ ?_⟩
  have hk : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume 0 t :=
    intervalIntegrable_sub_rpow (by linarith) 0 t
  have hexp : Continuous fun s ↦ Real.exp (-(L * (t - s))) := by fun_prop
  have hcont : ContinuousOn (fun s ↦ ‖Real.exp (-(L * (t - s))) • K t s‖) (uIcc 0 t) :=
    (hexp.continuousOn.smul (continuousOn_slice hK ht)).norm
  calc ∫ s in 0..t, (t - s) ^ (-α) * ‖Real.exp (-(L * (t - s))) • K t s‖
      ≤ ∫ s in 0..t, (t - s) ^ (-α) * Real.exp (-(L * (t - s))) * max M 0 := by
        refine intervalIntegral.integral_mono_on ht.1 (hk.mul_continuousOn hcont)
          ((hk.mul_continuousOn hexp.continuousOn).mul_const _) fun s hs ↦ ?_
        have h0 := Real.rpow_nonneg (sub_nonneg.2 hs.2) (-α)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc]
        gcongr
        exact (hM (t, s) (mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩)).trans (le_max_left _ _)
    _ ≤ 1 / 2 := by
        rw [intervalIntegral.integral_mul_const]
        exact (mul_le_mul_of_nonneg_right (integral_sub_rpow_mul_exp_neg_le hα hL ht.1)
          (le_max_right _ _)).trans ((le_of_eq (by ring)).trans hLM)

/-- Multiplication by `exp (-L t)` takes the integral operator with kernel `K(t, s)` to the one
with kernel `exp (-L (t - s)) K(t, s)`. -/
private theorem integral_sub_rpow_smul_exp_smul (K : ℝ → ℝ → E →L[ℝ] E) (L : ℝ) (f : ℝ → E)
    (t : ℝ) :
    ∫ s in 0..t, (t - s) ^ (-α) •
        (Real.exp (-(L * (t - s))) • K t s) (Real.exp (-(L * s)) • f s) =
      Real.exp (-(L * t)) • ∫ s in 0..t, (t - s) ^ (-α) • K t s (f s) := by
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have he : Real.exp (-(L * t)) = Real.exp (-(L * (t - s))) * Real.exp (-(L * s)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  simp only [smul_apply, map_smul, smul_smul, he]
  congr 1
  ring

/-- **Weakly singular Volterra equations of the second kind.** Let `α < 1`, let `K` be
operator-valued and continuous on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}`, and let `g` be
continuous on `[0, T]`. Then the equation `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` has
exactly one continuous solution on `[0, T]`. (When `E` is not complete, the integral is `0` by
convention and the solution is `g`.) -/
theorem volterra_weaklySingular_existsUnique_solution_clm (hα : α < 1) {K : ℝ → ℝ → E →L[ℝ] E}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ y : ℝ → E, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (y s)) ∧
      ∀ u : ℝ → E, ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Icc 0 T, u t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (u s)) →
        EqOn u y (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨g, hg, fun t ht ↦ absurd (ht.1.trans ht.2) hT.not_ge,
      fun u _ _ t ht ↦ absurd (ht.1.trans ht.2) hT.not_ge⟩
  by_cases hE : CompleteSpace E
  swap
  · have h0 (f : ℝ → E) (t : ℝ) : ∫ s in 0..t, f s = 0 := by
      simp only [intervalIntegral, integral_of_not_completeSpace hE, sub_zero]
    exact ⟨g, hg, fun t _ ↦ by rw [h0, add_zero], fun u _ hu t ht ↦ by rw [hu t ht, h0, add_zero]⟩
  -- The equation for `exp (-L t) y(t)` has a contractive kernel if `L` is large.
  obtain ⟨L, hbound⟩ := exists_integral_norm_exp_smul_le_half hα hK
  have hweight (c : ℝ) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t ↦ Real.exp (c * t) • f t) (Icc 0 T) :=
    ContinuousOn.smul (by fun_prop) hf
  have hinv (t : ℝ) (x : E) : Real.exp (-(L * t)) • Real.exp (L * t) • x = x := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hinv' (t : ℝ) (x : E) : Real.exp (L * t) • Real.exp (-(L * t)) • x = x := by
    rw [smul_comm, hinv]
  obtain ⟨z, hzc, hz, huniq⟩ := existsUnique_of_integral_norm_le_half hT hα
    (ContinuousOn.smul (f := fun p : ℝ × ℝ ↦ Real.exp (-(L * (p.1 - p.2)))) (by fun_prop) hK)
    hbound (g := fun t ↦ Real.exp (-(L * t)) • g t) (by simpa using hweight (-L) hg)
  refine ⟨fun t ↦ Real.exp (L * t) • z t, hweight L hzc, fun t ht ↦ ?_, fun u hu hueq t ht ↦ ?_⟩
  · have h := integral_sub_rpow_smul_exp_smul (α := α) K L (fun s ↦ Real.exp (L * s) • z s) t
    simp only [hinv] at h
    dsimp only
    rw [hz t ht, h, ← smul_add, hinv']
  · have hu' := huniq (fun t ↦ Real.exp (-(L * t)) • u t) (by simpa using hweight (-L) hu)
      (fun t ht ↦ by
        rw [integral_sub_rpow_smul_exp_smul, ← smul_add, ← hueq t ht]) ht
    simp only [← hu', hinv']

/-- **Weakly singular Volterra equations with a real kernel.** For `α < 1`, `K` continuous on the
triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` and `g` continuous on `[0, T]`, the equation
`y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` has exactly one continuous solution on
`[0, T]`. -/
theorem volterra_weaklySingular_existsUnique_solution (hα : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) * K t s * y s) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Icc 0 T, u t = g t + ∫ s in 0..t, (t - s) ^ (-α) * K t s * u s) →
        EqOn u y (Icc 0 T) := by
  have h := volterra_weaklySingular_existsUnique_solution_clm hα
    (K := fun t s ↦ K t s • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousOn.smul (f := Function.uncurry K) hK continuousOn_const) hg
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ← mul_assoc] using h

/-- Adding a weakly singular integral with continuous factor `F` to `g` preserves
the variation bound `O(x^(1-α))` from the initial value on `[0,T]`. -/
theorem volterra_weaklySingular_exists_norm_sub_zero_le_rpow (hα : α < 1) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle T)) {g y : ℝ → E} {G : ℝ}
    (hg : ∀ x ∈ Icc 0 T, ‖g x - g 0‖ ≤ G * x ^ (1 - α))
    (heq : ∀ x ∈ Icc 0 T, y x = g x + ∫ s in 0..x, (x - s) ^ (-α) • F x s) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 T, ‖y x - y 0‖ ≤ C * x ^ (1 - α) := by
  obtain ⟨P, hP⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hF
  refine ⟨G + P / (1 - α), fun x hx ↦ ?_⟩
  have hzero : y 0 = g 0 := by simpa using heq 0 (left_mem_Icc.mpr (hx.1.trans hx.2))
  rw [heq x hx, hzero, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hg x hx) ?_)
  refine (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
    (K := P) (u := -α) (by linarith) hx.1 ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _), mul_comm P]
    exact mul_le_mul_of_nonneg_left (hP (x, s)
      (mem_volterraTriangle.mpr ⟨hs.1.le, hs.2, hx.2⟩))
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  · rw [sub_zero, neg_add_eq_sub]
    ring

/-! ### The resolvent kernel -/

/-- For `(t, s)` in the triangle and `τ ∈ [0, 1]`, the point `(t, s + (t - s) τ)` is in the
triangle. -/
private theorem mem_volterraTriangle_fst_add {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (p.1, p.2 + (p.1 - p.2) * τ) ∈ volterraTriangle T := by
  obtain ⟨h0, hst, htT⟩ := mem_volterraTriangle.1 hp
  have h1 := mul_nonneg (sub_nonneg.2 hst) hτ.1
  have h2 := mul_le_of_le_one_right (sub_nonneg.2 hst) hτ.2
  exact mem_volterraTriangle.2 ⟨by linarith, by linarith, htT⟩

/-- For `(t, s)` in the triangle and `τ ∈ [0, 1]`, the point `(s + (t - s) τ, s)` is in the
triangle. -/
private theorem mem_volterraTriangle_add_snd {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (p.2 + (p.1 - p.2) * τ, p.2) ∈ volterraTriangle T := by
  obtain ⟨h0, hst, htT⟩ := mem_volterraTriangle.1 hp
  have h1 := mul_nonneg (sub_nonneg.2 hst) hτ.1
  have h2 := mul_le_of_le_one_right (sub_nonneg.2 hst) hτ.2
  exact mem_volterraTriangle.2 ⟨h0, by linarith, by linarith⟩

/-- For `K` continuous on the triangle and `(t, s)` in it, `τ ↦ K(t, s + (t - s) τ)` is continuous
on `[0, 1]`. -/
private theorem continuousOn_comp_fst_add {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle T) :
    ContinuousOn (fun τ ↦ K p.1 (p.2 + (p.1 - p.2) * τ)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact hK.comp (f := fun τ ↦ (p.1, p.2 + (p.1 - p.2) * τ)) (by fun_prop)
    fun τ hτ ↦ mem_volterraTriangle_fst_add hp hτ

/-- For `Q` continuous on the triangle and `(t, s)` in it, `τ ↦ Q(s + (t - s) τ, s)` is continuous
on `[0, 1]`. -/
private theorem continuousOn_comp_add_snd {Q : ℝ → ℝ → ℝ}
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T)) {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle T) :
    ContinuousOn (fun τ ↦ Q (p.2 + (p.1 - p.2) * τ) p.2) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact hQ.comp (f := fun τ ↦ (p.2 + (p.1 - p.2) * τ, p.2)) (by fun_prop)
    fun τ hτ ↦ mem_volterraTriangle_add_snd hp hτ

/-- The term `(t - s)^α ∫ₛᵗ (t - v)^(-α) K(t, v) (v - s)^(-α) Q(v, s) dv` of the resolvent equation,
written after the substitution `v = s + (t - s) τ`, which makes sense on the whole triangle. -/
private noncomputable def resolventTerm (α : ℝ) (K Q : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  (t - s) ^ (1 - α) * ∫ τ in (0 : ℝ)..1,
    τ ^ (-α) * (1 - τ) ^ (-α) * (K t (s + (t - s) * τ) * Q (s + (t - s) * τ) s)

/-- The integrand of `resolventTerm` is integrable on `[0, 1]`. -/
private theorem intervalIntegrable_resolventTerm (hα : α < 1) {K Q : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T)) {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle T) :
    IntervalIntegrable (fun τ ↦ τ ^ (-α) * (1 - τ) ^ (-α) *
      (K p.1 (p.2 + (p.1 - p.2) * τ) * Q (p.2 + (p.1 - p.2) * τ) p.2)) volume 0 1 :=
  (intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg hα hα).mul_continuousOn
    ((continuousOn_comp_fst_add hK hp).mul (continuousOn_comp_add_snd hQ hp))

/-- For `K` and `Q` continuous on the triangle, `resolventTerm α K Q` is continuous on the
triangle, by dominated convergence. -/
private theorem continuousOn_resolventTerm (hα : α < 1) {K Q : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ resolventTerm α K Q p.1 p.2) (volterraTriangle T) := by
  obtain ⟨MK, hMK⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  obtain ⟨MQ, hMQ⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hQ
  refine ((continuous_fst.sub continuous_snd).continuousOn.rpow_const
    fun _ _ ↦ .inr (by linarith)).mul fun p₀ hp₀ ↦ ?_
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun τ ↦ τ ^ (-α) * (1 - τ) ^ (-α) * (MK * MQ))
    (eventually_mem_nhdsWithin.mono fun p hp ↦
      (intervalIntegrable_resolventTerm hα hK hQ hp).aestronglyMeasurable_restrict_uIoc)
    (eventually_mem_nhdsWithin.mono fun p hp ↦ .of_forall fun τ hτ ↦ ?_)
    ((intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg hα hα).mul_const _)
    (.of_forall fun τ hτ ↦ ?_)
  all_goals
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ' := Ioc_subset_Icc_self hτ
  · have h0 : 0 ≤ τ ^ (-α) * (1 - τ) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg hτ'.1 _) (Real.rpow_nonneg (sub_nonneg.2 hτ'.2) _)
    rw [norm_mul, Real.norm_of_nonneg h0, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hMK _ (mem_volterraTriangle_fst_add hp hτ'))
      (hMQ _ (mem_volterraTriangle_add_snd hp hτ')) (norm_nonneg _)
      ((norm_nonneg _).trans (hMK _ (mem_volterraTriangle_fst_add hp hτ')))) h0
  · exact continuousWithinAt_const.mul
      (((hK _ (mem_volterraTriangle_fst_add hp₀ hτ')).comp (f := fun p : ℝ × ℝ ↦
        (p.1, p.2 + (p.1 - p.2) * τ)) (by fun_prop)
          fun p hp ↦ mem_volterraTriangle_fst_add hp hτ').mul
        ((hQ _ (mem_volterraTriangle_add_snd hp₀ hτ')).comp (f := fun p : ℝ × ℝ ↦
        (p.2 + (p.1 - p.2) * τ, p.2)) (by fun_prop)
          fun p hp ↦ mem_volterraTriangle_add_snd hp hτ'))

/-- Undoing the substitution: `(t - s)^(-α)` times `resolventTerm α K Q t s` is the integral
`∫ₛᵗ (t - v)^(-α) K(t, v) (v - s)^(-α) Q(v, s) dv`. -/
private theorem rpow_neg_mul_resolventTerm (hα : α < 1) (K Q : ℝ → ℝ → ℝ) {t s : ℝ}
    (hst : s ≤ t) :
    (t - s) ^ (-α) * resolventTerm α K Q t s =
      ∫ v in s..t, (t - v) ^ (-α) * K t v * ((v - s) ^ (-α) * Q v s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · rw [resolventTerm, sub_self, Real.zero_rpow (x := 1 - α) (by linarith), zero_mul, mul_zero,
      intervalIntegral.integral_same]
  have hd : 0 < t - s := sub_pos.2 hlt
  have h := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
    (fun v ↦ (t - v) ^ (-α) * K t v * ((v - s) ^ (-α) * Q v s)) hd.ne' s
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [eq_inv_smul_iff₀ hd.ne', smul_eq_mul] at h
  rw [← h, resolventTerm]
  simp only [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ
  have h1 : t - (s + (t - s) * τ) = (t - s) * (1 - τ) := by ring
  have h2 : s + (t - s) * τ - s = (t - s) * τ := by ring
  have h3 : (t - s) ^ (1 - α) = (t - s) * (t - s) ^ (-α) := by
    rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hd, Real.rpow_one]
  simp only [h1, h2, h3, Real.mul_rpow hd.le (sub_nonneg.2 hτ.2), Real.mul_rpow hd.le hτ.1]
  ring

/-- `resolventTerm α K` is Lipschitz in `Q` for the sup norm on the triangle. -/
private theorem abs_resolventTerm_sub_le (hα : α < 1) {K Q₁ Q₂ : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ₁ : ContinuousOn (Function.uncurry Q₁) (volterraTriangle T))
    (hQ₂ : ContinuousOn (Function.uncurry Q₂) (volterraTriangle T)) {C : ℝ}
    (hC : ∀ q ∈ volterraTriangle T, |Q₁ q.1 q.2 - Q₂ q.1 q.2| ≤ C) {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle T) :
    |resolventTerm α K Q₁ p.1 p.2 - resolventTerm α K Q₂ p.1 p.2| ≤
      (p.1 - p.2) ^ (1 - α) *
        (∫ τ in (0 : ℝ)..1, τ ^ (-α) * (1 - τ) ^ (-α) * |K p.1 (p.2 + (p.1 - p.2) * τ)|) * C := by
  have hd : 0 ≤ (p.1 - p.2) ^ (1 - α) :=
    Real.rpow_nonneg (sub_nonneg.2 (mem_volterraTriangle.1 hp).2.1) _
  rw [resolventTerm, resolventTerm, ← mul_sub, abs_mul, abs_of_nonneg hd,
    mul_assoc ((p.1 - p.2) ^ (1 - α))]
  refine mul_le_mul_of_nonneg_left ?_ hd
  rw [← intervalIntegral.integral_sub (intervalIntegrable_resolventTerm hα hK hQ₁ hp)
    (intervalIntegrable_resolventTerm hα hK hQ₂ hp), ← intervalIntegral.integral_mul_const,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun τ hτ ↦ ?_) ?_
  · have hτ' := Ioc_subset_Icc_self hτ
    have h0 : 0 ≤ τ ^ (-α) * (1 - τ) ^ (-α) :=
      mul_nonneg (Real.rpow_nonneg hτ'.1 _) (Real.rpow_nonneg (sub_nonneg.2 hτ'.2) _)
    have hQ : |Q₁ (p.2 + (p.1 - p.2) * τ) p.2 - Q₂ (p.2 + (p.1 - p.2) * τ) p.2| ≤ C :=
      hC _ (mem_volterraTriangle_add_snd hp hτ')
    rw [← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_mul]
    calc _ = τ ^ (-α) * (1 - τ) ^ (-α) * |K p.1 (p.2 + (p.1 - p.2) * τ)| *
          |Q₁ (p.2 + (p.1 - p.2) * τ) p.2 - Q₂ (p.2 + (p.1 - p.2) * τ) p.2| := by ring
      _ ≤ _ := by gcongr
  · exact ((intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg hα hα).mul_continuousOn
      (continuousOn_comp_fst_add hK hp).abs).mul_const C

/-- If the integrals of the norm of the kernel in `resolventTerm` are at most `1 / 2`, the
equation `Q = K + resolventTerm α K Q` has a continuous solution on the triangle, by Banach's
fixed-point theorem in the continuous functions on the triangle. -/
private theorem exists_eq_add_resolventTerm_of_le_half (hα : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hsmall : ∀ p ∈ volterraTriangle T, (p.1 - p.2) ^ (1 - α) *
      ∫ τ in (0 : ℝ)..1, τ ^ (-α) * (1 - τ) ^ (-α) * |K p.1 (p.2 + (p.1 - p.2) * τ)| ≤ 1 / 2) :
    ∃ Q : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry Q) (volterraTriangle T) ∧
      ∀ p ∈ volterraTriangle T, Q p.1 p.2 = K p.1 p.2 + resolventTerm α K Q p.1 p.2 := by
  -- A continuous function on the triangle, extended by `0` to the plane.
  let E (z : C(volterraTriangle T, ℝ)) (t s : ℝ) : ℝ := Function.extend Subtype.val z 0 (t, s)
  have hEapply (z : C(volterraTriangle T, ℝ)) {p : ℝ × ℝ} (hp : p ∈ volterraTriangle T) :
      E z p.1 p.2 = z ⟨p, hp⟩ :=
    Subtype.val_injective.extend_apply z 0 ⟨p, hp⟩
  have hE (z : C(volterraTriangle T, ℝ)) : ContinuousOn (Function.uncurry (E z))
      (volterraTriangle T) := by
    refine continuousOn_iff_continuous_domRestrict.2 ((map_continuous z).congr fun p ↦ ?_)
    exact (hEapply z p.property).symm
  let Φ (z : C(volterraTriangle T, ℝ)) : C(volterraTriangle T, ℝ) :=
    ⟨(volterraTriangle T).domRestrict fun p ↦ K p.1 p.2 + resolventTerm α K (E z) p.1 p.2,
      (hK.add (continuousOn_resolventTerm hα hK (hE z))).domRestrict⟩
  have hΦapply (z : C(volterraTriangle T, ℝ)) (p : volterraTriangle T) :
      Φ z p = K p.val.1 p.val.2 + resolventTerm α K (E z) p.val.1 p.val.2 := rfl
  have hΦ : ContractingWith (1 / 2) Φ := by
    refine ⟨NNReal.half_lt_self one_ne_zero, .of_dist_le_mul fun z w ↦ ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).2 fun p ↦ ?_
    rw [hΦapply, hΦapply, dist_add_left, Real.dist_eq]
    refine (abs_resolventTerm_sub_le hα hK (hE z) (hE w) (C := dist z w) (fun q hq ↦ ?_)
      p.property).trans (mul_le_mul_of_nonneg_right (hsmall p.val p.property) dist_nonneg)
    rw [hEapply z hq, hEapply w hq, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  refine ⟨E (ContractingWith.fixedPoint Φ hΦ), hE _, fun p hp ↦ ?_⟩
  rw [hEapply _ hp]
  exact (DFunLike.congr_fun (ContractingWith.fixedPoint_isFixedPt (f := Φ) hΦ) ⟨p, hp⟩).symm

/-- The weight `exp (-L (t - s))` passes through `resolventTerm`, split as
`exp (-L (t - v)) exp (-L (v - s))`. -/
private theorem resolventTerm_exp_mul (α L : ℝ) (K Q : ℝ → ℝ → ℝ) (t s : ℝ) :
    resolventTerm α (fun t v ↦ Real.exp (-(L * (t - v))) * K t v)
        (fun v s ↦ Real.exp (-(L * (v - s))) * Q v s) t s =
      Real.exp (-(L * (t - s))) * resolventTerm α K Q t s := by
  simp only [resolventTerm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have he : Real.exp (-(L * (t - s))) = Real.exp (-(L * (t - (s + (t - s) * τ)))) *
      Real.exp (-(L * (s + (t - s) * τ - s))) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  ring

/-- On `[1 / 2, 1]` the power `τ^(-α)` is at most `(1 / 2)^(-α) + 1`, whatever the sign of `α`. -/
private theorem rpow_neg_le_of_mem_Icc_half_one {τ : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) :
    τ ^ (-α) ≤ (1 / 2) ^ (-α) + 1 := by
  rcases le_total 0 α with h | h
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hτ.1 (by linarith)).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact (Real.rpow_le_one (by linarith [hτ.1]) hτ.2 (by linarith)).trans
      (le_add_of_nonneg_left (by positivity))

/-- The weight times `exp (-L d (1 - τ))` is integrable on `[0, 1]`. -/
private theorem intervalIntegrable_rpow_mul_exp_neg (hα : α < 1) (L d : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-α) * (1 - τ) ^ (-α) *
      Real.exp (-(L * (d * (1 - τ))))) volume 0 1 :=
  (intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg hα hα).mul_continuousOn
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(L * (d * (1 - τ))))).continuousOn

/-- `u ↦ u^(-α) exp (-L d u)` is integrable on `[0, 1 / 2]`. -/
private theorem intervalIntegrable_rpow_mul_exp_neg_half (hα : α < 1) (L d : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-α) * Real.exp (-(L * d * u))) volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(L * d * u))).continuousOn

/-- On `[0, 1 / 2]` the exponential `exp (-L d (1 - τ))` is at most `exp (-L d τ)` and the factor
`(1 - τ)^(-α)` is bounded, so the weighted integral is bounded by a Laplace integral. -/
private theorem integral_zero_half_le (hα : α < 1) {L d : ℝ} (hLd : 0 ≤ L * d) :
    ∫ τ in (0 : ℝ)..1 / 2, τ ^ (-α) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ)))) ≤
      ((1 / 2) ^ (-α) + 1) * ∫ u in (0 : ℝ)..1 / 2, u ^ (-α) * Real.exp (-(L * d * u)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegrable_rpow_mul_exp_neg hα L d).mono_set
      (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) (by norm_num))))
    ((intervalIntegrable_rpow_mul_exp_neg_half hα L d).const_mul _) fun τ hτ ↦ ?_
  have h0 := Real.rpow_nonneg hτ.1 (-α)
  have hle : (1 - τ) ^ (-α) ≤ (1 / 2) ^ (-α) + 1 :=
    rpow_neg_le_of_mem_Icc_half_one ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hexp : Real.exp (-(L * (d * (1 - τ)))) ≤ Real.exp (-(L * d * τ)) :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  calc τ ^ (-α) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ))))
      ≤ τ ^ (-α) * ((1 / 2) ^ (-α) + 1) * Real.exp (-(L * d * τ)) := by gcongr
    _ = ((1 / 2) ^ (-α) + 1) * (τ ^ (-α) * Real.exp (-(L * d * τ))) := by ring

/-- On `[1 / 2, 1]` the factor `τ^(-α)` is bounded, and the substitution `u = 1 - τ` bounds the
weighted integral by the same Laplace integral as on `[0, 1 / 2]`. -/
private theorem integral_half_one_le (hα : α < 1) (L d : ℝ) :
    ∫ τ in (1 / 2 : ℝ)..1, τ ^ (-α) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ)))) ≤
      ((1 / 2) ^ (-α) + 1) * ∫ u in (0 : ℝ)..1 / 2, u ^ (-α) * Real.exp (-(L * d * u)) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (-α) * Real.exp (-(L * d * u))) (a := 1 / 2) (b := 1) 1
  have hv : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (-α) * Real.exp (-(L * d * (1 - τ))))
      volume (1 / 2) 1 := by
    convert ((intervalIntegrable_rpow_mul_exp_neg_half hα L d).comp_sub_left 1).symm using 1 <;>
      norm_num
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegrable_rpow_mul_exp_neg hα L d).mono_set
      (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) (by norm_num))))
    (hv.const_mul _) fun τ hτ ↦ ?_
  have h0 := Real.rpow_nonneg (sub_nonneg.2 hτ.2) (-α)
  have hle : τ ^ (-α) ≤ (1 / 2) ^ (-α) + 1 := rpow_neg_le_of_mem_Icc_half_one hτ
  calc τ ^ (-α) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ))))
      ≤ ((1 / 2) ^ (-α) + 1) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ)))) := by gcongr
    _ = ((1 / 2) ^ (-α) + 1) * ((1 - τ) ^ (-α) * Real.exp (-(L * d * (1 - τ)))) := by ring_nf

/-- A bound for the weighted kernel integral, uniform in `d ≥ 0`, that tends to `0` as `L → ∞`:
`d^(1 - α) ∫₀¹ τ^(-α) (1 - τ)^(-α) exp (-L d (1 - τ)) dτ ≤ C_α L^(α - 1)`. -/
private theorem rpow_mul_integral_exp_neg_le (hα : α < 1) {L d : ℝ} (hL : 0 < L) (hd : 0 ≤ d) :
    d ^ (1 - α) * ∫ τ in (0 : ℝ)..1,
        τ ^ (-α) * (1 - τ) ^ (-α) * Real.exp (-(L * (d * (1 - τ)))) ≤
      2 * ((1 / 2) ^ (-α) + 1) * Real.Gamma (1 - α) * (1 / L) ^ (1 - α) := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [Real.zero_rpow (by linarith), zero_mul]
    have hΓ := Real.Gamma_pos_of_pos (sub_pos.2 hα)
    exact mul_nonneg (mul_nonneg (by positivity) hΓ.le) (by positivity)
  have hLd := mul_pos hL hd
  have hw := intervalIntegrable_rpow_mul_exp_neg hα L d
  have hJ := mul_le_mul_of_nonneg_left (integral_rpow_mul_exp_neg_le hα hLd (t := 1 / 2)
    (by norm_num))
    (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (-α) + 1)
  have h1 := integral_zero_half_le hα hLd.le
  have h2 := integral_half_one_le hα L d
  have hmid : (1 / 2 : ℝ) ∈ uIcc 0 1 := mem_uIcc_of_le (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.mono_set (uIcc_subset_uIcc_left hmid))
    (hw.mono_set (uIcc_subset_uIcc_right hmid))]
  have hpow : d ^ (1 - α) * (1 / (L * d)) ^ (1 - α) = (1 / L) ^ (1 - α) := by
    rw [← Real.mul_rpow hd.le (by positivity)]
    congr 1
    field_simp
  calc d ^ (1 - α) * (_ + _)
      ≤ d ^ (1 - α) * (2 * ((1 / 2) ^ (-α) + 1) *
          ((1 / (L * d)) ^ (1 - α) * Real.Gamma (1 - α))) := by
        gcongr
        linarith
    _ = 2 * ((1 / 2) ^ (-α) + 1) * Real.Gamma (1 - α) * (1 / L) ^ (1 - α) := by
        rw [← hpow]
        ring

/-- For large `L`, the kernel `exp (-L (t - v)) K(t, v)` satisfies the smallness hypothesis of
`exists_eq_add_resolventTerm_of_le_half`. -/
private theorem exists_le_half_exp_mul (hα : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ L : ℝ, ∀ p ∈ volterraTriangle T, (p.1 - p.2) ^ (1 - α) * ∫ τ in (0 : ℝ)..1,
      τ ^ (-α) * (1 - τ) ^ (-α) * |Real.exp (-(L * (p.1 - (p.2 + (p.1 - p.2) * τ)))) *
        K p.1 (p.2 + (p.1 - p.2) * τ)| ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  set C := 2 * ((1 / 2 : ℝ) ^ (-α) + 1) * Real.Gamma (1 - α)
  obtain ⟨L, hL, hLM⟩ := exists_pos_mul_one_div_rpow_le_half hα (C * max M 0)
  refine ⟨L, fun p hp ↦ ?_⟩
  have hd : 0 ≤ p.1 - p.2 := sub_nonneg.2 (mem_volterraTriangle.1 hp).2.1
  have hcK := continuousOn_comp_fst_add hK hp
  have hw := intervalIntegrable_rpow_neg_mul_one_sub_rpow_neg hα hα
  calc (p.1 - p.2) ^ (1 - α) * ∫ τ in (0 : ℝ)..1,
        τ ^ (-α) * (1 - τ) ^ (-α) * |Real.exp (-(L * (p.1 - (p.2 + (p.1 - p.2) * τ)))) *
          K p.1 (p.2 + (p.1 - p.2) * τ)|
      ≤ (p.1 - p.2) ^ (1 - α) * ((∫ τ in (0 : ℝ)..1, τ ^ (-α) * (1 - τ) ^ (-α) *
          Real.exp (-(L * ((p.1 - p.2) * (1 - τ))))) * max M 0) := by
        have he1 : Continuous fun τ : ℝ ↦ Real.exp (-(L * (p.1 - (p.2 + (p.1 - p.2) * τ)))) := by
          fun_prop
        have he2 : Continuous fun τ : ℝ ↦ Real.exp (-(L * ((p.1 - p.2) * (1 - τ)))) := by
          fun_prop
        rw [← intervalIntegral.integral_mul_const]
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
          (hw.mul_continuousOn (he1.continuousOn.mul hcK).abs)
          ((hw.mul_continuousOn he2.continuousOn).mul_const _) fun τ hτ ↦ ?_)
          (Real.rpow_nonneg hd _)
        have h0 : 0 ≤ τ ^ (-α) * (1 - τ) ^ (-α) :=
          mul_nonneg (Real.rpow_nonneg hτ.1 _) (Real.rpow_nonneg (sub_nonneg.2 hτ.2) _)
        rw [abs_mul, Real.abs_exp, mul_assoc _ (Real.exp _), show p.1 - (p.2 + (p.1 - p.2) * τ) =
          (p.1 - p.2) * (1 - τ) by ring]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h0
        exact (hM _ (mem_volterraTriangle_fst_add hp hτ)).trans (le_max_left _ _)
    _ ≤ C * (1 / L) ^ (1 - α) * max M 0 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (rpow_mul_integral_exp_neg_le hα hL hd)
          (le_max_right _ _)
    _ ≤ 1 / 2 := (le_of_eq (by ring)).trans hLM

/-- **The resolvent kernel of a weakly singular Volterra equation.** For `α < 1` and `K`
continuous on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` there is `Q` continuous on the triangle such
that the resolvent kernel `(t - s)^(-α) Q(t, s)` satisfies the resolvent equation
`(t - s)^(-α) Q(t, s) = (t - s)^(-α) K(t, s) + ∫ₛᵗ (t - v)^(-α) K(t, v) (v - s)^(-α) Q(v, s) dv`
on the triangle. -/
theorem exists_volterra_weaklySingular_resolvent (hα : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ Q : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry Q) (volterraTriangle T) ∧
      ∀ p ∈ volterraTriangle T, (p.1 - p.2) ^ (-α) * Q p.1 p.2 =
        (p.1 - p.2) ^ (-α) * K p.1 p.2 +
          ∫ v in p.2..p.1, (p.1 - v) ^ (-α) * K p.1 v * ((v - p.2) ^ (-α) * Q v p.2) := by
  obtain ⟨L, hL⟩ := exists_le_half_exp_mul hα hK
  have hexp (c : ℝ) : Continuous fun p : ℝ × ℝ ↦ Real.exp (c * (p.1 - p.2)) := by fun_prop
  obtain ⟨Q, hQc, hQ⟩ := exists_eq_add_resolventTerm_of_le_half hα
    (K := fun t v ↦ Real.exp (-(L * (t - v))) * K t v)
    (ContinuousOn.mul (f := fun p : ℝ × ℝ ↦ Real.exp (-(L * (p.1 - p.2)))) (by fun_prop) hK) hL
  refine ⟨fun t s ↦ Real.exp (L * (t - s)) * Q t s, (hexp L).continuousOn.mul hQc,
    fun p hp ↦ ?_⟩
  rw [← rpow_neg_mul_resolventTerm hα K (fun t s ↦ Real.exp (L * (t - s)) * Q t s)
    (mem_volterraTriangle.1 hp).2.1, ← mul_add]
  refine congrArg _ ?_
  have hinv (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hQ' : (fun v s ↦ Real.exp (-(L * (v - s))) * (Real.exp (L * (v - s)) * Q v s)) = Q := by
    funext v s
    rw [← mul_assoc, hinv, one_mul]
  have h := resolventTerm_exp_mul α L K (fun t s ↦ Real.exp (L * (t - s)) * Q t s) p.1 p.2
  rw [hQ'] at h
  beta_reduce
  rw [hQ p hp, h]
  linear_combination (K p.1 p.2 + resolventTerm α K (fun t s ↦ Real.exp (L * (t - s)) * Q t s)
    p.1 p.2) * hinv (L * (p.1 - p.2))

/-- The function `(s, w) ↦ 1_{[0, t]}(s) (t - s)^(-α) 1_{[0, t]}(s - w) (s - w)^(-β)` is
integrable on the plane for `α, β < 1`: it is a convolution integrand of two integrable
functions. -/
private theorem integrable_indicator_sub_rpow_mul_indicator_rpow {β : ℝ} (hα : α < 1)
    (hβ : β < 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable fun p : ℝ × ℝ ↦ (Icc 0 t).indicator (fun s ↦ (t - s) ^ (-α)) p.1 *
      (Icc 0 t).indicator (fun u ↦ u ^ (-β)) (p.1 - p.2) := by
  have ha : Integrable ((Icc 0 t).indicator fun s ↦ (t - s) ^ (-α)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1
      (intervalIntegrable_sub_rpow (by linarith) 0 t)).integrable_indicator measurableSet_Icc
  have hb : Integrable ((Icc 0 t).indicator fun u ↦ u ^ (-β)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).integrable_indicator
        measurableSet_Icc
  have h := (ha.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hb.comp_neg).swap
  rw [← Measure.volume_eq_prod] at h
  refine h.congr (.of_forall fun p ↦ ?_)
  simp [neg_sub]

/-- For `H` continuous on the triangle `0 ≤ w ≤ s ≤ t` and `α, β < 1`, the function
`(s, w) ↦ (t - s)^(-α) (s - w)^(-β) H(s, w)` on the triangle, extended by `0`, is integrable on the
square `[0, t]²`. -/
private theorem integrableOn_indicator_sub_rpow_mul_sub_rpow {β : ℝ} (hα : α < 1) (hβ : β < 1)
    {t : ℝ} (ht : 0 ≤ t) {H : ℝ → ℝ → E}
    (hH : ContinuousOn (Function.uncurry H) (volterraTriangle t)) :
    IntegrableOn ((volterraTriangle t).indicator fun p : ℝ × ℝ ↦
      ((t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β)) • H p.1 p.2) (uIcc 0 t ×ˢ uIcc 0 t) := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle t).exists_bound_of_continuousOn hH
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, 0) (mem_volterraTriangle.2 ⟨le_rfl, le_rfl, ht⟩))
  have hmeas : MeasurableSet (volterraTriangle t) := (isClosed_volterraTriangle t).measurableSet
  refine Integrable.mono'
    ((integrable_indicator_sub_rpow_mul_indicator_rpow hα hβ ht).const_mul M).integrableOn ?_
    (.of_forall fun p ↦ ?_)
  · refine (aestronglyMeasurable_indicator_iff hmeas).2 ?_
    refine ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β)).aestronglyMeasurable.smul
      (hH.aestronglyMeasurable (μ := volume) hmeas)).mono_measure ?_
    exact Measure.restrict_mono subset_rfl Measure.restrict_le_self
  have ha0 : 0 ≤ (Icc 0 t).indicator (fun s ↦ (t - s) ^ (-α)) p.1 :=
    indicator_nonneg (fun s (hs : s ∈ Icc 0 t) ↦ Real.rpow_nonneg (sub_nonneg.2 hs.2) _) _
  have hb0 : 0 ≤ (Icc 0 t).indicator (fun u ↦ u ^ (-β)) (p.1 - p.2) :=
    indicator_nonneg (fun u (hu : u ∈ Icc 0 t) ↦ Real.rpow_nonneg hu.1 _) _
  by_cases hp : p ∈ volterraTriangle t
  · obtain ⟨h0, hst, hsT⟩ := mem_volterraTriangle.1 hp
    have h1 := Real.rpow_nonneg (sub_nonneg.2 hsT) (-α)
    have h2 := Real.rpow_nonneg (sub_nonneg.2 hst) (-β)
    rw [indicator_of_mem hp, indicator_of_mem (mem_Icc.2 ⟨h0.trans hst, hsT⟩),
      indicator_of_mem (mem_Icc.2 ⟨sub_nonneg.2 hst, by linarith⟩), norm_smul,
      Real.norm_of_nonneg (mul_nonneg h1 h2)]
    calc (t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β) * ‖H p.1 p.2‖
        ≤ (t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β) * M := by gcongr; exact hM p hp
      _ = M * ((t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β)) := by ring
  · rw [indicator_of_notMem hp, norm_zero]
    positivity

/-- **Fubini's theorem on the triangle for weakly singular kernels.** For `H` continuous on the
triangle `0 ≤ w ≤ s ≤ t` and `α, β < 1`, the integrand `(t - s)^(-α) (s - w)^(-β) H(s, w)` may be
integrated in either order. -/
theorem integral_integral_swap_sub_rpow {β : ℝ} (hα : α < 1) (hβ : β < 1) {t : ℝ} (ht : 0 ≤ t)
    {H : ℝ → ℝ → E} (hH : ContinuousOn (Function.uncurry H) (volterraTriangle t)) :
    ∫ s in (0 : ℝ)..t, ∫ w in (0 : ℝ)..s, ((t - s) ^ (-α) * (s - w) ^ (-β)) • H s w =
      ∫ w in (0 : ℝ)..t, ∫ s in w..t, ((t - s) ^ (-α) * (s - w) ^ (-β)) • H s w := by
  -- Apply Fubini's theorem on the triangle to the integrand extended by `0` off the triangle.
  set G : ℝ → ℝ → E := fun s w ↦ (volterraTriangle t).indicator
    (fun p : ℝ × ℝ ↦ ((t - p.1) ^ (-α) * (p.1 - p.2) ^ (-β)) • H p.1 p.2) (s, w)
  have hswap := intervalIntegral.integral_integral_swap_triangle (g := G)
    (integrableOn_indicator_sub_rpow_mul_sub_rpow hα hβ ht hH)
  have hGF {s w : ℝ} (hw : 0 ≤ w) (hws : w ≤ s) (hs : s ≤ t) :
      G s w = ((t - s) ^ (-α) * (s - w) ^ (-β)) • H s w :=
    indicator_of_mem (mem_volterraTriangle.2 ⟨hw, hws, hs⟩) _
  calc ∫ s in (0 : ℝ)..t, ∫ w in (0 : ℝ)..s, ((t - s) ^ (-α) * (s - w) ^ (-β)) • H s w
      = ∫ s in (0 : ℝ)..t, ∫ w in (0 : ℝ)..s, G s w := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hs.1] at hw
        exact (hGF hw.1 hw.2 hs.2).symm
    _ = ∫ w in (0 : ℝ)..t, ∫ s in w..t, G s w := hswap
    _ = ∫ w in (0 : ℝ)..t, ∫ s in w..t, ((t - s) ^ (-α) * (s - w) ^ (-β)) • H s w := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le ht] at hw
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hw.2] at hs
        exact hGF hw.1 hs.1 hs.2

/-- For `R` continuous on the triangle and `g` continuous on `[0, T]`,
`t ↦ ∫₀ᵗ (t - s)^(-α) R(t, s) g(s) ds` is continuous on `[0, T]`. -/
private theorem continuousOn_integral_sub_rpow_mul_mul (hα : α < 1) {R : ℝ → ℝ → ℝ}
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * R t s * g s) (Icc 0 T) := by
  have h := continuousOn_integral_sub_rpow_smul hα (F := fun t s ↦ R t s * g s)
    (continuousOn_volterra_mul hR hg)
  simpa only [smul_eq_mul, mul_assoc] using h

/-- The identity behind the solution formula: for `Q` satisfying the resolvent equation and
`t ∈ [0, T]`, `∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds = ∫₀ᵗ (t - s)^(-α) Q(t, s) g(s) ds` for
`y(s) = g(s) + ∫₀ˢ (s - w)^(-α) Q(s, w) g(w) dw`. -/
private theorem integral_sub_rpow_mul_add_integral_eq (hα : α < 1) {K Q : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T))
    (hQK : ∀ p ∈ volterraTriangle T, (p.1 - p.2) ^ (-α) * Q p.1 p.2 =
      (p.1 - p.2) ^ (-α) * K p.1 p.2 +
        ∫ v in p.2..p.1, (p.1 - v) ^ (-α) * K p.1 v * ((v - p.2) ^ (-α) * Q v p.2))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s *
        (g s + ∫ w in (0 : ℝ)..s, (s - w) ^ (-α) * Q s w * g w) =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Q t s * g s := by
  have hint {R : ℝ → ℝ → ℝ} (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
      {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
      IntervalIntegrable (fun s ↦ (t - s) ^ (-α) * R t s * f s) volume 0 t :=
    intervalIntegrable_sub_rpow_mul_volterra_mul hα hR le_rfl ht.1 le_rfl ht.2
      (hf.mono (Icc_subset_Icc_right ht.2))
  have hsub : volterraTriangle t ⊆ volterraTriangle T := fun p hp ↦
    mem_volterraTriangle.2 ⟨(mem_volterraTriangle.1 hp).1, (mem_volterraTriangle.1 hp).2.1,
      (mem_volterraTriangle.1 hp).2.2.trans ht.2⟩
  have hH : ContinuousOn (Function.uncurry fun s w ↦ K t s * Q s w * g w)
      (volterraTriangle t) := by
    refine continuousOn_volterra_mul (d := fun p ↦ K t p.1 * Q p.1 p.2)
      ((hK.comp (f := fun p : ℝ × ℝ ↦ (t, p.1)) (by fun_prop) fun p hp ↦ ?_).mul
        (hQ.mono hsub)) (hg.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨h0, hst, hsT⟩ := mem_volterraTriangle.1 hp
    exact mem_volterraTriangle.2 ⟨h0.trans hst, hsT, ht.2⟩
  -- Expand `y`, exchange the order of integration in the double integral, and evaluate the
  -- inner integral by the resolvent equation.
  calc ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s *
        (g s + ∫ w in (0 : ℝ)..s, (s - w) ^ (-α) * Q s w * g w)
      = (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * g s) +
          ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s *
            ∫ w in (0 : ℝ)..s, (s - w) ^ (-α) * Q s w * g w := by
        simp only [mul_add]
        exact intervalIntegral.integral_add (hint hK hg)
          (hint hK (continuousOn_integral_sub_rpow_mul_mul hα hQ hg))
    _ = (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * g s) +
          ∫ w in (0 : ℝ)..t, ∫ s in w..t, (t - s) ^ (-α) * (s - w) ^ (-α) *
            (K t s * Q s w * g w) := by
        have h := integral_integral_swap_sub_rpow hα hα ht.1 hH
        simp only [smul_eq_mul] at h
        rw [← h]
        refine congrArg _ (intervalIntegral.integral_congr fun s _ ↦ ?_)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        ring
    _ = (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * g s) +
          ∫ w in (0 : ℝ)..t, ((t - w) ^ (-α) * Q t w - (t - w) ^ (-α) * K t w) * g w := by
        refine congrArg _ (intervalIntegral.integral_congr fun w hw ↦ ?_)
        rw [uIcc_of_le ht.1] at hw
        have h := hQK (t, w) (mem_volterraTriangle.2 ⟨hw.1, hw.2, ht.2⟩)
        dsimp only at h
        rw [← eq_sub_of_add_eq' h.symm, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
    _ = ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Q t s * g s := by
        simp only [sub_mul]
        rw [intervalIntegral.integral_sub (hint hQ hg) (hint hK hg)]
        ring

/-- **The solution formula for weakly singular equations.** Let `K` and `Q` be continuous on the
triangle, with `(t - s)^(-α) Q(t, s)` satisfying the resolvent equation, and let `g` be continuous
on `[0, T]`. Then `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) Q(t, s) g(s) ds` is continuous on `[0, T]` and
solves `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` there. -/
theorem volterra_weaklySingular_resolvent_solution (hα : α < 1) {K Q : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hQ : ContinuousOn (Function.uncurry Q) (volterraTriangle T))
    (hQK : ∀ p ∈ volterraTriangle T, (p.1 - p.2) ^ (-α) * Q p.1 p.2 =
      (p.1 - p.2) ^ (-α) * K p.1 p.2 +
        ∫ v in p.2..p.1, (p.1 - v) ^ (-α) * K p.1 v * ((v - p.2) ^ (-α) * Q v p.2))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t ↦ g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Q t s * g s) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Q t s * g s =
        g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s *
          (g s + ∫ w in (0 : ℝ)..s, (s - w) ^ (-α) * Q s w * g w) :=
  ⟨hg.add (continuousOn_integral_sub_rpow_mul_mul hα hQ hg), fun _ ht ↦
    congrArg _ (integral_sub_rpow_mul_add_integral_eq hα hK hQ hQK hg ht).symm⟩

/-- **Weakly singular Volterra equations by the resolvent kernel** (Brunner, Theorem 6.1.2). For
`α < 1` and `K` continuous on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` there is `Q` continuous on
the triangle such that, for every `g` continuous on `[0, T]`, the equation
`y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` has exactly one continuous solution on `[0, T]`,
and it is `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) Q(t, s) g(s) ds`. -/
theorem volterra_weaklySingular_existsUnique (hα : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ Q : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry Q) (volterraTriangle T) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
        ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) ∧
          (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * y s) ∧
          (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * Q t s * g s) ∧
          ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) →
            (∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * u s) →
            EqOn u y (Icc 0 T) := by
  obtain ⟨Q, hQ, hQK⟩ := exists_volterra_weaklySingular_resolvent hα hK
  refine ⟨Q, hQ, fun g hg ↦ ?_⟩
  obtain ⟨hyc, hy⟩ := volterra_weaklySingular_resolvent_solution hα hK hQ hQK hg
  obtain ⟨z, -, -, huniq⟩ := volterra_weaklySingular_existsUnique_solution hα hK hg
  refine ⟨_, hyc, hy, fun _ _ ↦ rfl, fun u hu hueq t ht ↦ ?_⟩
  rw [huniq u hu hueq ht, huniq _ hyc hy ht]

end TauCeti
