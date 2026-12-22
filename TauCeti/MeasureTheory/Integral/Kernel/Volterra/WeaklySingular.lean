/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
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

## Main results

* `TauCeti.continuousOn_integral_sub_rpow_smul`: for `F` continuous on the triangle,
  `t ↦ ∫₀ᵗ (t - s)^(-α) F(t, s) ds` is continuous on `[0, T]`.
* `TauCeti.volterra_weaklySingular_existsUnique_solution_clm`: the equation has exactly one
  continuous solution.
* `TauCeti.volterra_weaklySingular_existsUnique_solution`: the same for real-valued kernels.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Theorem 6.1.2, p. 343, where the solution is also
  represented by a resolvent kernel.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### Weakly singular integrals over `[0, t]` -/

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
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [intervalIntegral.integral_same, Real.zero_rpow (by linarith), zero_smul]
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s ↦ (t - s) ^ (-α) • F t s) t
    rw [mul_zero, mul_one] at h
    rw [← h, sub_eq_neg_add, Real.rpow_add_one ht0.ne', mul_comm, mul_smul]
    refine congrArg (t • ·) ?_
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    simp only [smul_smul, ← Real.mul_rpow ht0.le (sub_nonneg.2 hτ.2), mul_one_sub]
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

/-- For `α < 1`, `L > 0` and `t ≥ 0`,
`∫₀ᵗ (t - s)^(-α) exp (-L (t - s)) ds ≤ (1 / L)^(1 - α) Γ(1 - α)`, by Euler's integral
(`TauCeti.norm_setIntegral_Ioc_exp_neg_mul_smul_le` with `G u = u^(-α)`). -/
private theorem integral_sub_rpow_mul_exp_neg_le (hα : α < 1) {L t : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) :
    ∫ s in 0..t, (t - s) ^ (-α) * Real.exp (-(L * (t - s))) ≤
      (1 / L) ^ (1 - α) * Real.Gamma (1 - α) := by
  have h := norm_setIntegral_Ioc_exp_neg_mul_smul_le (G := fun u : ℝ ↦ u ^ (-α)) (K := 1)
    (δ := t) (sub_pos.2 hα) hL zero_le_one fun u hu ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), one_mul, sub_sub_cancel_left]
  rw [one_mul, Real.rpow_neg hL.le, ← Real.inv_rpow hL.le, ← one_div, mul_comm] at h
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α) * Real.exp (-(L * u))) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le ht]
  refine le_trans (le_of_eq ?_) ((Real.le_norm_self _).trans h)
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [smul_eq_mul, neg_mul, mul_comm]

/-- For a kernel `K` continuous on the triangle and large `L`, the integrals of
`(t - s)^(-α) exp (-L (t - s)) ‖K(t, s)‖` over `[0, t]` are at most `1 / 2`. -/
private theorem exists_integral_norm_exp_smul_le_half (hα : α < 1) {K : ℝ → ℝ → E →L[ℝ] E}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T,
      ∫ s in 0..t, (t - s) ^ (-α) * ‖Real.exp (-(L * (t - s))) • K t s‖ ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  obtain ⟨L, hL, hLM⟩ : ∃ L > 0, (1 / L) ^ (1 - α) * Real.Gamma (1 - α) * max M 0 ≤ 1 / 2 := by
    have hlim : Tendsto (fun L : ℝ ↦ (1 / L) ^ (1 - α) * Real.Gamma (1 - α) * max M 0) atTop
        (𝓝 0) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).rpow_const
        (p := 1 - α) (.inr (by linarith))).mul_const (Real.Gamma (1 - α)) |>.mul_const (max M 0)
      simpa [Real.zero_rpow (by linarith : 1 - α ≠ 0)] using h
    exact ((eventually_gt_atTop 0).and (hlim.eventually_le_const one_half_pos)).exists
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
          (le_max_right _ _)).trans hLM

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

end TauCeti
