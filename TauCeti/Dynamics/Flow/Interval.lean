/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.ODE.Gronwall.Forcing
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Analysis.ODE.Gronwall.IntegralCurve
import TauCeti.Analysis.ODE.VariationalEquation
import TauCeti.Topology.Order.ProjIcc

/-!
# Flows of time-dependent vector fields on a closed interval

`IsFlowOn v φ a b` records that `φ` starts at the identity at time `a` and each trajectory solves
the ODE for `v` on `[a, b]`. A uniform Lipschitz bound on `v` in space gives uniqueness and
exponential distance bounds in both time directions. These bounds give joint continuity on
the interval and control the distortion of each time map and its inverse. When the field is
also continuous in time, the speed of each trajectory grows at most affinely in its starting
point.

The flows of two fields drift apart at a rate controlled by their difference: if `w` is
continuous in time and `K`-Lipschitz in space, and `s ↦ u s (φ s x)` is continuous on `[a, b]`
(for instance when `u` is jointly continuous), the distance between the flows of `u` and `w`
at time `t` is at most `∫ s in a..t, exp (K (t - s)) ‖u s (φ s x) - w s (φ s x)‖`, the difference
of the fields being measured along the trajectory of the flow `φ` of `u`
(`TauCeti.IsFlowOn.dist_le_integral`). This is the pathwise sampling error of replacing an exact
field by an approximate one. Without a Lipschitz condition on either field, the distance is still
at most the integral of the difference of the two velocities, each taken along its own
trajectory (`TauCeti.IsFlowOn.dist_le_integral_norm_sub`).

On a Banach space, a field continuous in time and uniformly Lipschitz in space on `[a, b]`
admits a jointly continuous flow with bijective time maps. The existence proof extends the
field constantly in time at each endpoint and applies `ODE.nonautonomousSolution`. The flow
itself can then be extended constantly past the endpoints.

If the field is also differentiable in space, with a derivative jointly continuous on
`[a, b] × E`, then each time map is differentiable (`IsFlowOn.differentiable`), its derivative is
jointly continuous (`IsFlowOn.continuousOn_fderiv`) and solves the variational equation
(`IsFlowOn.hasDerivWithinAt_fderiv`).
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flow on `[a, b]` starts at the identity at time `a` and follows `v` on `[a, b]`.
Its values away from `[a, b]` are unrestricted except for the initial condition at `a`. -/
structure IsFlowOn (v φ : ℝ → E → E) (a b : ℝ) : Prop where
  /-- The initial map is the identity. -/
  initial (x : E) : φ a x = x
  /-- Each trajectory is an integral curve on the closed interval. -/
  isIntegralCurveOn (x : E) : IsIntegralCurveOn (φ · x) v (Icc a b)

variable {v φ ψ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}

namespace IsFlowOn

/-- Two flows of the same spatially Lipschitz field agree on the interval. -/
theorem eqOn (hφ : IsFlowOn v φ a b) (hψ : IsFlowOn v ψ a b)
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    EqOn φ ψ (Icc a b) := by
  intro t ht
  funext x
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hψ.isIntegralCurveOn x) hLip
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, dist_le_zero] using h

/-- The spatial Lipschitz constant of the time map at `t` is at most `exp (K * (t - a))`. -/
theorem lipschitzWith (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (K * (t - a))).toNNReal (φ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hφ.isIntegralCurveOn y) hLip
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [hφ.initial, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm (dist x y),
    Real.coe_toNNReal _ (Real.exp_nonneg _)] using h

/-- On the whole interval, every time map is `exp (K * (b - a))`-Lipschitz. -/
theorem lipschitzWith_uniform (hφ : IsFlowOn v φ a b)
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (Real.exp (K * (b - a))).toNNReal (φ t) := by
  refine (hφ.lipschitzWith hLip ht).weaken ?_
  gcongr
  exact ht.2

/-- Along a flow of a field continuous in time and uniformly Lipschitz in space on `[a, b]`,
the speed of the trajectory starting at `x` grows at most affinely in `‖x‖`. -/
theorem exists_nnNorm_le_add_mul (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ A B : ℝ≥0, ∀ t ∈ Icc a b, ∀ x, ‖v t (φ t x)‖₊ ≤ A + B * ‖x‖₊ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 0)
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hφ.isIntegralCurveOn 0).continuousOn
  refine ⟨M₁.toNNReal + K * M₂.toNNReal, K * (Real.exp (K * (b - a))).toNNReal,
    fun t ht x ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
  -- the field at the trajectory, against the field at the origin
  have hv : ‖v t (φ t x)‖ ≤ ‖v t 0‖ + K * ‖φ t x‖ := by
    have h := (hLip t ht).norm_sub_le (φ t x) 0
    rw [sub_zero] at h
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h)
  -- the trajectory from `x`, against the trajectory from the origin
  have hφx : ‖φ t x‖ ≤ ‖φ t 0‖ + Real.exp (K * (b - a)) * ‖x‖ := by
    have h := (hφ.lipschitzWith_uniform hLip ht).norm_sub_le x 0
    rw [sub_zero, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h)
  calc ‖v t (φ t x)‖ ≤ ‖v t 0‖ + K * ‖φ t x‖ := hv
    _ ≤ M₁.toNNReal + K * (M₂.toNNReal + Real.exp (K * (b - a)) * ‖x‖) := by
      gcongr
      · exact (hM₁ t ht).trans (Real.le_coe_toNNReal M₁)
      · exact hφx.trans (add_le_add ((hM₂ t ht).trans (Real.le_coe_toNNReal M₂)) le_rfl)
    _ = M₁.toNNReal + K * M₂.toNNReal + K * Real.exp (K * (b - a)) * ‖x‖ := by ring

/-- The reverse spatial distance bound has the same factor `exp (K * (t - a))`.
In particular, every time map is injective, including on incomplete spaces. -/
theorem antilipschitzWith (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) : AntilipschitzWith (Real.exp (K * (t - a))).toNNReal (φ t) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp (hφ.isIntegralCurveOn y) hLip ht
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  simpa only [hφ.initial, abs_sub_comm a t, abs_of_nonneg (sub_nonneg.mpr ht.1),
    mul_comm (dist (φ t x) (φ t y)), Real.coe_toNNReal _ (Real.exp_nonneg _)] using h

/-- A flow of a uniformly spatially Lipschitz field is jointly continuous on `[a, b] × E`. -/
theorem continuousOn (hφ : IsFlowOn v φ a b) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry φ)
    (Real.exp (K * (b - a))).toNNReal (fun t ht ↦ ?_)
    fun x _ ↦ (hφ.isIntegralCurveOn x).continuousOn
  exact (hφ.lipschitzWith_uniform hLip ht).lipschitzOnWith

/-- **Comparison of two flows.** Let `φ` be a flow of `u` and `ψ` a flow of `w` on `[a, b]`,
with `w` continuous in time and `K`-Lipschitz in space. If `s ↦ u s (φ s x)` is continuous on
`[a, b]`, for instance when `u` is jointly continuous on `[a, b] × E`, then for `t ∈ [a, b]` the
distance `dist (φ t x) (ψ t x)` is at most the difference `u - w` along the trajectory `φ · x`,
integrated against the weight `exp (K (t - s))`. No Lipschitz condition is placed on `u`. -/
theorem dist_le_integral {u w : ℝ → E → E} (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hwc : ∀ y, ContinuousOn (w · y) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (w s))
    {x : E} (hu : ContinuousOn (fun s ↦ u s (φ s x)) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (φ t x) (ψ t x) ≤
      ∫ s in a..t, Real.exp (K * (t - s)) * ‖u s (φ s x) - w s (φ s x)‖ := by
  have hw : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry w) K
      (fun s hs ↦ (hLip s hs).lipschitzOnWith) fun y _ ↦ hwc y
  have hwφ : ContinuousOn (fun s ↦ w s (φ s x)) (Icc a b) :=
    hw.comp (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have h := (hφ.isIntegralCurveOn x).dist_le_mul_exp_add_integral (hψ.isIntegralCurveOn x)
    (fun s hs ↦ hLip s (Ico_subset_Icc_self hs)) (hu.sub hwφ).norm
    (fun s _ ↦ (dist_eq_norm _ _).le) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, zero_add, Pi.sub_apply] using h

/-- The distance between the trajectories from `x` of a flow `φ` of `u` and a flow `ψ` of `w` on
`[a, b]` is at most the integral of the difference of the two velocities, each taken along its own
trajectory, provided that this difference is continuous in time. No regularity in space is
placed on `u` or on `w`. -/
theorem dist_le_integral_norm_sub {u w : ℝ → E → E} (hφ : IsFlowOn u φ a b)
    (hψ : IsFlowOn w ψ a b) {x : E}
    (hc : ContinuousOn (fun s ↦ u s (φ s x) - w s (ψ s x)) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (φ t x) (ψ t x) ≤ ∫ s in a..t, ‖u s (φ s x) - w s (ψ s x)‖ := by
  -- Each trajectory is an integral curve of its velocity along it, a field constant in space.
  have h₁ : IsIntegralCurveOn (φ · x) (fun s _ ↦ u s (φ s x)) (Icc a b) :=
    fun s hs ↦ hφ.isIntegralCurveOn x s hs
  have h₂ : IsIntegralCurveOn (ψ · x) (fun s _ ↦ w s (ψ s x)) (Icc a b) :=
    fun s hs ↦ hψ.isIntegralCurveOn x s hs
  have h := h₁.dist_le_mul_exp_add_integral h₂ (K := 0) (fun _ _ ↦ LipschitzWith.const _)
    hc.norm (fun s _ ↦ (dist_eq_norm _ _).le) ht
  simpa only [hφ.initial, hψ.initial, dist_self, zero_mul, NNReal.coe_zero, Real.exp_zero,
    one_mul, zero_add] using h

end IsFlowOn

section Complete

variable [CompleteSpace E]

/-- Construct a flow whose time maps on the interval are bijective. -/
private theorem exists_isFlowOn_continuous_bijective
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ φ : ℝ → E → E, IsFlowOn v φ a b ∧ Continuous (uncurry φ) ∧
      ∀ t ∈ Icc a b, Bijective (φ t) := by
  by_cases hab : a ≤ b
  · obtain ⟨clamp, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
    have ha := hfix (left_mem_Icc.mpr hab)
    have hv (x : E) : Continuous (fun t ↦ v (clamp t) x) :=
      (hcont x).comp_continuous hc hmem
    let sol := ODE.nonautonomousSolution (fun t ↦ v (clamp t)) hv (fun t ↦ hLip _ (hmem t))
    have hsol : Continuous (fun p : ℝ × E × ℝ ↦ sol p.1 p.2.1 p.2.2) :=
      ODE.continuous_nonautonomousSolution _ _ _
    refine ⟨fun t x ↦ sol a x (clamp t), ⟨fun x ↦ ?_, fun x t ht ↦ ?_⟩,
      hsol.comp (continuous_const.prodMk (continuous_snd.prodMk (hc.comp continuous_fst))), ?_⟩
    · simp only [ha, sol, ODE.nonautonomousSolution_self]
    · have h := (ODE.hasDerivAt_nonautonomousSolution _ hv (fun s ↦ hLip _ (hmem s))
        a x t).hasDerivWithinAt (s := Icc a b)
      simpa only [hfix ht] using
        (h.congr_of_mem (fun _ hs ↦ congrArg (sol a x) (hfix hs)) ht)
    · intro t ht
      simp only [hfix ht]
      have htrans (r s u : ℝ) (x : E) : sol s (sol r x s) u = sol r x u :=
        ODE.nonautonomousSolution_trans _ _ _ r s u x
      have hself (s : ℝ) (x : E) : sol s x s = x := ODE.nonautonomousSolution_self _ _ _ s x
      have hleft : LeftInverse (fun y ↦ sol t y a) (fun x ↦ sol a x t) :=
        fun x ↦ (htrans a t a x).trans (hself a x)
      have hright : RightInverse (fun y ↦ sol t y a) (fun x ↦ sol a x t) :=
        fun x ↦ (htrans t a t x).trans (hself t x)
      exact ⟨hleft.injective, hright.surjective⟩
  · have hempty := Icc_eq_empty hab
    exact ⟨fun _ x ↦ x, ⟨fun _ ↦ rfl, fun _ t ht ↦ (hempty.subset ht).elim⟩, continuous_snd,
      fun _ ht ↦ (hempty.subset ht).elim⟩

/-- A field continuous in time and uniformly Lipschitz in space on `[a, b]` has a flow
jointly continuous on all of `ℝ × E`. -/
theorem exists_isFlowOn (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) :
    ∃ φ : ℝ → E → E, IsFlowOn v φ a b ∧ Continuous (uncurry φ) := by
  obtain ⟨φ, hφ, hc, _⟩ := exists_isFlowOn_continuous_bijective hcont hLip
  exact ⟨φ, hφ, hc⟩

/-- Every time map of a flow for a continuous-in-time, uniformly spatially Lipschitz field
on a Banach space is bijective. -/
theorem IsFlowOn.bijective (hφ : IsFlowOn v φ a b) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) {t : ℝ} (ht : t ∈ Icc a b) :
    Bijective (φ t) := by
  obtain ⟨ψ, hψ, _, hb⟩ := exists_isFlowOn_continuous_bijective hcont hLip
  exact (hφ.eqOn hψ hLip ht).symm ▸ hb t ht

/-- A time map of a flow on a Banach space is a homeomorphism whose inverse is
`exp (K * (t - a))`-Lipschitz. -/
theorem IsFlowOn.exists_homeomorph (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ LipschitzWith (Real.exp (K * (t - a))).toNNReal e.symm := by
  have hanti := hφ.antilipschitzWith hLip ht
  have hemb := hanti.isEmbedding (hφ.lipschitzWith hLip ht).continuous
  let e := hemb.toHomeomorphOfSurjective (hφ.bijective hcont hLip ht).surjective
  have he : (e : E → E) = φ t := funext fun x ↦ by simp [e]
  refine ⟨e, he, hanti.to_rightInverse fun x ↦ ?_⟩
  rw [← he, e.apply_symm_apply]

/-- The time-dependent flow of a field with globally Lipschitz suspension is a flow on every
closed interval with that initial time. -/
theorem isFlowOn_timeDependentFlow (hv : LipschitzWith K (timeDependentSuspension v)) :
    IsFlowOn v (timeDependentFlow v hv a) a b :=
  ⟨timeDependentFlow_self v hv a,
    fun x t _ ↦ (hasDerivAt_timeDependentFlow v hv a t x).hasDerivWithinAt⟩

section Differentiable

variable (hφ : IsFlowOn v φ a b) (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
  (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s)) (hd : ∀ s ∈ Icc a b, Differentiable ℝ (v s))
  (hdc : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2) (Icc a b ×ˢ univ))

include hφ hcont hLip hd hdc

/-- On `[a, b]`, a flow of a field which is `C¹` in space agrees with the solutions of a field with
the same regularity on the whole time axis, obtained by freezing the field outside `[a, b]`. -/
theorem IsFlowOn.exists_eq_nonautonomousSolution (hab : a ≤ b) :
    ∃ (w : ℝ → E → E) (hwc : ∀ x, Continuous (w · x)) (hw : ∀ t, LipschitzWith K (w t)),
      (∀ t, Differentiable ℝ (w t)) ∧ (Continuous fun p : ℝ × E ↦ fderiv ℝ (w p.1) p.2) ∧
      EqOn w v (Icc a b) ∧
      ∀ t ∈ Icc a b, φ t = fun x ↦ ODE.nonautonomousSolution w hwc hw a x t := by
  obtain ⟨clamp, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  have hwc (x : E) : Continuous fun t ↦ v (clamp t) x := (hcont x).comp_continuous hc hmem
  refine ⟨fun t ↦ v (clamp t), hwc, fun t ↦ hLip _ (hmem t), fun t ↦ hd _ (hmem t),
    hdc.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨hmem p.1, mem_univ _⟩, fun t ht ↦ congrArg v (hfix ht), fun t ht ↦ ?_⟩
  funext x
  have h := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt (fun t ↦ v (clamp t)) hwc
    (fun t ↦ hLip _ (hmem t)) ordConnected_Icc (left_mem_Icc.2 hab) (γ := (φ · x))
    (fun s hs ↦ by simpa only [hfix hs] using hφ.isIntegralCurveOn x s hs) ht
  simpa only [hφ.initial] using h

/-- Each time map of a flow of a field which is `C¹` in space is differentiable. -/
theorem IsFlowOn.differentiable {t : ℝ} (ht : t ∈ Icc a b) : Differentiable ℝ (φ t) := by
  obtain ⟨w, hwc, hw, hwd, hwdc, -, hφw⟩ :=
    hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc (ht.1.trans ht.2)
  rw [hφw t ht]
  exact ODE.differentiable_nonautonomousSolution hwc hw hwd hwdc a t

/-- **The variational equation of a flow on an interval.** The derivative `Dφ_t(x)` of a flow of a
field `v` which is `C¹` in space satisfies `d/dt Dφ_t(x) = Dv_t(φ_t x) ∘ Dφ_t(x)` on `[a, b]`. -/
theorem IsFlowOn.hasDerivWithinAt_fderiv {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ (φ s) x)
      (fderiv ℝ (v t) (φ t x) ∘L fderiv ℝ (φ t) x) (Icc a b) t := by
  obtain ⟨w, hwc, hw, hwd, hwdc, hwv, hφw⟩ :=
    hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc (ht.1.trans ht.2)
  rw [← hwv ht, hφw t ht]
  exact (ODE.hasDerivAt_fderiv_nonautonomousSolution hwc hw hwd hwdc a x t).hasDerivWithinAt
    |>.congr (fun s hs ↦ by rw [hφw s hs]) (by rw [hφw t ht])

/-- The derivative of a flow of a field which is `C¹` in space is jointly continuous. -/
theorem IsFlowOn.continuousOn_fderiv :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (φ p.1) p.2) (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨w, hwc, hw, hwd, hwdc, -, hφw⟩ :=
      hφ.exists_eq_nonautonomousSolution hcont hLip hd hdc hab
    refine ((ODE.continuous_fderiv_nonautonomousSolution hwc hw hwd hwdc).comp
      (f := fun p : ℝ × E ↦ (a, p.2, p.1)) (by fun_prop)).continuousOn.congr fun p hp ↦ ?_
    simp only [hφw p.1 hp.1, Function.comp_apply]
  · simp [Icc_eq_empty hab]

end Differentiable

end Complete

end TauCeti

end
