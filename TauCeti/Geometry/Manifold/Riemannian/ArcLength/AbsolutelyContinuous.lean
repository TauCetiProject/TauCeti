/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lipschitz.Curve.Velocity
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Curve.AbsolutelyContinuous
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.ChangeOfParameter.Primitive
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.IntegrableDeriv
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Arc length of absolutely continuous curves in Riemannian manifolds

Let `γ` be a locally absolutely continuous curve on an interval `s` in a manifold with a continuous
Riemannian metric, and suppose that `γ` is differentiable at almost every parameter. In finite
dimensions this is automatic, by
`TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.ae_mdifferentiableAt`.
The speed `‖γ'‖` is then locally integrable on `s`, and `γ` is locally Lipschitz if its speed is
bounded almost everywhere.

If the velocity is nonzero at almost every parameter, the arc length `σ x = ∫ r in t₀..x, ‖γ' r‖`,
for `t₀ ∈ s`, is an oriented change of parameter from `s` onto the interval `σ '' s`. In particular
its inverse is locally absolutely continuous, although it need not be Lipschitz. Hence `γ = δ ∘ σ`
on `s` for a locally Lipschitz curve `δ` on `σ '' s` with unit speed at almost every parameter. The
interval `s` can be open, half-open or closed, bounded or not. For `C¹` curves with nowhere zero
velocity on `[a, b]` see `TauCeti.Manifold.exists_unit_speed_reparametrization_Icc`.

## Main results

In the namespace `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn`:

* `locallyIntegrableOn_norm_curveVelocity`: the speed is locally integrable.
* `pathELength_eq_ofReal_integral_norm_curveVelocity`: the length is the integral of the speed.
* `isLocallyLipschitzCurveOn_of_ae_norm_curveVelocity_le`: curves of bounded speed are locally
  Lipschitz.
* `isOrientedChangeOfParameter_integral_norm_curveVelocity`: the arc length is an oriented change of
  parameter.
* `exists_unitSpeed_reparametrization`: reparametrization to unit speed.
* `exists_unitSpeed_reparametrization_velocityIn` and
  `exists_unitSpeed_reparametrization_velocityIn_Icc`: the case of velocities in a cone, on
  arbitrary and on closed intervals.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ δ : ℝ → M} {s : Set ℝ} {a b t₀ : ℝ}

/-- A curve with nonzero velocity at `t` is differentiable there. -/
theorem mdifferentiableAt_of_curveVelocity_ne_zero {t : ℝ} (h : curveVelocity I γ t ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
  not_imp_comm.1 curveVelocity_eq_zero_of_not_mdifferentiableAt h

variable [IsManifold I 1 M]

/-- The inverse of the trivialization at `x` maps the derivative of a curve read in the chart at `x`
to the velocity of the curve. Differentiability is not needed: otherwise both sides vanish. -/
theorem _root_.ContinuousAt.symmL_deriv_extChartAt_comp {t : ℝ} {x : M} (hγ : ContinuousAt γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ (γ t) (deriv (extChartAt I x ∘ γ) t) =
      curveVelocity I γ t := by
  rw [curveVelocity_apply, ← fderiv_apply_one_eq_deriv]
  exact hγ.symmL_fderiv_extChartAt_comp_apply hx 1

/-- The derivative of a curve read in the chart at `x` is the coordinate vector of its velocity in
the trivialization at `x`. -/
theorem _root_.ContinuousAt.deriv_extChartAt_comp {t : ℝ} {x : M} (hγ : ContinuousAt γ t)
    (hx : γ t ∈ (extChartAt I x).source) :
    deriv (extChartAt I x ∘ γ) t =
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)
        (curveVelocity I γ t) := by
  rw [← hγ.symmL_deriv_extChartAt_comp hx, Trivialization.continuousLinearMapAt_symmL]
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

/-- A chart whose domain contains the point `γ t` of a differentiable curve gives a differentiable
coordinate curve. -/
private theorem differentiableAt_extChartAt_comp {t : ℝ} {x : M}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hx : γ t ∈ (extChartAt I x).source) :
    DifferentiableAt ℝ (extChartAt I x ∘ γ) t :=
  mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp t hγ)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace IsLocallyAbsolutelyContinuousCurveOn

/-! ### Speed and length -/

/-- **The speed is locally integrable.** The Riemannian norm of the velocity of a locally absolutely
continuous curve that is differentiable almost everywhere is locally integrable. The model space
need not be complete. -/
theorem locallyIntegrableOn_norm_curveVelocity (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    LocallyIntegrableOn (fun t ↦ ‖curveVelocity I γ t‖) s := by
  intro t ht
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) (γ t)
  obtain ⟨C, -, hC⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) (γ t)
  obtain ⟨p, q, htpq, hnhds, hsub, hmaps, hac⟩ := h.exists_Icc_mem_nhdsWithin hs ht hC
  have hpq := htpq.1.trans htpq.2
  refine ⟨Icc p q, hnhds, ?_⟩
  have hcont (r : ℝ) (hr : r ∈ Ioo p q) : ContinuousAt γ r :=
    h.continuousOn.continuousAt (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hsub)
  have hint : IntegrableOn (deriv (extChartAt I (γ t) ∘ γ)) (Icc p q) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).1
      (hac.intervalIntegrable_deriv_of_ae_differentiableAt ?_)
    filter_upwards [hd] with r hr hrpq
    rw [uIoc_of_le hpq] at hrpq
    have hrpq' := Ioc_subset_Icc_self hrpq
    exact differentiableAt_extChartAt_comp (hr (hsub hrpq')) (hmaps hrpq').2
  rw [integrableOn_Icc_iff_integrableOn_Ioo] at hint ⊢
  refine (hint.norm.const_mul C).mono' ?_ ?_
  · -- The norm of the vector with coordinates `v` over `γ r` is continuous in `(r, v)`.
    have hG : Continuous fun z : ℝ × E ↦
        ‖T.symmL ℝ (IccExtend hpq ((Icc p q).domRestrict γ) z.1) z.2‖ := by
      refine continuous_iff_continuousAt.2 fun z ↦ T.continuousAt_norm_symmL ?_
        continuousAt_snd ?_
      · exact ((continuousOn_iff_continuous_domRestrict.1
          (h.continuousOn.mono hsub)).Icc_extend'.comp continuous_fst).continuousAt
      · rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact (hmaps (projIcc p q hpq z.1).2).2
    refine (hG.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hint.aestronglyMeasurable)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' := Ioo_subset_Icc_self hr
    simp only [id_eq, IccExtend_of_mem _ _ hr', domRestrict_apply]
    rw [(hcont r hr).symmL_deriv_extChartAt_comp (hmaps hr').2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' := hmaps (Ioo_subset_Icc_self hr)
    rw [norm_norm, ← (hcont r hr).symmL_deriv_extChartAt_comp hr'.2]
    exact ContinuousLinearMap.le_of_opNorm_le _ hr'.1.le _

/-- The speed of a locally absolutely continuous curve that is differentiable almost everywhere is
interval integrable between any two parameters. -/
theorem intervalIntegrable_norm_curveVelocity (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ha : a ∈ s)
    (hb : b ∈ s) : IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖) volume a b :=
  (h.locallyIntegrableOn_norm_curveVelocity hs hd).intervalIntegrable (hs.uIcc_subset ha hb)

/-- **Length is the integral of the speed** for an absolutely continuous curve on `[a, b]` that is
differentiable almost everywhere. In particular the length is finite. -/
theorem pathELength_eq_ofReal_integral_norm_curveVelocity
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b))
    (hd : ∀ᵐ t, t ∈ Icc a b → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    Manifold.pathELength I γ a b = ENNReal.ofReal (∫ t in a..b, ‖curveVelocity I γ t‖) := by
  rcases le_total a b with hab | hba
  · have hint := (h.intervalIntegrable_norm_curveVelocity ordConnected_Icc hd
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)).1
    rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Icc, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _),
      restrict_Ioc_eq_restrict_Icc]
    simp only [ofReal_norm]
  · rw [pathELength_eq_zero_of_le hba, intervalIntegral.integral_symm, eq_comm,
      ENNReal.ofReal_eq_zero, neg_nonpos]
    exact intervalIntegral.integral_nonneg hba fun _ _ ↦ norm_nonneg _

/-- The arc length between two parameters `x ≤ y` is the distance of their arc length parameters. -/
theorem pathELength_eq_edist_integral (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ht₀ : t₀ ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    Manifold.pathELength I γ a b = edist (∫ r in t₀..a, ‖curveVelocity I γ r‖)
      (∫ r in t₀..b, ‖curveVelocity I γ r‖) := by
  have hsub := hs.out ha hb
  rw [(h.mono hsub).pathELength_eq_ofReal_integral_norm_curveVelocity
      (hd.mono fun _ ht hmem ↦ ht (hsub hmem)), edist_comm, edist_dist, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left
      (h.intervalIntegrable_norm_curveVelocity hs hd ht₀ hb)
      (h.intervalIntegrable_norm_curveVelocity hs hd ht₀ ha),
    abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]

/-- The arc length is nondecreasing. -/
theorem monotoneOn_integral_norm_curveVelocity (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ht₀ : t₀ ∈ s) :
    MonotoneOn (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s := fun x hx y hy hxy ↦ by
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_norm_curveVelocity hs hd ht₀ hy)
    (h.intervalIntegrable_norm_curveVelocity hs hd ht₀ hx)]
  exact intervalIntegral.integral_nonneg hxy fun _ _ ↦ norm_nonneg _

/-! ### Curves of bounded speed -/

/-- **Curves of bounded speed are locally Lipschitz.** A locally absolutely continuous curve on an
interval that is differentiable with speed at most `K` at almost every parameter is locally
Lipschitz. -/
theorem isLocallyLipschitzCurveOn_of_ae_norm_curveVelocity_le
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {K : ℝ}
    (hK : ∀ᵐ t, t ∈ s → ‖curveVelocity I γ t‖ ≤ K) : IsLocallyLipschitzCurveOn I γ s := by
  refine isLocallyLipschitzCurveOn_iff.2 fun t ht ↦ ?_
  obtain ⟨C, hC⟩ :=
    exists_eventually_norm_continuousLinearMapAt_le E (fun x : M ↦ TangentSpace I x) (γ t)
  obtain ⟨p, q, htpq, hnhds, hsub, hmaps, hac⟩ := h.exists_Icc_mem_nhdsWithin hs ht hC
  have hpq := htpq.1.trans htpq.2
  refine ⟨Icc p q, hnhds, Real.toNNReal (|C| * K), fun r hr ↦ (hmaps hr).2, fun x hx y hy ↦ ?_⟩
  rw [← uIcc_of_le hpq] at hx hy
  -- The derivative of the coordinate curve is at most `|C| * K`.
  have hle : ∀ᵐ r, r ∈ uIoc x y →
      metricDerivative (extChartAt I (γ t) ∘ γ) r ≤ (Real.toNNReal (|C| * K) : ℝ≥0∞) := by
    filter_upwards [hd, hK, hs.convex.ae_mem_interior] with r hdr hKr hir hr
    have hr' : r ∈ Icc p q := uIcc_of_le hpq ▸ uIcc_subset_uIcc hx hy (uIoc_subset_uIcc hr)
    have hrs := hsub hr'
    have hcont := h.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 (hir hrs))
    rw [(differentiableAt_extChartAt_comp (hdr hrs) (hmaps hr').2).hasDerivAt.metricDerivative_eq,
      hcont.deriv_extChartAt_comp (hmaps hr').2, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((hmaps hr').1 _).trans ?_)
    exact mul_le_mul (le_abs_self C) (hKr hrs) (norm_nonneg _) (abs_nonneg C)
  calc edist ((extChartAt I (γ t) ∘ γ) x) ((extChartAt I (γ t) ∘ γ) y)
      ≤ ∫⁻ r in uIoc x y, metricDerivative (extChartAt I (γ t) ∘ γ) r :=
        hac.edist_le_lintegral_metricDerivative hx hy
    _ ≤ ∫⁻ _ in uIoc x y, (Real.toNNReal (|C| * K) : ℝ≥0∞) :=
        setLIntegral_mono_ae' measurableSet_uIoc hle
    _ = Real.toNNReal (|C| * K) * edist x y := by
        rw [setLIntegral_const, Real.volume_uIoc, edist_comm, edist_dist, Real.dist_eq]

/-! ### Reparametrization to unit speed -/

/-- **The arc length is an oriented change of parameter.** If the velocity of a locally absolutely
continuous curve on an interval `s` is nonzero at almost every parameter, then the arc length
measured from a point of `s` is an oriented change of parameter from `s` onto its image. In
particular its inverse is locally absolutely continuous. -/
theorem isOrientedChangeOfParameter_integral_norm_curveVelocity
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (h0 : ∀ᵐ t, t ∈ s → curveVelocity I γ t ≠ 0) (ht₀ : t₀ ∈ s) :
    IsOrientedChangeOfParameter (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s
      ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) :=
  (h.locallyIntegrableOn_norm_curveVelocity hs
    (h0.mono fun _ ht hts ↦ mdifferentiableAt_of_curveVelocity_ne_zero
      (ht hts))).isOrientedChangeOfParameter_intervalIntegral hs ht₀
    (h0.mono fun _ ht hts ↦ norm_pos_iff.2 (ht hts))

/-- On `[a, b]`, the arc length measured from `a` is an oriented change of parameter onto `[0, L]`,
with `L` the integral of the speed. -/
theorem isOrientedChangeOfParameter_integral_norm_curveVelocity_Icc (hab : a ≤ b)
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b))
    (h0 : ∀ᵐ t, t ∈ Icc a b → curveVelocity I γ t ≠ 0) :
    IsOrientedChangeOfParameter (fun x ↦ ∫ r in a..x, ‖curveVelocity I γ r‖) (Icc a b)
      (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) := by
  have hσ := h.isOrientedChangeOfParameter_integral_norm_curveVelocity ordConnected_Icc h0
    (left_mem_Icc.2 hab)
  rwa [hσ.continuousOn.image_Icc_of_monotoneOn hab hσ.strictMonoOn.monotoneOn,
    intervalIntegral.integral_same] at hσ

/-- If `γ = δ ∘ σ` on the parameter interval, with `σ` the arc length of `γ`, then `δ` has unit
speed at almost every parameter. -/
theorem ae_norm_curveVelocity_eq_one (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (h0 : ∀ᵐ t, t ∈ s → curveVelocity I γ t ≠ 0) (ht₀ : t₀ ∈ s)
    (hδ : EqOn γ (δ ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s) :
    ∀ᵐ y, y ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s → ‖curveVelocity I δ y‖ = 1 := by
  have hσ := h.isOrientedChangeOfParameter_integral_norm_curveVelocity hs h0 ht₀
  have hint : ∀ a ∈ s, ∀ b ∈ s, IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖) volume a b :=
    fun a ha b hb ↦ h.intervalIntegrable_norm_curveVelocity hs
      (h0.mono fun _ ht hts ↦ mdifferentiableAt_of_curveVelocity_ne_zero (ht hts)) ha hb
  refine hσ.ae_comp_iff.1 ?_
  filter_upwards [hσ.ae_curveVelocity_comp_eq_smul (I := I) δ, h0, hs.convex.ae_mem_interior,
    (ae_restrict_iff' hs.measurableSet).1 (hs.ae_hasDerivAt_integral hint)]
    with x hx h0x hxi hdx hxs
  have hev := hδ.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hxi hxs))
  have hnorm : ‖curveVelocity I γ x‖ = ‖curveVelocity I γ x‖ *
      ‖curveVelocity I δ (∫ r in t₀..x, ‖curveVelocity I γ r‖)‖ := by
    conv_lhs => rw [Filter.EventuallyEq.norm_curveVelocity_eq (I := I) hev, hx hxs,
      (hdx hxs t₀ ht₀).deriv, norm_smul, norm_norm]
  exact (mul_eq_left₀ (norm_ne_zero_iff.2 (h0x hxs))).1 hnorm.symm

/-- **Reparametrization to unit speed.** Let `γ` be a locally absolutely continuous curve on an
interval `s` whose velocity is nonzero at almost every parameter, and let `σ` be its arc length
measured from `t₀ ∈ s`. Then `γ = δ ∘ σ` on `s` for a locally Lipschitz curve `δ` on the interval
`σ '' s` with unit speed at almost every parameter. The curve `γ` is an oriented reparametrization
of `δ`, by `isOrientedChangeOfParameter_integral_norm_curveVelocity`. -/
theorem exists_unitSpeed_reparametrization (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (h0 : ∀ᵐ t, t ∈ s → curveVelocity I γ t ≠ 0) (ht₀ : t₀ ∈ s) :
    ∃ δ : ℝ → M, EqOn γ (δ ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s ∧
      IsLocallyLipschitzCurveOn I δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      ∀ᵐ y, y ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s →
        ‖curveVelocity I δ y‖ = 1 := by
  have hσ := h.isOrientedChangeOfParameter_integral_norm_curveVelocity hs h0 ht₀
  obtain ⟨ψ, -, hl, -⟩ := hσ.exists_inverse
  have hδ : EqOn γ ((γ ∘ ψ) ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s :=
    fun x hx ↦ congrArg γ (hl hx).symm
  have hunit := h.ae_norm_curveVelocity_eq_one hs h0 ht₀ hδ
  refine ⟨γ ∘ ψ, hδ, ?_, hunit⟩
  have hac := (IsOrientedReparametrization.isLocallyAbsolutelyContinuousCurveOn_iff (I := I)
    ⟨_, hσ, hδ⟩).1 h
  refine hac.isLocallyLipschitzCurveOn_of_ae_norm_curveVelocity_le hσ.ordConnected_right ?_
    (hunit.mono fun _ hy hmem ↦ (hy hmem).le)
  filter_upwards [hunit] with y hy hmem
  refine mdifferentiableAt_of_curveVelocity_ne_zero (norm_ne_zero_iff.1 ?_)
  rw [hy hmem]
  exact one_ne_zero

/-- **Reparametrization to unit speed, for velocities in a cone.** Let `C` be a set of nonzero
tangent vectors closed under multiplication by positive scalars. If almost all velocities of a
locally absolutely continuous curve `γ` on an interval `s` lie in `C`, then `γ = δ ∘ σ` on `s`, with
`σ` the arc length measured from `t₀ ∈ s`, for a curve `δ` on `σ '' s` which on every closed
subinterval is locally Lipschitz with velocities in `C`, and which has unit speed at almost every
parameter. -/
theorem exists_unitSpeed_reparametrization_velocityIn {C : Set (TangentBundle I M)}
    (hC : ∀ ⦃x : M⦄ ⦃v : TangentSpace I x⦄ ⦃c : ℝ⦄, 0 < c →
      (⟨x, v⟩ : TangentBundle I M) ∈ C → (⟨x, c • v⟩ : TangentBundle I M) ∈ C)
    (hC₀ : ∀ p ∈ C, p.snd ≠ 0) (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → curveVelocityLift I γ t ∈ C) (ht₀ : t₀ ∈ s) :
    ∃ δ : ℝ → M, EqOn γ (δ ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s ∧
      IsOrientedReparametrization γ s δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      (∀ c ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s,
        ∀ d ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s, c < d →
          IsLipschitzCurveWithVelocityIn C δ c d) ∧
      ∀ᵐ y, y ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s →
        ‖curveVelocity I δ y‖ = 1 := by
  have h0 : ∀ᵐ t, t ∈ s → curveVelocity I γ t ≠ 0 := by
    filter_upwards [hv] with t ht hts
    have := hC₀ _ (ht hts)
    rwa [curveVelocityLift_apply] at this
  have hσ := h.isOrientedChangeOfParameter_integral_norm_curveVelocity hs h0 ht₀
  obtain ⟨δ, hδ, hlip, hunit⟩ := h.exists_unitSpeed_reparametrization hs h0 ht₀
  have hrep : IsOrientedReparametrization γ s δ
      ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) := ⟨_, hσ, hδ⟩
  refine ⟨δ, hδ, hrep, fun c hc d hd hcd ↦ ?_, hunit⟩
  have hsub := hσ.ordConnected_right.out hc hd
  refine ⟨hcd, hlip.mono hsub, (ae_restrict_iff' measurableSet_Icc).2 ?_⟩
  have hae := (hrep.ae_curveVelocityLift_mem_iff hC).1 <| by
    filter_upwards [hv, h0] with t ht h0t hts
    exact ⟨mdifferentiableAt_of_curveVelocity_ne_zero (h0t hts), ht hts⟩
  exact hae.mono fun _ hy hmem ↦ hy (hsub hmem)

/-- **Reparametrization to unit speed on `[a, b]`, for velocities in a cone.** Let `C` be a set of
nonzero tangent vectors closed under multiplication by positive scalars, and let `γ` be an
absolutely continuous curve on `[a, b]`, `a < b`, with almost all velocities in `C`. Then `γ` is an
oriented reparametrization of a locally Lipschitz curve on `[0, L]` from `γ a` to `γ b` with
velocities in `C` and unit speed at almost every parameter, where `L` is the length of `γ`. -/
theorem exists_unitSpeed_reparametrization_velocityIn_Icc {C : Set (TangentBundle I M)}
    (hC : ∀ ⦃x : M⦄ ⦃v : TangentSpace I x⦄ ⦃c : ℝ⦄, 0 < c →
      (⟨x, v⟩ : TangentBundle I M) ∈ C → (⟨x, c • v⟩ : TangentBundle I M) ∈ C)
    (hC₀ : ∀ p ∈ C, p.snd ≠ 0) (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b))
    (hab : a < b) (hv : ∀ᵐ t ∂volume.restrict (Icc a b), curveVelocityLift I γ t ∈ C) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      IsLipschitzCurveWithVelocityIn C δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 := by
  rw [ae_restrict_iff' measurableSet_Icc] at hv
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hσ := h.isOrientedChangeOfParameter_integral_norm_curveVelocity_Icc hab.le <| by
    filter_upwards [hv] with t ht hmem
    have := hC₀ _ (ht hmem)
    rwa [curveVelocityLift_apply] at this
  have hL := hσ.strictMonoOn ha hb hab
  simp only [intervalIntegral.integral_same] at hL
  obtain ⟨δ, hδ, hrep, hC, hunit⟩ := h.exists_unitSpeed_reparametrization_velocityIn hC hC₀
    ordConnected_Icc hv ha
  rw [hσ.image_eq] at hrep hC hunit
  refine ⟨δ, ?_, (hδ hb).symm, hrep, hC 0 (left_mem_Icc.2 hL.le) _ (right_mem_Icc.2 hL.le) hL,
    (ae_restrict_iff' measurableSet_Icc).2 hunit⟩
  simpa using (hδ ha).symm

end IsLocallyAbsolutelyContinuousCurveOn

end TauCeti.Manifold
