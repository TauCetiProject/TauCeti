/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.ConnectionCommutator
public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.SquareTimeConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.MFDeriv.Variation

/-!
# Reduced-action variation fields in a chart

The time derivative of the variation field and the variation acceleration are
computed using the slice connection at the given square time.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (T : ℝ)
  {x : M} {F : ℝ → ℝ → M} {r s : ℝ}

local notation "Q" => (fun p : ℝ × ℝ ↦ extChartAt I x (F (Prod.snd p) (Prod.fst p)))
local notation "D" => (fun p : ℝ × ℝ ↦ fderiv ℝ Q p (0, 1))
local notation "Vtime" => (fun p : ℝ × ℝ ↦ fderiv ℝ Q p (1, 0))

/-- The time covariant derivative in the chart reads the native along-curve derivative of the
variation field with the Levi-Civita connection at the square-time slice. -/
theorem symmL_chartTimeCovariantDerivative_variationVelocity
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ (F r s)
        (chartTimeCovariantDerivative (g.squareTimeChartConnection T x) Q D (s, r)) =
      ((g.metric (T - s ^ 2)).leviCivitaConnection).alongCurve (F r)
        (fun t ↦ curveVelocity I (fun a ↦ F a t) r) s := by
  let : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
  let V := fun t ↦ curveVelocity I (fun a ↦ F a t) r
  let e := trivializationAt E (TangentSpace I) x
  have he : F r s ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hQ := ContMDiffAt.contDiffAt_swappedChartVariation hF hx
  have hQd := hQ.differentiableAt (by norm_num)
  have hN : (fun t ↦ deriv (fun a ↦ extChartAt I x (F a t)) r) =ᶠ[𝓝 s] fun t ↦ D (t, r) :=
    eventually_deriv_eq_fderiv_slice (f := fun t a ↦ extChartAt I x (F a t))
      (hQ.of_le (by norm_num))
  have hD := (hQ.hasFDerivAt_fderiv_apply le_rfl (0, 1)).differentiableAt
  have htime : deriv (fun t ↦ extChartAt I x (F r t)) s = fderiv ℝ Q (s, r) (1, 0) :=
    by simpa only [timeFDeriv_apply] using (hasDerivAt_parameterCurve (F := Q) hQd).deriv
  have htimeD : deriv (fun t ↦ D (t, r)) s = fderiv ℝ D (s, r) (1, 0) :=
    by simpa only [timeFDeriv_apply] using (hasDerivAt_parameterCurve (F := D) hD).deriv
  have hvar : deriv (fun a ↦ extChartAt I x (F a s)) r = D (s, r) := hN.self_of_nhds
  have hslice : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (fun t : ℝ ↦ (r, t)) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hγ : MDifferentiableAt 𝓘(ℝ) I (F r) s :=
    (hF.comp s hslice.contMDiffAt).mdifferentiableAt (by norm_num)
  have hV := hF.differentiableAt_sectionCoord_curveVelocity_fst
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F r s))
  have hc := symmL_alongCurveInChartWithin cov (F r) V he hγ.mdifferentiableWithinAt
    hV.differentiableWithinAt (s := univ)
  rw [alongCurveWithin_univ, alongCurveInChartWithin_curveVelocity_fst cov
    (hF.of_le (by norm_num)) he, hN.deriv_eq, hvar, htimeD, htime] at hc
  simpa only [chartTimeCovariantDerivative_apply, squareTimeChartConnection_apply,
    (extChartAt I x).left_inv hx] using hc

private theorem symmL_chartCovariantDerivative_directionalVelocity
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source) (d : ℝ × ℝ) (b : ℝ) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ (F r s)
        (chartCovariantDerivative (g.squareTimeChartConnection T x) Q
          (fun p ↦ fderiv ℝ Q p d) d (s, r)) =
      (g.metric (T - s ^ 2)).leviCivitaConnection.acceleration
        (fun a ↦ F (r + (a - b) * d.2) (s + (a - b) * d.1)) b := by
  let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
  let σ := fun a : ℝ ↦ (s, r) + (a - b) • d
  let γ := fun a ↦ F (σ a).2 (σ a).1
  let U := fun p ↦ fderiv ℝ Q p d
  have hcenter : σ b = (s, r) := by simp [σ]
  have hσ (a : ℝ) : HasDerivAt σ d a := by
    simpa only [σ, id_eq, one_smul] using
      (((hasDerivAt_id a).sub_const b).smul_const d).const_add (s, r)
  have hswap : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (fun a ↦ ((σ a).2, (σ a).1)) :=
    contMDiff_iff_contDiff.mpr (by dsimp only [σ]; fun_prop)
  have hγ : ContMDiffAt 𝓘(ℝ) I 2 γ b :=
    hF.comp_of_eq hswap.contMDiffAt (by rw [hcenter])
  have hγb : γ b = F r s := by simp only [γ, hcenter]
  have hγx : γ b ∈ (extChartAt I x).source := hγb ▸ hx
  let : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hchart := cov.acceleration_eq_symmL_chart γ hγ hγx
  dsimp only at hchart
  have hQ := ContMDiffAt.contDiffAt_swappedChartVariation hF hx
  rw [← hcenter] at hQ
  obtain ⟨hfirst, hsecond⟩ := hQ.hasDerivAt_comp_and_fderiv_apply
    (Eventually.of_forall hσ) (hasDerivAt_const b d)
  have hpart : deriv (extChartAt I x ∘ γ) =ᶠ[𝓝 b] U ∘ σ := hfirst.mono fun _ ha ↦ ha.deriv
  rw [hpart.deriv_eq, hpart.self_of_nhds] at hchart
  simp only [Function.comp_def, U, hsecond.deriv, map_zero, add_zero] at hchart
  have hline : γ = fun a ↦ F (r + (a - b) * d.2) (s + (a - b) * d.1) := by
    funext a
    -- Read the two parameters of the affine line using the product scalar action.
    change F (r + (a - b) • d.2) (s + (a - b) • d.1) = _
    simp only [smul_eq_mul]
  rw [← hline]
  rw [hγb] at hchart
  simpa only [hcenter, Function.comp_apply, chartCovariantDerivative_apply,
    squareTimeChartConnection_apply, (extChartAt I x).left_inv hx, U] using hchart.symm

/-- The time acceleration in coordinates is the native acceleration of the time curve
with the Levi-Civita connection at this square-time slice. -/
theorem symmL_chartTimeCovariantDerivative_timeVelocity
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ (F r s)
        (chartTimeCovariantDerivative (g.squareTimeChartConnection T x) Q Vtime (s, r)) =
      ((g.metric (T - s ^ 2)).leviCivitaConnection).acceleration (F r) s := by
  have h := g.symmL_chartCovariantDerivative_directionalVelocity T hF hx (1, 0) s
  have hcurve : (fun a ↦ F (r + (a - s) * 0) (s + (a - s) * 1)) = F r := by
    funext a
    rw [mul_zero, add_zero, mul_one, ← add_sub_assoc, add_sub_cancel_left]
  rw [hcurve] at h
  simpa only [chartCovariantDerivative_apply, chartTimeCovariantDerivative_apply] using h

/-- The variation acceleration in coordinates is the native acceleration of the variation
parameter curve with the Levi-Civita connection at this square-time slice. -/
theorem symmL_chartVariationCovariantDerivative_variationVelocity
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ (F r s)
        (chartVariationCovariantDerivative (g.squareTimeChartConnection T x) Q D (s, r)) =
      ((g.metric (T - s ^ 2)).leviCivitaConnection).acceleration (fun a ↦ F a s) r := by
  have h := g.symmL_chartCovariantDerivative_directionalVelocity T hF hx (0, 1) r
  have hcurve : (fun a ↦ F (r + (a - r) * 1) (s + (a - r) * 0)) = (fun a ↦ F a s) := by
    funext a
    rw [mul_zero, add_zero, mul_one, ← add_sub_assoc, add_sub_cancel_left]
  rw [hcurve] at h
  simpa only [chartCovariantDerivative_apply, chartVariationCovariantDerivative_apply] using h

/-- The chart boundary term is the intrinsic variation acceleration pairing. -/
theorem chartMetric_variationAcceleration_eq_metric_acceleration
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source) :
    (g.metric (T - s ^ 2)).chartMetric x (Q (s, r)) (fderiv ℝ Q (s, r) (1, 0))
        (chartVariationCovariantDerivative (g.squareTimeChartConnection T x) Q D (s, r)) =
      g (T - s ^ 2, F r s) ((g.metric (T - s ^ 2)).leviCivitaConnection.acceleration
        (fun a ↦ F a s) r) (curveVelocity I (F r) s) := by
  let e := trivializationAt E (TangentSpace I) x
  have he : F r s ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hvel := ((hF.mdifferentiableAt (by norm_num)).symmL_swappedChartVariation_velocities hx).1
  have hacc := g.symmL_chartVariationCovariantDerivative_variationVelocity T hF hx
  rw [ContMDiffNondegenerateMetric.chartMetric_apply _ ((extChartAt I x).map_source hx)]
  rw [(extChartAt I x).left_inv hx, ← e.symmL_apply (R := ℝ) he,
    ← e.symmL_apply (R := ℝ) he, hvel, hacc, metric_apply]
  exact g.apply_comm _ _ _

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
