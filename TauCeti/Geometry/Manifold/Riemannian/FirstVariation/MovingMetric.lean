/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VariationField
public import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# First variation of an intrinsic action for a moving metric

For `A(γ) = ∫ (g_t(γ', γ') / 2 + U(t, γ)) dt`, integration by parts gives both endpoint
momenta and the interior pairing with the covariant acceleration, the metric time derivative,
and the spatial differential of the potential. Each covariant derivative uses the native
Levi-Civita connection of the metric frozen at that time.

The metric time derivative is specified by an actual `HasDerivAt` of its pairing with the
variation field and velocity. Joint `C¹` metric and potential regularity is required only
along the central path; the variation is `C²` along the compact parameter segment. Endpoints
are unrestricted and either orientation of the interval is allowed.

This intrinsic adapter reuses the native fixed-metric variation formulas and parametric
integration. When the terminal parameter moves, the terminal momentum pairs with the
actual terminal-point velocity and the parameter derivative multiplies potential minus
kinetic energy.

## Main declarations

* `TauCeti.Manifold.movingMetricAction`: kinetic action with a scalar potential.
* `ContMDiffAt.contDiffAt_movingMetricAction_density`: local regularity of the density.
* `TauCeti.Manifold.hasDerivAt_movingMetric_boundaryPairing`: the moving-metric product rule.
* `TauCeti.Manifold.continuousOn_movingMetricAction_eulerPairing`: continuity of the interior
  pairing, deduced from the density and boundary derivatives.
* `TauCeti.Manifold.hasDerivAt_movingMetricAction`: the first variation with both endpoints.
* `HasDerivAt.hasDerivAt_movingMetricAction_movingEndpoint_terminalVelocity`: the first
  variation with a moving terminal parameter and a supplied fixed-interval derivative.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ℝ → ℝ → M}

section C1

variable [IsManifold I 1 M]

variable (I) in
/-- The action of a path for a time-dependent Riemannian metric and scalar potential,
with kinetic energy normalized by `1 / 2`. -/
def movingMetricAction {n : ℕ∞ω} (g : ℝ → ContMDiffRiemannianMetric I n E
    (fun x : M ↦ TangentSpace I x)) (U : ℝ → M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (g t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t) / 2 + U t (γ t)

variable (I) in
/-- The defining integral of the moving-metric action. -/
@[simp] theorem movingMetricAction_def {n : ℕ∞ω}
    (g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (U : ℝ → M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    movingMetricAction I g U γ a b =
      ∫ t in a..b, (g t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t) / 2 +
        U t (γ t) := by
  rfl

variable (I) in
/-- Lowering the bundled regularity of the metrics leaves the moving-metric action unchanged. -/
@[simp high] theorem movingMetricAction_ofLE {m n : ℕ∞ω}
    (g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (h : m ≤ n) (U : ℝ → M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    movingMetricAction I (fun t ↦ (g t).ofLE h) U γ a b = movingMetricAction I g U γ a b := by
  simp only [movingMetricAction_def, ContMDiffRiemannianMetric.ofLE_inner]

/-- When the fixed-interval derivative is the two momentum pairings minus an interior term,
the moving-interval derivative pairs the central curve's momentum with the actual terminal
velocity. The endpoint-parameter derivative multiplies potential minus kinetic energy. -/
theorem _root_.HasDerivAt.hasDerivAt_movingMetricAction_movingEndpoint_terminalVelocity {n : ℕ∞ω}
    {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {U : ℝ → M → ℝ} {a b c' e : ℝ} {c : ℝ → ℝ}
    (hc : HasDerivAt c c' 0) (hc0 : c 0 = b)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, b))
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hbW : ((0 : ℝ), b) ∈ W)
    (hdensity : ContinuousOn (fun z : ℝ × ℝ ↦ (g z.2).inner (F z.1 z.2)
      (curveVelocity I (F z.1) z.2) (curveVelocity I (F z.1) z.2) / 2 + U z.2 (F z.1 z.2)) W)
    (hi : ∀ᶠ u in 𝓝 (0 : ℝ), IntervalIntegrable (fun t ↦ (g t).inner (F u t)
      (curveVelocity I (F u) t) (curveVelocity I (F u) t) / 2 + U t (F u t)) volume a b)
    (hd : HasDerivAt (fun u ↦ movingMetricAction I g U (F u) a b)
      ((g b).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g a).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) - e) 0) :
    let v := curveVelocity I (F 0) (c 0)
    let G := (g (c 0)).inner (F 0 (c 0))
    HasDerivAt (fun u ↦ movingMetricAction I g U (F u) a (c u))
      (G (curveVelocity I (fun u ↦ F u (c u)) 0) v -
        (g a).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) +
        c' * (U (c 0) (F 0 (c 0)) - G v v / 2) - e) 0 := by
  subst b
  simp only [movingMetricAction_def] at hd ⊢
  have h := hW.hasDerivAt_parametric_primitive_comp_of_hasDerivAt_integral
    hdensity hbW hi hc rfl hd
  refine h.congr_deriv ?_
  rw [hc.curveVelocity_movingEndpoint hF]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

end C1

variable [IsManifold I 2 M]

/-- The kinetic-plus-potential density is jointly `C¹` at a variation point. The family
of metrics has joint `C¹` regularity there, regardless of its bundled regularity index. -/
theorem _root_.ContMDiffAt.contDiffAt_movingMetricAction_density {n : ℕ∞ω}
    {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {u t : ℝ} {U : ℝ → M → ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, F u t))
    (hU : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M ↦ U p.1 p.2)
      (t, F u t)) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ (g z.2).inner (F z.1 z.2)
      (curveVelocity I (F z.1) z.2) (curveVelocity I (F z.1) z.2) / 2 + U z.2 (F z.1 z.2))
      (u, t) :=
  ((hF.contDiffAt_movingMetric_speed_sq (z := (u, t)) (c := F) (g := g)
    contDiffAt_snd contDiffAt_id hg).div_const 2).add
    ((hU.comp (u, t)
      (contDiff_snd.contMDiff.contMDiffAt.prodMk (hF.of_le (by norm_num)))).contDiffAt)

variable [FiniteDimensional ℝ E]
  {g : ℝ → ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
/-- The moving endpoint pairing is jointly C¹ in metric time and curve time. -/
private theorem contDiffAt_moving_boundary {t : ℝ}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ (g z.1).inner (F 0 z.2)
      (variationField I F z.2) (curveVelocity I (F 0) z.2)) (t, t) := by
  have hα : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (F 0) t :=
    hF.comp t (contDiff_prodMk_right (0 : ℝ)).contMDiff.contMDiffAt
  have hbase : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) 1
      (fun z : ℝ × ℝ ↦ (z.1, F 0 z.2)) (t, t) :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((hα.of_le (by norm_num)).comp (t, t) contDiff_snd.contMDiff.contMDiffAt)
  have hV : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F 0 z.2) (variationField I F z.2)) (t, t) :=
    (hF.contMDiffAt_variationField (m := 1) (by norm_num)).comp (t, t)
      contDiff_snd.contMDiff.contMDiffAt
  have hα' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F 0 z.2) (t, t) :=
    hα.comp (t, t) contDiff_snd.contMDiff.contMDiffAt
  have hv := hα'.contMDiffAt_curveVelocity_snd (f := fun _ r ↦ F 0 r) (m := 1)
    (by norm_num)
  have h := (hg.comp (t, t) hbase).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hV hv
  exact (contMDiffAt_totalSpace_iff.mp h).2.contDiffAt

omit [FiniteDimensional ℝ E] in
/-- At a fixed point of the central curve, the metric pairing of the variation field and
velocity is differentiable in metric time. -/
theorem differentiableAt_movingMetric_timePairing {t : ℝ}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    DifferentiableAt ℝ (fun r ↦ (g r).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)) t :=
  ((contDiffAt_moving_boundary hg hF).comp t (f := fun r : ℝ ↦ (r, t))
    (contDiff_prodMk_left t).contDiffAt).differentiableAt one_ne_zero

/-- The derivative of `g_t(V(t), γ'(t))` contains the metric time derivative and the two
native covariant product-rule terms, for the Levi-Civita connection of `g_t`. -/
theorem hasDerivAt_movingMetric_boundaryPairing {t h : ℝ}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (ht : HasDerivAt (fun r ↦ (g r).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)) h t) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun r ↦ (g r).inner (F 0 r) (variationField I F r)
      (curveVelocity I (F 0) r))
      (h + inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t)
        (curveVelocity I (F 0) t) + inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t)) t := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  let K : ℝ × ℝ → ℝ := fun z ↦ (g z.1).inner (F 0 z.2)
    (variationField I F z.2) (curveVelocity I (F 0) z.2)
  have hK : DifferentiableAt ℝ K (t, t) :=
    (contDiffAt_moving_boundary hg hF).differentiableAt one_ne_zero
  have htime : fderiv ℝ K (t, t) (1, 0) = h := by
    simpa only [timeFDeriv_apply] using (hasDerivAt_parameterCurve hK).unique ht
  have hfixed := hasDerivAt_inner_variationField_curveVelocity hF
  have hspace : fderiv ℝ K (t, t) (0, 1) =
      inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t)
        (curveVelocity I (F 0) t) + inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t) :=
    -- The abbreviation `K` selects the frozen spatial slice for the native chain rule.
    (show HasDerivAt (fun r ↦ K (t, r)) (fderiv ℝ K (t, t) (0, 1)) t by
      simpa only [spatialFDeriv_apply] using (hasFDerivAt_timeSlice hK).hasDerivAt).unique hfixed
  have hdiag := TauCeti.hasDerivAt_comp_prodMk hK (hasDerivAt_id t)
  simpa only [id_eq, timeFDeriv_apply, spatialFDeriv_apply, htime, hspace, add_assoc] using hdiag

/-- The transverse density derivative combines the frozen kinetic and potential terms. -/
private theorem action_density_derivative {t : ℝ} {U : ℝ → M → ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) (U t) (F 0 t)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    HasDerivAt (fun u ↦ (g t).inner (F u t) (curveVelocity I (F u) t)
      (curveVelocity I (F u) t) / 2 + U t (F u t))
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t)
        (curveVelocity I (F 0) t) + mvfderiv I (U t) (F 0 t) (variationField I F t)) 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u ↦ F u t) 0 :=
    (hF.comp 0 (contDiff_prodMk_left t).contMDiff.contMDiffAt).mdifferentiableAt two_ne_zero
  have hpot := hasDerivAt_comp_curve (γ := fun u ↦ F u t) (t := 0) hU
    (hasMFDerivAt_curveVelocity hcurve)
  have hspeed := (g t).hasDerivAt_inner_curveVelocity_self le_rfl hF
  have h := (hspeed.div_const 2).add hpot
  apply h.congr_deriv
  rw [variationField_def]
  ring

/-- The pointwise integration-by-parts identity and its required regularity. -/
private theorem movingMetricAction_pointwise {a b : ℝ} {U : ℝ → M → ℝ} {h : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hg : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hU : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M ↦ U p.1 p.2)
        (t, F 0 t))
    (ht : ∀ t ∈ uIcc a b, HasDerivAt (fun r ↦ (g r).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)) (h t) t) :
    let G : ℝ × ℝ → ℝ := fun z ↦ (g z.2).inner (F z.1 z.2)
      (curveVelocity I (F z.1) z.2) (curveVelocity I (F z.1) z.2) / 2 + U z.2 (F z.1 z.2)
    let K : ℝ → ℝ := fun t ↦ (g t).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)
    let R : ℝ → ℝ := fun t ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
      inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t) +
        h t - mvfderiv I (U t) (F 0 t) (variationField I F t)
    (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 G (0, t)) ∧
      (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 K t) ∧
      (∀ t ∈ uIcc a b, fderiv ℝ G (0, t) (1, 0) = deriv K t - R t) ∧
      ContinuousOn (deriv K) (uIcc a b) ∧ ContinuousOn R (uIcc a b) := by
  let G : ℝ × ℝ → ℝ := fun z ↦ (g z.2).inner (F z.1 z.2)
    (curveVelocity I (F z.1) z.2) (curveVelocity I (F z.1) z.2) / 2 + U z.2 (F z.1 z.2)
  let K : ℝ → ℝ := fun t ↦ (g t).inner (F 0 t) (variationField I F t)
    (curveVelocity I (F 0) t)
  let R : ℝ → ℝ := fun t ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t) +
      h t - mvfderiv I (U t) (F 0 t) (variationField I F t)
  have hG : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 G (0, t) :=
    fun t ht' ↦ (hF t ht').contDiffAt_movingMetricAction_density (hg t ht') (hU t ht')
  have hK : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 K t := by
    intro t ht'
    exact (contDiffAt_moving_boundary (hg t ht') (hF t ht')).comp
      (f := fun r : ℝ ↦ (r, r)) t (contDiffAt_id.prodMk contDiffAt_id)
  have hid : ∀ t ∈ uIcc a b, fderiv ℝ G (0, t) (1, 0) = deriv K t - R t := by
    intro t ht'
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    have hsp : MDifferentiableAt I 𝓘(ℝ, ℝ) (U t) (F 0 t) :=
      ((hU t ht').comp (F 0 t) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        one_ne_zero
    have hraw := (hasDerivAt_parameterCurve ((hG t ht').differentiableAt one_ne_zero)).unique
      (action_density_derivative (hF t ht') hsp)
    have hboundary :=
      (hasDerivAt_movingMetric_boundaryPairing (hg t ht') (hF t ht') (ht t ht')).deriv
    -- Only the local abbreviation hides the moving boundary pairing from the derivative.
    change deriv K t = _ at hboundary
    simp only [timeFDeriv_apply] at hraw
    dsimp only [R]
    rw [hraw, hboundary]
    ring
  have hraw : ContinuousOn (fun t ↦ fderiv ℝ G (0, t) (1, 0)) (uIcc a b) := fun t ht' ↦
    (((hG t ht').fderiv_right (m := 0) le_rfl).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
      |>.continuousWithinAt
  have hboundary : ContinuousOn (deriv K) (uIcc a b) := fun t ht' ↦
    ((hK t ht').derivWithin (m := 0) le_rfl).continuousAt.continuousWithinAt
  refine ⟨hG, hK, hid, hboundary, (hboundary.sub hraw).congr fun t ht' ↦ ?_⟩
  dsimp only [Pi.sub_apply]
  rw [hid t ht']
  ring

/-- The interior pairing in the moving-metric first variation is continuous along a compact
central slice. Its continuity follows from the kinetic-density and boundary-pairing derivatives,
without a separate regularity hypothesis on the family of Levi-Civita connections. -/
theorem continuousOn_movingMetricAction_eulerPairing {a b : ℝ} {U : ℝ → M → ℝ} {h : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hg : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hU : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M ↦ U p.1 p.2)
        (t, F 0 t))
    (ht : ∀ t ∈ uIcc a b, HasDerivAt (fun r ↦ (g r).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)) (h t) t) :
    ContinuousOn (fun t ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
      inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t) +
        h t - mvfderiv I (U t) (F 0 t) (variationField I F t)) (uIcc a b) := by
  obtain ⟨-, -, -, -, hR⟩ := movingMetricAction_pointwise hF hg hU ht
  exact hR

/-- First variation of the moving-metric action: terminal momentum minus initial momentum,
minus the integral of the acceleration, metric time derivative, and negative potential differential.
No endpoint is required to be fixed. -/
theorem hasDerivAt_movingMetricAction {a b : ℝ} {U : ℝ → M → ℝ} {h : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hg : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (t, F 0 t))
    (hU : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M ↦ U p.1 p.2)
        (t, F 0 t))
    (ht : ∀ t ∈ uIcc a b, HasDerivAt (fun r ↦ (g r).inner (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t)) (h t) t) :
    HasDerivAt (fun u ↦ movingMetricAction I g U (F u) a b)
      ((g b).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g a).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ t in a..b,
          letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
          inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t) +
            h t - mvfderiv I (U t) (F 0 t) (variationField I F t)) 0 := by
  let G : ℝ × ℝ → ℝ := fun z ↦ (g z.2).inner (F z.1 z.2)
    (curveVelocity I (F z.1) z.2) (curveVelocity I (F z.1) z.2) / 2 + U z.2 (F z.1 z.2)
  let K : ℝ → ℝ := fun t ↦ (g t).inner (F 0 t) (variationField I F t)
    (curveVelocity I (F 0) t)
  let R : ℝ → ℝ := fun t ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t) +
      h t - mvfderiv I (U t) (F 0 t) (variationField I F t)
  obtain ⟨hG, hK, hid, hderivCont, hRCont⟩ := movingMetricAction_pointwise hF hg hU ht
  have hD := TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt hG
    (r := fun t ↦ fderiv ℝ G (0, t) (1, 0)) (fun t ht' ↦ by
      simpa only [timeFDeriv_apply] using
        hasDerivAt_parameterCurve ((hG t ht').differentiableAt one_ne_zero))
  have hFTC : ∫ t in a..b, deriv K t = K b - K a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht' ↦ ((hK t ht').differentiableAt one_ne_zero).hasDerivAt)
      hderivCont.intervalIntegrable
  refine hD.congr_deriv ?_
  calc
    (∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) = ∫ t in a..b, deriv K t - R t :=
      intervalIntegral.integral_congr hid
    _ = (∫ t in a..b, deriv K t) - ∫ t in a..b, R t :=
      intervalIntegral.integral_sub hderivCont.intervalIntegrable hRCont.intervalIntegrable
    _ = _ := by rw [hFTC]

end TauCeti.Manifold
