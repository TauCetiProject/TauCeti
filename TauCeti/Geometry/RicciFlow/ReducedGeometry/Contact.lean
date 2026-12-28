/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.SecondVariation
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.LocalExtr.Touching
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Density
import TauCeti.Geometry.RicciFlow.ReducedAction.MovingEndpoint
import TauCeti.Geometry.RicciFlow.ReducedAction.Stationarity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.EndpointVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Topology.Order.LocalExtr

/-!
# Variations at lower contacts of reduced distance

Along moving endpoints and times, a differentiable lower test has the same derivative as
the normalized action of an admissible competitor family through the minimizing path.
The spatial and time formulas give the Hamilton–Jacobi equation at the contact. For a
variation in one chart, the coordinate second variation bounds the test's second derivative.

## References

* Morgan–Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T b : ℝ} {p : M} {γ : ℝ → M}

section FirstVariation

variable [I.Boundaryless] {σ : ℝ → M} {c B : ℝ → ℝ} {c' d : ℝ}
  (hb : 0 < b) (hS : Icc (T - b ^ 2) T ⊆ interior S)
  (hflow : IsRicciFlowOn g S)
  (hγ : ∀ t ∈ Icc 0 b, ContMDiffAt 𝓘(ℝ) I 2 γ t) (hγ₀ : γ 0 = p)
  (hmin : reducedDistance I g S T p (γ b) (b ^ 2) =
    ((regularizedReducedAction I g T γ 0 b / (2 * b) : ℝ) : EReal))

include hb hS hflow in
private theorem flowAt_squareTime {t : ℝ} (ht : t ∈ uIcc 0 b) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        z.2 ((g z.1).inner z.2)) (T - t ^ 2, x) ∧
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (T - t ^ 2, x) ∧
    IsRicciFlowAt g (T - t ^ 2) := by
  have hs := hS (Real.mapsTo_sub_sq_Icc hb.le (uIcc_of_le hb.le ▸ ht))
  have hn := mem_interior_iff_mem_nhds.mp hs
  exact ⟨(hflow.isSmoothMetricFamilyOn.contMDiffAt hn x).of_le (by simp),
    (hflow.isSmoothMetricFamilyOn.contMDiffAt_scalarCurvature hn x).of_le (by simp),
    hflow.isRicciFlowAt hs⟩

include hb hS hflow hγ hγ₀ hmin in
/-- A `C²` curve attaining a finite reduced distance satisfies the Euler equation on the
interior of its square-time interval when the physical slab lies inside the flow domain. -/
theorem regularizedReducedEulerCovector_eq_zero_of_reducedDistance_eq :
    ∀ t ∈ uIoo 0 b, regularizedReducedEulerCovector I g T γ t = 0 := by
  refine regularizedReducedEulerCovector_eq_zero_of_minimizing (n := 2)
    (fun t ht ↦ (flowAt_squareTime hb hS hflow ht (γ t)).1)
    (fun t ht ↦ (flowAt_squareTime hb hS hflow ht (γ t)).2.1)
    (fun t ht v ↦ ?_) (by simp) (fun t ht ↦ hγ t (uIcc_of_le hb.le ▸ ht)) ?_
  · have h := (flowAt_squareTime hb hS hflow ht (γ t)).2.2.hasDerivAt
      (γ t) v (curveVelocity I γ t)
    simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using h
  · intro α hα hleft hright
    apply regularizedReducedAction_le_of_reducedDistance_eq hmin
    rw [← hγ₀, ← hleft, ← hright]
    exact isReducedActionPath_of_contMDiffAt hb.le hS
      (fun t ht ↦ (hα t (uIcc_of_le hb.le ▸ ht)).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
      (hflow.isSmoothMetricFamilyOn.isContinuousMetricFamilyOn.mono interior_subset)
      hflow.isSmoothMetricFamilyOn.continuousOn_scalarCurvature_interior

include hb hS hflow hγ hγ₀ hmin in
/-- Differentiate a lower contact along a moving endpoint and a moving backward time.
The smooth path `γ` attains reduced distance at the central point. The derivative pairs its
terminal momentum with the endpoint velocity and includes the signed square-time term. -/
theorem hasDerivAt_of_reducedDistance_lowerContact
    (hσ : ContMDiffAt 𝓘(ℝ) I 2 σ 0) (hσ₀ : γ b = σ 0)
    (hc : ContDiffAt ℝ 2 c 0) (hc₀ : c 0 = b) (hc' : HasDerivAt c c' 0)
    (hB : HasDerivAt B d 0) (hvalue : (B 0 : EReal) = reducedDistance I g S T p (γ b) (b ^ 2))
    (hlow : ∀ᶠ u in 𝓝 (0 : ℝ), (B u : EReal) ≤ reducedDistance I g S T p (σ u) (c u ^ 2)) :
    let v := curveVelocity I γ b
    let G := (g (T - b ^ 2)).inner (γ b)
    HasDerivAt B (G (tangentSpaceCast I (σ 0) (γ b) (curveVelocity I σ 0)) v / (2 * b) +
      (c' / b) * (b ^ 2 * (g (T - b ^ 2)).scalarCurvature (γ b) - G v v / 4 - B 0)) 0 := by
  obtain ⟨F, hF₀, hFleft, hFright, hF, hslices⟩ :=
    exists_contMDiffAt_movingEndpointVariation (n := 2) (a := 0) hb.ne hc hc₀ hσ hσ₀
      (fun t ht ↦ hγ t (uIcc_of_le hb.le ▸ ht))
  have hEuler := regularizedReducedEulerCovector_eq_zero_of_reducedDistance_eq hb hS
    hflow hγ hγ₀ hmin
  have hA :=
    hasDerivAt_regularizedReducedAction_movingEndpoint_of_regularizedReducedEulerCovector_eq_zero
      (fun t ht ↦ hF t (uIcc_of_le hb.le ▸ ht))
      (fun t ht ↦ (flowAt_squareTime hb hS hflow ht (F 0 t)).1)
      (fun t ht ↦ (flowAt_squareTime hb hS hflow ht (F 0 t)).2.1)
      hc' hc₀ (fun t ht ↦ by
        simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
          (flowAt_squareTime hb hS hflow ht (F 0 t)).2.2.hasDerivAt _ _ _)
      (hF₀.symm ▸ hEuler)
  have hzero : variationField I F 0 = 0 :=
    variationField_eq_zero (.of_forall fun u ↦ (hFleft u).trans (hFleft 0).symm)
  have hEnd : (fun u ↦ F u (c u)) =ᶠ[𝓝 (0 : ℝ)] σ := hFright
  have hzeroTerm : (g (T - (0 : ℝ) ^ 2)).inner (F 0 0) (variationField I F 0)
      (curveVelocity I (F 0) 0) = 0 := by rw [hzero]; simp
  dsimp only at hA ⊢
  rw [hzeroTerm, sub_zero] at hA
  have hVel : curveVelocity I (fun u ↦ F u (c u)) 0 =
      tangentSpaceCast I (σ 0) (γ b) (curveVelocity I σ 0) := by
    rw [hEnd.curveVelocity_eq]
    exact (eq_of_heq (heq_tangentSpaceCast hσ₀.symm (curveVelocity I σ 0))).symm
  have hden : HasDerivAt (fun u ↦ 2 * c u) (2 * c') 0 := hc'.const_mul 2
  have hnormalized := hA.div hden (by rw [hc₀]; positivity)
  have hvalue' : B 0 = regularizedReducedAction I g T γ 0 b / (2 * b) := by
    rw [hmin, EReal.coe_eq_coe_iff] at hvalue
    exact hvalue
  have hlower : ∀ᶠ u in 𝓝 (0 : ℝ),
      B u ≤ regularizedReducedAction I g T (F u) 0 (c u) / (2 * c u) := by
    have hleftTime := isOpen_interior.mem_nhds (hS (left_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))))
    filter_upwards [hlow, eventually_reducedDistance_le_regularizedReducedAction_div hb hleftTime
      hS interior_subset (hc₀ ▸ hc.continuousAt.tendsto)
      (hflow.isSmoothMetricFamilyOn.isContinuousMetricFamilyOn.mono interior_subset)
      hflow.isSmoothMetricFamilyOn.continuousOn_scalarCurvature_interior
      (.of_forall fun u ↦ (hFleft u).trans hγ₀) hFright
      ((hslices 1 (by norm_num)).mono fun u hu t ht ↦ hu t (Icc_subset_uIcc ht))] with u hu hpath
    exact EReal.coe_le_coe_iff.mp (hu.trans hpath)
  have hcenter : B 0 = regularizedReducedAction I g T (F 0) 0 (c 0) / (2 * c 0) := by
    rw [hF₀, hc₀, hvalue']
  have heq := hB.hasFDerivAt.eq_of_eventuallyLE hnormalized.hasFDerivAt hlower hcenter
  refine (hB.hasFDerivAt.congr_fderiv heq).hasDerivAt.congr_deriv ?_
  subst b γ
  simp only [ContinuousLinearMap.toSpanSingleton_apply_one, hVel, hvalue']
  field_simp [hb.ne']
  ring

include hb hS hflow hγ hγ₀ hmin in
private theorem mvfderiv_space_of_reducedDistance_lowerContact {L : M × ℝ → ℝ}
    (hL : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) L (γ b, b ^ 2))
    (hvalue : (L (γ b, b ^ 2) : EReal) = reducedDistance I g S T p (γ b) (b ^ 2))
    (hlow : ∀ᶠ z in 𝓝 (γ b, b ^ 2), (L z : EReal) ≤ reducedDistance I g S T p z.1 z.2) :
    ∀ w : TangentSpace I (γ b), mvfderiv I (fun x ↦ L (x, b ^ 2)) (γ b) w =
      (g (T - b ^ 2)).inner (γ b) w (curveVelocity I γ b) / (2 * b) := by
  intro w
  obtain ⟨σ, hσ₀, hσ, hvel⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) (γ b)
    (BoundarylessManifold.isInteriorPoint (I := I)) w 0
  have hspace : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ L (x, b ^ 2)) (σ 0) := by
    rw [hσ₀]
    exact hL.comp (γ b) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hd := hasDerivAt_comp_curve hspace (hasMFDerivAt_curveVelocity
    (hσ.mdifferentiableAt (by norm_num)))
  have hf : ContinuousAt (fun u ↦ (σ u, b ^ 2)) 0 :=
    hσ.continuousAt.prodMk continuousAt_const
  have hcontact : ∀ᶠ u in 𝓝 (0 : ℝ), (L (σ u, b ^ 2) : EReal) ≤
      reducedDistance I g S T p (σ u) (b ^ 2) := hf.eventually (by simpa only [hσ₀] using hlow)
  have h := hasDerivAt_of_reducedDistance_lowerContact hb hS hflow hγ hγ₀ hmin
    hσ hσ₀.symm contDiffAt_const rfl (hasDerivAt_const 0 b) hd
    (by simpa only [Function.comp_apply, hσ₀] using hvalue) hcontact
  have hv : tangentSpaceCast I (σ 0) (γ b) (curveVelocity I σ 0) = w :=
    (eq_of_heq (heq_tangentSpaceCast hσ₀ (curveVelocity I σ 0))).trans hvel
  rw [← apply_eq_of_tangentSpaceCast (fun x v ↦ mvfderiv I (fun y ↦ L (y, b ^ 2)) x v) hσ₀ hv]
  simpa only [hv, zero_div, zero_mul, add_zero] using hd.unique h

include hb hS hflow hγ hγ₀ hmin in
private theorem hasDerivAt_time_of_reducedDistance_lowerContact {L : M × ℝ → ℝ}
    (hL : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) L (γ b, b ^ 2))
    (hvalue : (L (γ b, b ^ 2) : EReal) = reducedDistance I g S T p (γ b) (b ^ 2))
    (hlow : ∀ᶠ z in 𝓝 (γ b, b ^ 2), (L z : EReal) ≤ reducedDistance I g S T p z.1 z.2) :
    HasDerivAt (fun t ↦ L (γ b, t))
      ((g (T - b ^ 2)).scalarCurvature (γ b) / 2 -
        (g (T - b ^ 2)).inner (γ b) (curveVelocity I γ b) (curveVelocity I γ b) / (8 * b ^ 2) -
        L (γ b, b ^ 2) / (2 * b ^ 2)) (b ^ 2) := by
  let c : ℝ → ℝ := fun u ↦ Real.sqrt (b ^ 2 + u)
  have hcen : c 0 = b := by simp [c, Real.sqrt_sq hb.le]
  have hcb : 0 < b ^ 2 := pow_pos hb 2
  have hcd : HasDerivAt c (1 / (2 * b)) 0 := by
    have hd : HasDerivAt c (1 / (2 * Real.sqrt (b ^ 2 + 0))) 0 :=
      ((hasDerivAt_id' 0).const_add (b ^ 2)).sqrt (by simpa using hcb.ne')
    simpa only [add_zero, Real.sqrt_sq hb.le] using hd
  have hc : ContDiffAt ℝ 2 c 0 :=
    (contDiffAt_const.add contDiffAt_id).sqrt (by simpa using hcb.ne')
  have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun u ↦ L (γ b, b ^ 2 + u)) 0 := by
    have hpair : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u ↦ (γ b, b ^ 2 + u)) 0 :=
      mdifferentiableAt_const.prodMk
        ((hasDerivAt_id' 0).const_add (b ^ 2)).differentiableAt.mdifferentiableAt
    have hL' : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) L (γ b, b ^ 2 + 0) := by
      simpa only [add_zero] using hL
    exact hL'.comp 0 hpair
  have hcontact : ∀ᶠ u in 𝓝 (0 : ℝ), (L (γ b, b ^ 2 + u) : EReal) ≤
      reducedDistance I g S T p (γ b) (c u ^ 2) := by
    have hp : ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ b ^ 2 + u :=
      (continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id)
        (show 0 < b ^ 2 + (0 : ℝ) by simpa only [add_zero] using hcb)).mono fun _ h ↦ h.le
    have hpair : ContinuousAt (fun u ↦ (γ b, b ^ 2 + u)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
    filter_upwards [hpair.eventually (by simpa only [add_zero] using hlow), hp] with u hu hpu
    simpa only [c, Real.sq_sqrt hpu] using hu
  have hd := hasDerivAt_of_reducedDistance_lowerContact hb hS hflow hγ hγ₀ hmin
    (σ := fun _ ↦ γ b) contMDiffAt_const rfl hc hcen hcd
    hf.differentiableAt.hasDerivAt (by simpa using hvalue) hcontact
  have hshift := HasDerivAt.comp_sub_const (b ^ 2) (b ^ 2) ((sub_self (b ^ 2)).symm ▸ hd)
  simp only [curveVelocity_const, map_zero, zero_apply, zero_div, zero_add,
    add_comm (b ^ 2), sub_add_cancel] at hshift
  refine hshift.congr_deriv ?_
  field_simp [hb.ne']
  ring

include hb hS hflow hγ hγ₀ hmin in
/-- The spatial derivative and fixed-space backward-time derivative at a differentiable lower
contact of reduced distance. The spatial covector is the scaled terminal momentum of the
same minimizer that appears in the time derivative. -/
theorem mvfderiv_and_hasDerivAt_of_reducedDistance_lowerContact {L : M × ℝ → ℝ}
    (hL : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) L (γ b, b ^ 2))
    (hvalue : (L (γ b, b ^ 2) : EReal) = reducedDistance I g S T p (γ b) (b ^ 2))
    (hlow : ∀ᶠ z in 𝓝 (γ b, b ^ 2), (L z : EReal) ≤ reducedDistance I g S T p z.1 z.2) :
    let v := curveVelocity I γ b
    let G := (g (T - b ^ 2)).inner (γ b)
    (∀ w : TangentSpace I (γ b), mvfderiv I (fun x ↦ L (x, b ^ 2)) (γ b) w = G w v / (2 * b)) ∧
      HasDerivAt (fun t ↦ L (γ b, t))
        ((g (T - b ^ 2)).scalarCurvature (γ b) / 2 - G v v / (8 * b ^ 2) -
          L (γ b, b ^ 2) / (2 * b ^ 2)) (b ^ 2) :=
  ⟨mvfderiv_space_of_reducedDistance_lowerContact hb hS hflow hγ hγ₀ hmin hL hvalue hlow,
    hasDerivAt_time_of_reducedDistance_lowerContact hb hS hflow hγ hγ₀ hmin hL hvalue hlow⟩

include hb hS hflow hγ hγ₀ hmin in
/-- At a differentiable lower contact with reduced distance, the test satisfies the
Hamilton–Jacobi equation for the metric at the contact's physical time. -/
theorem hamiltonJacobi_of_reducedDistance_lowerContact {L : M × ℝ → ℝ}
    (hL : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) L (γ b, b ^ 2))
    (hvalue : (L (γ b, b ^ 2) : EReal) = reducedDistance I g S T p (γ b) (b ^ 2))
    (hlow : ∀ᶠ z in 𝓝 (γ b, b ^ 2), (L z : EReal) ≤ reducedDistance I g S T p z.1 z.2) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - b ^ 2)).toRiemannianMetric⟩
    2 * deriv (fun t ↦ L (γ b, t)) (b ^ 2) + ‖mgradient I (fun x ↦ L (x, b ^ 2)) (γ b)‖ ^ 2 =
      (g (T - b ^ 2)).scalarCurvature (γ b) - L (γ b, b ^ 2) / b ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - b ^ 2)).toRiemannianMetric⟩
  obtain ⟨hspace, htime⟩ := mvfderiv_and_hasDerivAt_of_reducedDistance_lowerContact
    hb hS hflow hγ hγ₀ hmin hL hvalue hlow
  let v := curveVelocity I γ b
  have hgrad : mgradient I (fun x ↦ L (x, b ^ 2)) (γ b) = (1 / (2 * b)) • v := by
    symm
    apply eq_mgradient_iff.mpr
    intro w
    rw [real_inner_smul_left, real_inner_comm w v, hspace, (g (T - b ^ 2)).inner_eq,
      one_div, div_eq_inv_mul]
  have hnorm : ‖(1 / (2 * b)) • v‖ ^ 2 =
      (g (T - b ^ 2)).inner (γ b) v v / (4 * b ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, (g (T - b ^ 2)).norm_sq]
    field_simp [hb.ne']
    ring
  rw [htime.deriv, hgrad, hnorm]
  ring

end FirstVariation

section SecondVariation

variable {L : ℝ → ℝ} {F : ℝ × ℝ → M} {w : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}

/-- At a lower contact along the endpoints of a chart variation, the test function's second
derivative is bounded by the normalized second variation of the actual reduced action. For a
constant lower test this is the nonnegativity of second variation at a fixed-endpoint minimum. -/
theorem deriv_deriv_le_integral_quadraticSecondVariationDensity_of_reducedDistance_lowerContact
    (x : M) (hb : 0 < b) (hslab : Icc (T - b ^ 2) T ⊆ S)
    (hU : IsOpen U) (hsub : {(0 : ℝ)} ×ˢ uIcc 0 b ⊆ U)
    (hslices : ∀ᶠ u in 𝓝 (0 : ℝ), ContinuousOn (fun t ↦ F (u, t)) (Icc 0 b) ∧
      ContMDiffOn 𝓘(ℝ) I 1 (fun t ↦ F (u, t)) (Ioo 0 b))
    (hchart : MapsTo F U (extChartAt I x).source)
    (hG : ContDiffOn ℝ 2 (fun z ↦ squareTimeChartMetric g T x (z.2, extChartAt I x (F z))) U)
    (hV : ContDiffOn ℝ 2 (fun z ↦ 2 * z.2 ^ 2 *
      squareTimeChartScalar g T x (z.2, extChartAt I x (F z))) U)
    (hw : ContDiffOn ℝ 2 w U)
    (hvel : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ᵐ t ∂volume.restrict (Icc 0 b),
      (trivializationAt E (TangentSpace I) x).symm (F (u, t)) (w (u, t)) =
        curveVelocity I (fun t ↦ F (u, t)) t)
    (hstart : ∀ᶠ u in 𝓝 (0 : ℝ), F (u, 0) = p)
    (hL : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ L u)
    (hL₂ : DifferentiableAt ℝ (deriv L) 0)
    (hvalue : L 0 = regularizedReducedAction I g T (fun t ↦ F (0, t)) 0 b / (2 * b))
    (hlow : ∀ᶠ u in 𝓝 (0 : ℝ), (L u : EReal) ≤ reducedDistance I g S T p (F (u, b)) (b ^ 2)) :
    deriv (deriv L) 0 ≤ (∫ t in 0..b, quadraticSecondVariationDensity
      (fun s ↦ squareTimeChartMetric g T x (t, extChartAt I x (F (s, t))))
      (fun s ↦ w (s, t)) (fun s ↦ 2 * t ^ 2 *
        squareTimeChartScalar g T x (t, extChartAt I x (F (s, t)))) 0) /
          (2 * b) := by
  let A (u : ℝ) := regularizedReducedAction I g T (fun t ↦ F (u, t)) 0 b
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hnear := eventually_differentiableAt_regularizedReducedAction_chart
    x hb.le hU hsub hchart (hG.of_le h12) (hV.of_le h12) (hw.of_le h12) hvel
  have hAc : ContinuousAt A 0 := hnear.self_of_nhds.continuousAt
  have hmin : IsLocalMin (fun u ↦ A u / (2 * b) - L u) 0 := by
    refine TauCeti.isLocalMin_sub_of_eventuallyLE hvalue ?_
    have hnearU : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ uIcc 0 b, (u, t) ∈ U :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
        hU.mem_nhds (hsub ⟨mem_singleton 0, ht⟩)
    filter_upwards [hlow, hstart, hslices, hnearU, hvel] with u hu hs hFu hUu hvu
    have hmem (t : ℝ) (ht : t ∈ Icc 0 b) : (u, t) ∈ U := hUu t (uIcc_of_le hb.le ▸ ht)
    let D (z : ℝ × ℝ) :=
      regularizedReducedActionChartDensity g T x (z.2, extChartAt I x (F z), w z)
    have hD : ContinuousOn D U := by
      simpa only [D, regularizedReducedActionChartDensity_def] using
        ((((hG.clm_apply hw).clm_apply hw).div_const (2 : ℝ)).add hV).continuousOn
    have hslice : ContinuousOn (fun t : ℝ ↦ D (u, t)) (uIcc 0 b) :=
      hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ hUu t ht)
    have hd : IntervalIntegrable (fun t ↦ D (u, t)) volume 0 b := hslice.intervalIntegrable
    have hp : IsReducedActionPath I g T b p (F (u, b)) (fun t ↦ F (u, t)) := by
      refine ⟨hb.le, hs, rfl, hFu.1, hFu.2, ?_⟩
      exact intervalIntegrable_regularizedReducedActionDensity_of_chart_density (g := g) (T := T)
        hb.le x (fun t ht ↦ hchart (hmem t ht)) hvu hd
    simpa only [EReal.coe_le_coe_iff, A] using hu.trans (hp.reducedDistance_sq_le hb hslab)
  have h₂ := hasDerivAt_deriv_regularizedReducedAction_chart g hb.le x hU hsub hchart hw hG hV hvel
  have hd := TauCeti.deriv_deriv_eq_of_hasDerivAt
    (φ := fun u ↦ A u / (2 * b) - L u) (φ' := fun u ↦ deriv A u / (2 * b) - deriv L u)
    (by
      filter_upwards [hnear, hL] with u hu hLu
      exact (hu.hasDerivAt.div_const (2 * b)).sub hLu.hasDerivAt)
    ((h₂.div_const (2 * b)).sub hL₂.hasDerivAt)
  have hn := deriv_deriv_nonneg_of_isLocalMin (g := fun u ↦ A u / (2 * b) - L u)
    ((hAc.div_const _).sub hL.self_of_nhds.continuousAt) hmin
  rw [hd] at hn
  exact sub_nonneg.mp hn

end SecondVariation

end TauCeti.Manifold
