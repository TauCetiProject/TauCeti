/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Intrinsic.IndexDensity
public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.VariationGeometry
public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Density
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.ReducedAction.SecondVariation
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Geometry.Manifold.MFDeriv.Variation
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Local
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrinsic second variation of the regularized reduced action

The positive slice metric supplies both the action and its Levi-Civita connection.
The formulas combine the comparison in `Chart.Intrinsic.IndexDensity` with the
variation acceleration pairing. The integrated formula keeps both endpoint terms,
including for a reversed interval; the pairing vanishes at locally fixed endpoints.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (hg : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)))

variable {N : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ}
  (hN : ∀ t, N.metric t = (g t).toNondegenerateMetric)

variable [T2Space M]

include hg in
omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem contDiffOn_squareTimeChartMetric_univ (T : ℝ) (x : M) :
    ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) (univ ×ˢ (extChartAt I x).target) :=
  contDiffOn_squareTimeChartMetric (isSmoothMetricFamilyOn_iff.mpr hg.contMDiffOn)
    (mapsTo_univ _ _) x

include hg in
private theorem contDiffOn_weightedSquareTimeChartScalar [I.Boundaryless] (T : ℝ) (x : M) :
    ContDiffOn ℝ 2 (fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z)
      (univ ×ˢ (extChartAt I x).target) := by
  have hweight : ContDiff ℝ 2 (fun z : ℝ × E ↦ 2 * z.1 ^ 2) := by fun_prop
  exact hweight.contDiffOn.mul ((contDiffOn_squareTimeChartScalar
    (isSmoothMetricFamilyOn_iff.mpr hg.contMDiffOn) (T := T) isOpen_univ
    (mapsTo_univ _ _) x).of_le (by simp))

include hg hN in
private theorem chartResidual_eq_regularizedReducedMetricEulerPairing [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s T : ℝ} {x : M}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hx : F r s ∈ (extChartAt I x).source)
    (hP : DifferentiableAt ℝ (fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z)
      (s, extChartAt I x (F r s))) (A : E) :
    let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
    let u := fun p : ℝ × ℝ ↦ fderiv ℝ q p (1, 0)
    let k := q (s, r)
    let G := squareTimeChartMetric g T x
    let P := fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z
    let e := trivializationAt E (TangentSpace I) x
    G (s, k) (chartTimeCovariantDerivative (N.squareTimeChartConnection T x) q u (s, r)) A +
        timeFDeriv G s k (u (s, r)) A - fderiv ℝ P (s, k) (0, A) =
      regularizedReducedMetricEulerPairing I g T (F r) s (e.symmL ℝ (F r s) A) := by
  let e := trivializationAt E (TangentSpace I) x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
  have hvel := ((hF.mdifferentiableAt (by norm_num)).symmL_swappedChartVariation_velocities hx).1
  have hacc := (N.symmL_chartTimeCovariantDerivative_timeVelocity T hF hx).trans
    (N.acceleration_eq_leviCivitaConnection_of_apply_eq_inner
      (N.metric (T - s ^ 2)).isLeviCivitaConnection_leviCivitaConnection
      (N.apply_eq_inner_of_metric_eq (hN (T - s ^ 2))) (F r) s)
  have hcomm (t : ℝ) (u v : TangentSpace I (F r s)) :
      (g t).inner (F r s) u v = (g t).inner (F r s) v u :=
    (g t).symm (F r s) u v
  have hz : (s, extChartAt I x (F r s)) ∈ univ ×ˢ (extChartAt I x).target :=
    ⟨mem_univ _, (extChartAt I x).map_source hx⟩
  have hG := ((contDiffOn_squareTimeChartMetric_univ g hg T x _ hz).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds hz)).differentiableAt (by simp)
  dsimp only
  rw [squareTimeChartMetric_pair g T s hx, timeFDeriv_squareTimeChartMetric_pair g T s hx hG,
    fderiv_squareTimeChartPotential_pair g T s hx A hP, regularizedReducedMetricEulerPairing_apply]
  dsimp only
  rw [hacc, hvel, hcomm (T - s ^ 2) (acceleration (leviCivitaConnection I M) (F r) s)]
  have ht := funext fun t : ℝ ↦ hcomm (T - t ^ 2) (curveVelocity I (F r) s) (e.symmL ℝ (F r s) A)
  rw [ht]

include hg hN in
private theorem hasDerivAt_deriv_regularizedReducedActionDensity_chart [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s T : ℝ} {x : M} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hrs : (r, s) ∈ V)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) V)
    (hx : MapsTo (fun p : ℝ × ℝ ↦ F p.1 p.2) V (extChartAt I x).source)
    (hP : ContDiffOn ℝ 2 (fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z)
      (univ ×ˢ (extChartAt I x).target)) :
    let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
    let Γ := N.squareTimeChartConnection T x
    let G := fun z : ℝ × E ↦ (N.metric (T - z.1 ^ 2)).chartMetric x z.2
    let P := fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z
    let u := fun p : ℝ × ℝ ↦ fderiv ℝ q p (1, 0)
    let v := fun p : ℝ × ℝ ↦ fderiv ℝ q p (0, 1)
    let A := chartVariationCovariantDerivative Γ q v
    let e := trivializationAt E (TangentSpace I) x
    HasDerivAt (deriv fun a ↦ regularizedReducedActionDensity g T (F a) s)
      (deriv (fun t ↦ G (t, q (t, r)) (u (t, r)) (A (t, r))) s +
        quadraticActionChartIndexDensity G P Γ (s, q (s, r)) (u (s, r)) (v (s, r))
          (chartTimeCovariantDerivative Γ q v (s, r)) -
        regularizedReducedMetricEulerPairing I g T (F r) s (e.symmL ℝ (F r s) (A (s, r)))) r := by
  let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
  let G := fun z : ℝ × E ↦ (N.metric (T - z.1 ^ 2)).chartMetric x z.2
  let P := fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z
  let u := fun p : ℝ × ℝ ↦ fderiv ℝ q p (1, 0)
  let U := (fun p : ℝ × ℝ ↦ (p.2, p.1)) ⁻¹' V
  let O : Set (ℝ × E) := univ ×ˢ (extChartAt I x).target
  have hU : IsOpen U := hV.preimage (continuous_snd.prodMk continuous_fst)
  have hO : IsOpen O := isOpen_univ.prod (isOpen_extChartAt_target x)
  have hq : ContDiffOn ℝ 3 q U := ContMDiffOn.contDiffOn_swappedChartVariation hF hx
  have hG_eq : G = squareTimeChartMetric g T x := by
    funext z
    rw [squareTimeChartMetric_apply]
    exact congrArg (fun m ↦ m.chartMetric x z.2) (hN (T - z.1 ^ 2))
  have hG : ContDiffOn ℝ ∞ G O := hG_eq ▸ contDiffOn_squareTimeChartMetric_univ g hg T x
  have hsym (z : ℝ × E) (hz : z ∈ O) (a b : E) : G z a b = G z b a :=
    ((N.metric (T - z.1 ^ 2)).isSymm_chartMetric hz.2).eq a b
  have hmap : MapsTo (fun p ↦ (p.1, q p)) U O := fun p hp ↦
    ⟨mem_univ _, (extChartAt I x).map_source (hx hp)⟩
  have hsr : (s, r) ∈ U := hrs
  have hd := hU.hasDerivAt_deriv_quadraticActionDensity_eq_boundary_add_index_sub_eulerResidual
    hO hq (hG.of_le (by simp)) hP ((N.contDiffOn_squareTimeChartConnection T x).of_le
      (by simp)) hmap hsym
    (fun z hz ↦ N.spatialFDeriv_squareTimeChartMetric_apply T x hz.2)
    (fun z hz ↦ N.squareTimeChartConnection_comm T x hz.2) hsr
  have hnear : ∀ᶠ a in 𝓝 r, (a, s) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hV.mem_nhds hrs)
  have heq : (fun a ↦ regularizedReducedActionDensity g T (F a) s) =ᶠ[𝓝 r] fun a ↦
      G (s, q (s, a)) (u (s, a)) (u (s, a)) / 2 + P (s, q (s, a)) := by
    filter_upwards [hnear] with a ha
    have hd := ((hF _ ha).contMDiffAt (hV.mem_nhds ha)).mdifferentiableAt (by norm_num)
    have hvel := (hd.symmL_swappedChartVariation_velocities (hx ha)).1
    rw [regularizedReducedActionDensity_def, hG_eq]
    -- Expose the weighted potential without unfolding the metric or its transported velocities.
    change _ = squareTimeChartMetric g T x (s, extChartAt I x (F a s)) (u (s, a)) (u (s, a)) / 2 +
      2 * s ^ 2 * squareTimeChartScalar g T x (s, extChartAt I x (F a s))
    rw [squareTimeChartMetric_pair g T s (hx ha), squareTimeChartScalar_apply,
      (extChartAt I x).left_inv (hx ha)]
    rw [hvel]
  have hP' := ((hP _ (hmap hsr)).contDiffAt (hO.mem_nhds (hmap hsr))).differentiableAt
    (by norm_num)
  have hres := chartResidual_eq_regularizedReducedMetricEulerPairing g hg hN
    (((hF _ hrs).contMDiffAt (hV.mem_nhds hrs)).of_le (by norm_num)) (hx hrs) hP'
  refine (hd.congr_of_eventuallyEq heq.deriv).congr_deriv ?_
  rw [← hG_eq] at hres
  dsimp only at hres ⊢
  rw [hres]

omit [T2Space M] in
include hN in
private theorem chartAccelerationPairing_eventuallyEq
    {F : ℝ → ℝ → M} {r s T : ℝ} {x : M} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hrs : (r, s) ∈ V)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) V)
    (hx : MapsTo (fun p : ℝ × ℝ ↦ F p.1 p.2) V (extChartAt I x).source) :
    let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
    let v := fun p : ℝ × ℝ ↦ fderiv ℝ q p (0, 1)
    (fun t ↦ (N.metric (T - t ^ 2)).chartMetric x (q (t, r)) (fderiv ℝ q (t, r) (1, 0))
      (chartVariationCovariantDerivative (N.squareTimeChartConnection T x) q v (t, r)))
      =ᶠ[𝓝 s] regularizedReducedActionAccelerationPairing g T F r := by
  dsimp only
  have hnear : ∀ᶠ t in 𝓝 s, (r, t) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hrs)
  filter_upwards [hnear] with t ht
  have h := N.chartMetric_variationAcceleration_eq_metric_acceleration T
    ((hF _ ht).contMDiffAt (hV.mem_nhds ht)) (hx ht)
  have hmetric (a b : TangentSpace I (F r t)) :
      N (T - t ^ 2, F r t) a b = (g (T - t ^ 2)).inner (F r t) a b :=
    (N.apply_eq_inner_of_metric_eq (hN (T - t ^ 2)) (F r t) a b).trans
      ((g (T - t ^ 2)).inner_eq (F r t) a b)
  simpa only [hmetric, hN,
    regularizedReducedActionAccelerationPairing_apply] using h

include hg in
private theorem hasDerivAt_deriv_regularizedReducedActionDensity_in_chart [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s T : ℝ} {x : M} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hrs : (r, s) ∈ V)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) V)
    (hx : MapsTo (fun p : ℝ × ℝ ↦ F p.1 p.2) V (extChartAt I x).source)
    (hflow : IsRicciFlowAt g (T - s ^ 2))
    (hstationary : regularizedReducedEulerCovector I g T (F r) s = 0) :
    HasDerivAt (deriv fun a ↦ regularizedReducedActionDensity g T (F a) s)
      (deriv (regularizedReducedActionAccelerationPairing g T F r) s +
        regularizedReducedActionIndexDensity g T F r s) r := by
  have hP := contDiffOn_weightedSquareTimeChartScalar g hg T x
  obtain ⟨N, hN⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric g hg
  let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
  let Γ := N.squareTimeChartConnection T x
  let G := fun z : ℝ × E ↦ (N.metric (T - z.1 ^ 2)).chartMetric x z.2
  let P := fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z
  let u := fun p : ℝ × ℝ ↦ fderiv ℝ q p (1, 0)
  let v := fun p : ℝ × ℝ ↦ fderiv ℝ q p (0, 1)
  let A := chartVariationCovariantDerivative Γ q v
  let e := trivializationAt E (TangentSpace I) x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
  have hs := hx hrs
  have hk := (extChartAt I x).map_source hs
  have he : F r s ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hs
  have hFs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s) :=
    ((hF _ hrs).contMDiffAt (hV.mem_nhds hrs)).of_le (by norm_num)
  have hP' : ContDiffAt ℝ 2 P (s, q (s, r)) :=
    (hP _ ⟨mem_univ _, hk⟩).contDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ _, hk⟩)
  have hPot (k : E) : P (s, k) = 2 * s ^ 2 *
      (N.metric (T - s ^ 2)).leviCivitaConnection.scalarCurvature ((extChartAt I x).symm k) := by
    simp only [P, squareTimeChartScalar_apply, N.scalarCurvature_eq_of_metric_eq (hN (T - s ^ 2))]
  have hidx := N.quadraticActionChartIndexDensity_eq_reducedActionIndexDensity T x hk
    (N.apply_eq_inner_of_metric_eq (hN (T - s ^ 2)))
    (hflow.hasDerivAt_nondegenerateMetricFamily (Eventually.of_forall hN)) hP'
    (Eventually.of_forall hPot)
    (u (s, r)) (v (s, r)) (chartTimeCovariantDerivative Γ q v (s, r))
  dsimp only at hidx
  rw [(extChartAt I x).left_inv hs] at hidx
  have hvel := (hFs.mdifferentiableAt (by norm_num)).symmL_swappedChartVariation_velocities hs
  have hmix := N.symmL_chartTimeCovariantDerivative_variationVelocity T hFs hs
  rw [← e.symmL_apply (R := ℝ) he, ← e.symmL_apply (R := ℝ) he,
    ← e.symmL_apply (R := ℝ) he, hvel.1, hvel.2, hmix] at hidx
  have hidx' : quadraticActionChartIndexDensity G P Γ (s, q (s, r)) (u (s, r)) (v (s, r))
      (chartTimeCovariantDerivative Γ q v (s, r)) =
        regularizedReducedActionIndexDensity g T F r s := by
    simpa only [G, hN, regularizedReducedActionIndexDensity_apply] using hidx
  have hB : (fun t ↦ G (t, q (t, r)) (u (t, r)) (A (t, r))) =ᶠ[𝓝 s]
      regularizedReducedActionAccelerationPairing g T F r :=
    chartAccelerationPairing_eventuallyEq g hN hV hrs (hF.of_le (by norm_num)) hx
  have hEuler := regularizedReducedMetricEulerPairing_eq_regularizedReducedEulerCovector
    (g := g) (e.symmL ℝ (F r s) (A (s, r))) (by
      simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
        hflow.hasDerivAt (F r s) (e.symmL ℝ (F r s) (A (s, r))) (curveVelocity I (F r) s))
  have hd := hasDerivAt_deriv_regularizedReducedActionDensity_chart g hg hN hV hrs hF hx hP
  dsimp only at hd
  exact hd.congr_deriv (by
    rw [hidx', hB.deriv_eq, hEuler, hstationary, LinearMap.zero_apply, sub_zero])

include hg in
omit [T2Space M] in
private theorem contDiffOn_regularizedReducedActionAccelerationPairing [I.Boundaryless]
    {F : ℝ → ℝ → M} {r T : ℝ} {x : M} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) V)
    (hx : MapsTo (fun p : ℝ × ℝ ↦ F p.1 p.2) V (extChartAt I x).source) :
    ContDiffOn ℝ 1 (regularizedReducedActionAccelerationPairing g T F r)
      ((fun t : ℝ ↦ (r, t)) ⁻¹' V) := by
  obtain ⟨N, hN⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric g hg
  let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.2 p.1)
  let z := fun p : ℝ × ℝ ↦ (p.1, q p)
  let U := (fun p : ℝ × ℝ ↦ (p.2, p.1)) ⁻¹' V
  have hU := hV.preimage (continuous_snd.prodMk continuous_fst)
  have hq : ContDiffOn ℝ 3 q U := ContMDiffOn.contDiffOn_swappedChartVariation hF hx
  have hz : ContDiffOn ℝ 1 z U := contDiffOn_fst.prodMk (hq.of_le (by norm_num))
  have hm : MapsTo z U (univ ×ˢ (extChartAt I x).target) := fun p hp ↦
    ⟨mem_univ _, (extChartAt I x).map_source (hx (show (p.2, p.1) ∈ V from hp))⟩
  obtain ⟨hu, _, _, hA⟩ := hU.contDiffOn_chartVelocities (n := 1) hq
    ((N.contDiffOn_squareTimeChartConnection T x).of_le (by simp)) hm
  have hG := ((contDiffOn_squareTimeChartMetric_univ g hg T x).of_le (by simp)).comp hz hm
  have hB := (hG.clm_apply (hu.of_le (by norm_num))).clm_apply hA
  have hslice : ContDiff ℝ 1 (fun t : ℝ ↦ (t, r)) := by fun_prop
  refine (hB.comp hslice.contDiffOn (fun _ ht ↦ ht)).congr fun t ht ↦ ?_
  have h := (chartAccelerationPairing_eventuallyEq g hN hV (show (r, t) ∈ V from ht)
    (hF.of_le (by norm_num)) hx (T := T)).self_of_nhds
  simpa only [Function.comp_apply, z, q, squareTimeChartMetric_apply, hN] using h.symm

omit [T2Space M] in
private theorem accelerationPairing_eventuallyEq {g' : ℝ →
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {F : ℝ → ℝ → M} {r s T : ℝ} (hnear : g' =ᶠ[𝓝 (T - s ^ 2)] g) :
    regularizedReducedActionAccelerationPairing g' T F r =ᶠ[𝓝 s]
      regularizedReducedActionAccelerationPairing g T F r := by
  have ht : ContinuousAt (fun q : ℝ ↦ T - q ^ 2) s := by fun_prop
  filter_upwards [ht.eventually hnear] with q hq
  simp only [regularizedReducedActionAccelerationPairing_apply, hq]

/-- At a stationary slice, the second variation of the regularized reduced action density is
the time derivative of the acceleration pairing plus the intrinsic index density. -/
theorem hasDerivAt_deriv_regularizedReducedActionDensity_eq_boundary_add_index [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s T : ℝ} {J : Set ℝ}
    (hJ : IsSmoothMetricFamilyOn g J) (ht : T - s ^ 2 ∈ interior J)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hflow : IsRicciFlowAt g (T - s ^ 2))
    (hstationary : regularizedReducedEulerCovector I g T (F r) s = 0) :
    HasDerivAt (deriv fun a ↦ regularizedReducedActionDensity g T (F a) s)
      (deriv (regularizedReducedActionAccelerationPairing g T F r) s +
        regularizedReducedActionIndexDensity g T F r s) r := by
  obtain ⟨V, hV, hrs, hFV, hx⟩ := hF.exists_variation_chart (by norm_num)
  obtain ⟨g', hg', hnear⟩ := hJ.exists_smooth_reparametrization ht
  have hslice := hnear.eq_of_nhds
  have hEuler : regularizedReducedEulerCovector I g' T (F r) s =
      regularizedReducedEulerCovector I g T (F r) s := by
    ext W
    simp only [regularizedReducedEulerCovector_apply]
    generalize g' (T - s ^ 2) = m' at hslice ⊢
    rw [hslice]
  have hd := hasDerivAt_deriv_regularizedReducedActionDensity_in_chart g'
    (isSmoothMetricFamilyOn_univ.mp hg') hV hrs hFV hx (hflow.congr_of_eventuallyEq hnear)
    (hEuler.trans hstationary)
  have hB := accelerationPairing_eventuallyEq g (F := F) (r := r) hnear
  have hD : (fun a ↦ regularizedReducedActionDensity g' T (F a) s) =
      (fun a ↦ regularizedReducedActionDensity g T (F a) s) := by
    funext a
    simp only [regularizedReducedActionDensity_def, hslice]
  have hL : regularizedReducedActionIndexDensity g' T F r s =
      regularizedReducedActionIndexDensity g T F r s := by
    simp only [regularizedReducedActionIndexDensity_apply]
    generalize g' (T - s ^ 2) = m' at hslice ⊢
    rw [hslice]
  simpa only [hD, hB.deriv_eq, hL] using hd

omit [T2Space M] in
/-- The acceleration pairing along the central curve is `C¹` at a `C³` variation point with
physical time interior to the smooth metric family's domain. -/
theorem regularizedReducedActionAccelerationPairing_contDiffAt [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s T : ℝ} {J : Set ℝ}
    (hJ : IsSmoothMetricFamilyOn g J) (ht : T - s ^ 2 ∈ interior J)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s)) :
    ContDiffAt ℝ 1 (regularizedReducedActionAccelerationPairing g T F r) s := by
  obtain ⟨V, hV, hrs, hFV, hx⟩ := hF.exists_variation_chart (by norm_num)
  obtain ⟨g', hg', hnear⟩ := hJ.exists_smooth_reparametrization ht
  have hB := contDiffOn_regularizedReducedActionAccelerationPairing g'
    (isSmoothMetricFamilyOn_univ.mp hg') hV hFV hx (T := T) (r := r)
  have hS := hV.preimage (continuous_const.prodMk continuous_id :
    Continuous (fun q : ℝ ↦ (r, q)))
  exact (hB.contDiffAt (hS.mem_nhds hrs)).congr_of_eventuallyEq
    (accelerationPairing_eventuallyEq g hnear).symm

/-- For a `C³` stationary variation along the central segment, the second derivative of the
regularized reduced action is the integrated intrinsic index density with both endpoint terms. -/
theorem hasDerivAt_deriv_regularizedReducedAction_eq_boundary_add_index [I.Boundaryless]
    {F : ℝ → ℝ → M} {a b r T : ℝ} {J : Set ℝ}
    (hJ : IsSmoothMetricFamilyOn g J) (ht : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ interior J)
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s))
    (hflow : ∀ s ∈ uIcc a b, IsRicciFlowAt g (T - s ^ 2))
    (hstationary : ∀ s ∈ uIcc a b, regularizedReducedEulerCovector I g T (F r) s = 0) :
    let B := regularizedReducedActionAccelerationPairing g T F r
    let L := regularizedReducedActionIndexDensity g T F r
    IntervalIntegrable L volume a b ∧
      HasDerivAt (deriv fun u ↦ regularizedReducedAction I g T (F u) a b)
        (B b - B a + ∫ s in a..b, L s) r := by
  let B := regularizedReducedActionAccelerationPairing g T F r
  let L := regularizedReducedActionIndexDensity g T F r
  let D := fun p : ℝ × ℝ ↦ regularizedReducedActionDensity g T (F p.1) p.2
  let K := fun s ↦ deriv (deriv fun u ↦ D (u, s)) r
  have hDpt (p : ℝ × ℝ) (hp : p ∈ {r} ×ˢ uIcc a b) : ContDiffAt ℝ 2 D p := by
    obtain ⟨q, s⟩ := p
    obtain ⟨hq, hs⟩ := hp
    have hq : q = r := mem_singleton_iff.mp hq
    subst q
    exact variation_regularizedReducedActionDensity_contDiffAt hJ (ht s hs) (hF s hs)
  have hBpt (s : ℝ) (hs : s ∈ uIcc a b) : ContDiffAt ℝ 1 B s :=
    regularizedReducedActionAccelerationPairing_contDiffAt g hJ (ht s hs) (hF s hs)
  obtain ⟨V, hV, hsub, hD⟩ := exists_isOpen_superset_contDiffOn (by norm_num) hDpt
  obtain ⟨S, hS, hsubS, hB⟩ := exists_isOpen_superset_contDiffOn (by norm_num) hBpt
  have hBi : IntervalIntegrable (deriv B) volume a b :=
    (((hB.deriv_of_isOpen hS (m := 0) (by norm_num)).continuousOn).mono hsubS).intervalIntegrable
  have hFTC := intervalIntegral.integral_deriv_eq_sub (f := B) (a := a) (b := b)
    (fun s hs ↦ ((hB _ (hsubS hs)).contDiffAt (hS.mem_nhds (hsubS hs))).differentiableAt
      (by simp)) hBi
  have heq : EqOn K (fun s ↦ deriv B s + L s) (uIcc a b) := fun s hs ↦
    (hasDerivAt_deriv_regularizedReducedActionDensity_eq_boundary_add_index g hJ
      (ht s hs) (hF s hs) (hflow s hs) (hstationary s hs)).deriv
  obtain ⟨hKi, hd⟩ := hasDerivAt_deriv_intervalIntegral_of_contDiffOn hV hD hsub
  have hLi : IntervalIntegrable L volume a b := by
    refine (hKi.sub hBi).congr_uIoo fun s hs ↦ ?_
    -- Separate the intrinsic density from the derivative of the endpoint pairing.
    change K s - deriv B s = L s
    rw [heq (uIoo_subset_uIcc_self hs), add_sub_cancel_left]
  refine ⟨hLi, ?_⟩
  have hvalue : (∫ s in a..b, K s) = B b - B a + ∫ s in a..b, L s := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hBi hLi, hFTC]
  simpa only [regularizedReducedAction_def, D] using hd.congr_deriv hvalue

end TauCeti.Manifold
