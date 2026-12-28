/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.SquareTimeConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Intrinsic curvature of the square-time chart connection

Spatial differentiation of the Christoffel coefficients recovers the curvature tensor of
the frozen Levi-Civita connection. The explicit time derivative of the chart connection
is not part of this tensor.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle FiberBundle Filter Set ContinuousLinearMap CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (T : ℝ) (x : M)

private theorem spatialFDeriv_squareTimeChartConnection_apply {s : ℝ} {k : E}
    (hk : k ∈ (extChartAt I x).target) (a b c : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
    let A := christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))
    fderiv ℝ (g.squareTimeChartConnection T x) (s, k) (0, a) b c =
      mvfderiv I A y (e.symm y a) c b := by
  let y := (extChartAt I x).symm k
  let e := trivializationAt E (TangentSpace I) x
  let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
  let A := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  let Γ := g.squareTimeChartConnection T x
  have hΓ := ((g.contDiffOn_squareTimeChartConnection T x) (s, k) ⟨mem_univ s, hk⟩).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ s, hk⟩)
  have hΓd := hΓ.differentiableAt (by simp)
  have hΓbc : DifferentiableAt ℝ (fun z : ℝ × E ↦ Γ z b c) (s, k) :=
    (hΓd.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have hΓds : fderiv ℝ (fun p ↦ Γ (s, p) b c) k a =
      fderiv ℝ Γ (s, k) (0, a) b c := by
    rw [← hΓbc.fderiv_apply_zero_mk a]
    exact fderiv_clm_apply_const_apply₂ (c := Γ) hΓd b c (0, a)
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ A y := by
    have hd := g.contMDiffAt_christoffelMap (Module.finBasis ℝ E) x
      (q := (T - s ^ 2, y)) ((extChartAt I x).map_target hk)
    exact hd.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hc := fderiv_comp_extChartAt_symm_apply (f := fun p ↦ A p c b) x hk a
  have hΓeq : (fun p ↦ Γ (s, p) b c) = (fun p ↦ A p c b) ∘ (extChartAt I x).symm := by
    funext p
    rw [show Γ (s, p) = g.squareTimeChartConnection T x (s, p) from rfl,
      squareTimeChartConnection_apply]
    rfl
  rw [← hΓds, hΓeq, hc, mvfderiv_clm_apply_const₂ (hA.mdifferentiableAt (by simp))]

variable [T2Space M]

/-- The spatial connection derivatives and quadratic connection terms in the chart
commutator lift to the intrinsic curvature. -/
theorem symm_squareTimeChartConnection_eq_curvatureTensor {s : ℝ} {k : E}
    (hk : k ∈ (extChartAt I x).target) (a b c : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    let Γ := g.squareTimeChartConnection T x
    e.symm y (fderiv ℝ Γ (s, k) (0, a) b c - fderiv ℝ Γ (s, k) (0, b) a c +
      Γ (s, k) a (Γ (s, k) b c) - Γ (s, k) b (Γ (s, k) a c)) =
      (g.metric (T - s ^ 2)).leviCivitaConnection.curvatureTensor y
        (e.symm y a) (e.symm y b) (e.symm y c) := by
  have hy := (extChartAt I x).map_target hk
  have h := (g.metric (T - s ^ 2)).leviCivitaConnection.curvatureTensor_symm_trivializationAt
    (Module.finBasis ℝ E) x hy a b c
  dsimp only at h ⊢
  rw [spatialFDeriv_squareTimeChartConnection_apply g T x hk a b c,
    spatialFDeriv_squareTimeChartConnection_apply g T x hk b a c]
  simpa only [squareTimeChartConnection_apply] using h.symm

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [T2Space M] in
/-- In a chart of the slice metric, the scalar Hessian is the Euclidean second
derivative minus the derivative in the Christoffel correction direction. -/
theorem hessian_eq_fderiv_sub_squareTimeChartConnection {s : ℝ} {k : E}
    (hk : k ∈ (extChartAt I x).target)
    (hg : ∀ y (u v : TangentSpace I y), g (T - s ^ 2, y) u v = inner ℝ u v)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I x).symm k)) (a b : E) :
    let y := (extChartAt I x).symm k
    let e := trivializationAt E (TangentSpace I) x
    let F := f ∘ (extChartAt I x).symm
    let Γ := g.squareTimeChartConnection T x (s, k)
    hessian I f y (e.symm y a) (e.symm y b) =
      fderiv ℝ (fun l ↦ fderiv ℝ F l b) k a - fderiv ℝ F k (Γ a b) := by
  let y := (extChartAt I x).symm k
  let e := trivializationAt E (TangentSpace I) x
  let F := f ∘ (extChartAt I x).symm
  let Y : Π q : M, TangentSpace I q := fun q ↦ e.symm q b
  let cov := (g.metric (T - s ^ 2)).leviCivitaConnection
  have hy : y ∈ e.baseSet := by
    simpa only [y, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x).map_target hk
  have hc := (g.metric (T - s ^ 2)).isLeviCivitaConnection_leviCivitaConnection
  have hcov : cov.IsLeviCivitaConnection := g.isLeviCivitaConnection_of_apply_eq_inner hc hg
  have hY : MDifferentiableAt I I.tangent (fun q ↦ TotalSpace.mk' E q (Y q)) y :=
    mdifferentiableAt_symm_of_mem_baseSet b hy
  have hYΓ : cov Y y (e.symm y a) =
      e.symm y (g.squareTimeChartConnection T x (s, k) a b) := by
    rw [squareTimeChartConnection_apply]
    exact covariantDerivative_symm_apply_symm (Module.finBasis ℝ E) (e := e)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hy b a
  have hF : (fun l ↦ fderiv ℝ F l b) =ᶠ[𝓝 k]
      (fun q ↦ mvfderiv I f q (Y q)) ∘ (extChartAt I x).symm := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hk] with l hl
    exact fderiv_comp_extChartAt_symm_apply x hl b
  -- Use the constant chart field in the native Hessian formula before differentiating it.
  change hessian I f y (e.symm y a) (Y y) = _
  rw [hessian_apply_eq_mvfderiv_sub_of_isLeviCivitaConnection hcov hf _ Y hY, hYΓ]
  rw [hF.fderiv_eq, fderiv_comp_extChartAt_symm_apply x hk,
    fderiv_comp_extChartAt_symm_apply x hk]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
