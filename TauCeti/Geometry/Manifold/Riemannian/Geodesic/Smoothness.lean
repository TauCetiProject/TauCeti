/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Spray
public import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Bootstrap

/-!
# Smoothness of the geodesic spray and of geodesics

The geodesic spray of a smooth Riemannian manifold is a smooth vector field on its tangent
bundle. In tangent-bundle coordinates it is

`(x, v) ↦ (v, -Γₓ(v, v))`,

so this follows from smoothness of the Christoffel map of the Levi-Civita connection. This is the
regularity input needed to apply existence and uniqueness theorems for integral curves to the
geodesic equation.

A geodesic `TauCeti.Manifold.IsGeodesicCurveOn` is only required to be `C²`. Vanishing covariant
acceleration bootstraps its velocity lift via
`CovariantDerivative.contMDiffOn_succ_of_alongCurveWithin` without requiring the manifold to be
boundaryless, and the curve gains one derivative over its velocity lift. Thus a geodesic of a
`C^(n + 1)` metric on a `C^(n + 2)` manifold is `C^(n + 2)`, and a geodesic of a smooth metric is
smooth. These hold on any parameter set with unique derivatives, including a nondegenerate closed
interval up to its endpoints, so no extension of the geodesic beyond its interval is needed.

## Main result

* `TauCeti.Manifold.contMDiff_geodesicSpray`: the geodesic spray is `C^n` when the manifold is
  `C^(n + 2)` and its Riemannian metric is `C^(n + 1)`, with
  `TauCeti.Manifold.contMDiff_one_geodesicSpray` the `C^1` case consumed by the integral-curve
  API and `TauCeti.Manifold.contMDiff_infty_geodesicSpray` the smooth case used for geodesic flows.
* `IsMIntegralCurveOn.isGeodesicCurveOn_proj`: every spray integral curve on a set with unique
  derivatives projects to a geodesic. A `C²` manifold with a `C¹` metric suffices since the
  spray only needs to be continuous.
* `IsMIntegralCurveOn.isGeodesicCurveOnFrom_proj`: its initial data are encoded by its value
  at zero, including for nondegenerate closed parameter intervals.
* `TauCeti.Manifold.IsGeodesicCurveOn.contMDiffOn_of_le`: a geodesic of a `C^(n + 1)` metric on a
  `C^(n + 2)` manifold is `C^(n + 2)` on its parameter set, with
  `TauCeti.Manifold.IsGeodesicCurveOn.contMDiffOn_curveVelocityLiftWithin_of_le` the
  `C^(n + 1)` regularity of its velocity lift.
* `TauCeti.Manifold.IsGeodesicCurveOn.contMDiffOn_infty`: **geodesics of a smooth metric are
  smooth**, with the pointwise form `TauCeti.Manifold.IsGeodesicCurveOn.contMDiffAt_infty` at
  interior parameters, the all-time form `TauCeti.Manifold.IsGeodesicCurve.contMDiff_infty` and
  the velocity-lift form
  `TauCeti.Manifold.IsGeodesicCurveOn.contMDiffOn_curveVelocityLiftWithin_infty`.
* `TauCeti.Manifold.IsGeodesicCurve.contMDiffAt_curveVelocity_and_alongCurve_eq_zero`: an all-time
  geodesic's velocity lift is smooth and its acceleration vanishes.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Ch. 4.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold Topology

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {n m k : ℕ∞ω}

namespace TauCeti.Manifold

/-- In the trivialization of the iterated tangent bundle centred at `z₀`, the geodesic spray has
the Christoffel-coordinate formula associated to the tangent trivialization centred at `z₀.proj`.
This isolates the coordinate identification between the two tangent-space wrappers. -/
private theorem trivializationAt_geodesicSpray_coord [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (z₀ z : TangentBundle I M) (hz : z.proj ∈ (chartAt H z₀.proj).source) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (geodesicSpray I M z))).2 =
      ((e z).2, -christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) z.proj
        (e z).2 (e z).2) := by
  dsimp only
  have hbase : z.proj ∈ (extChartAt I z₀.proj).source := by
    rw [extChartAt_source I z₀.proj]
    exact hz
  have hze : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hz
  have hzT : z ∈ (trivializationAt (E × E) (TangentSpace I.tangent) z₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).2 hz
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzT,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hze,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hzT]
  exact tangentCoordChange_geodesicSpray (I := I) (M := M) hbase z.snd

/-- In the trivialisation of the tangent bundle at `z₀`, the geodesic spray is
`(x, v) ↦ (v, -Γₓ(v, v))`, which is `C^n` on the source of the trivialisation. -/
private theorem contMDiffOn_geodesicSpray_coord [IsManifold I 2 M] [IsManifold I m M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) (z₀ : TangentBundle I M) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    ContMDiffOn I.tangent 𝓘(ℝ, E × E) n
      (fun z : TangentBundle I M ↦
        ((e z).2, -christoffelMap (finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) z.proj
          (e z).2 (e z).2)) e.source := by
  intro e
  let _ : IsManifold I (n + 2) M := IsManifold.of_le (n := m) hm
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hv : ContMDiffOn I.tangent 𝓘(ℝ, E) n (fun z ↦ (e z).2) e.source := by
    intro z hz
    exact (e.contMDiffOn z hz).snd
  have hproj : ContMDiffOn I.tangent I n
      (fun z : TangentBundle I M ↦ z.proj) e.source := by
    exact Bundle.contMDiffOn_proj (E := fun x : M ↦ TangentSpace I x)
  have hmaps : MapsTo (fun z : TangentBundle I M ↦ z.proj) e.source e.baseSet := by
    intro z hz
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage,
      TangentBundle.trivializationAt_baseSet] using hz
  have hΓ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
      (christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet))) e.baseSet :=
    contMDiffOn_christoffelMap_leviCivitaConnection (n := n) (m := m) (k := k)
      (finBasis ℝ E) hm hk
  have hΓ' : ContMDiffOn I.tangent 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
      (fun z : TangentBundle I M ↦ christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) z.proj) e.source :=
    hΓ.comp hproj hmaps
  exact (contMDiffOn_prod_module_iff _).2
    ⟨hv, ((hΓ'.clm_apply hv).clm_apply hv).neg⟩

/-- **The geodesic spray is a `C^n` vector field on the tangent bundle.** A `C^(n + 1)` metric
and `C^(n + 2)` manifold structure suffice. In particular, the spray of a smooth Riemannian
manifold is smooth. -/
theorem contMDiff_geodesicSpray [IsManifold I 2 M] [IsManifold I m M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiff I.tangent I.tangent.tangent n
      (fun z : TangentBundle I M ↦
        TotalSpace.mk' (E × E) z (geodesicSpray I M z)) := by
  let _ : IsManifold I (n + 2) M := IsManifold.of_le (n := m) hm
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : IsManifold I (n + 1 + 1) M :=
    IsManifold.of_le (n := m) (by rwa [add_assoc, one_add_one_eq_two])
  let _ : IsContMDiffRiemannianBundle I (n + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := k) hk
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsManifold I.tangent (n + 1) (TangentBundle I M) := inferInstance
  let _ : ContMDiffVectorBundle n (E × E)
      (TangentSpace I.tangent : TangentBundle I M → Type _) I.tangent :=
    TangentBundle.contMDiffVectorBundle
  intro z₀
  let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  have hz₀ : z₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [eT.contMDiffAt_section_iff hz₀]
  have hz₀e : z₀ ∈ e.source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using
      mem_chart_source H z₀.proj
  have hopen : IsOpen e.source := e.open_source
  have hcoord := contMDiffOn_geodesicSpray_coord (n := n) (m := m) (k := k) hm hk z₀
  refine (hcoord z₀ hz₀e).contMDiffAt (hopen.mem_nhds hz₀e) |>.congr_of_eventuallyEq ?_
  · filter_upwards [hopen.mem_nhds hz₀e] with z hz
    have hzbase : z.proj ∈ (chartAt H z₀.proj).source := by
      simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using hz
    exact trivializationAt_geodesicSpray_coord z₀ z hzbase

/-- **The geodesic spray is a `C^1` vector field** on the tangent bundle of a `C^3` manifold with
a `C^2` Riemannian metric.  This is the regularity at which Mathlib's integral-curve existence,
uniqueness and extension theorems consume the spray. -/
theorem contMDiff_one_geodesicSpray [IsManifold I 3 M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] :
    CMDiff 1 (fun z : TangentBundle I M ↦
      (⟨z, geodesicSpray I M z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  contMDiff_geodesicSpray (I := I) (M := M) (n := (1 : ℕ∞ω)) (m := 3) (k := 2)
    (by norm_num) (by norm_num)

/-- **The geodesic spray is a smooth vector field** on the tangent bundle of a smooth manifold
with a smooth Riemannian metric. -/
theorem contMDiff_infty_geodesicSpray [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    CMDiff ∞ (fun z : TangentBundle I M ↦
      (⟨z, geodesicSpray I M z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  contMDiff_geodesicSpray (I := I) (M := M) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)

/-- **The base curve of an integral curve of the geodesic spray is a geodesic.** The integral
curve equation supplies `C²` regularity within any parameter set with unique derivatives;
no regularity of the projection needs to be assumed separately. -/
theorem _root_.IsMIntegralCurveOn.isGeodesicCurveOn_proj [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {z : ℝ → TangentBundle I M} {s : Set ℝ}
    (hz : IsMIntegralCurveOn z (geodesicSpray I M) s) (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I (fun t ↦ (z t).proj) s := by
  -- The continuous spray makes its trajectory C¹. This trajectory is the velocity lift
  -- of its projection, which therefore gains one further derivative.
  have hv := (contMDiff_geodesicSpray (I := I) (M := M) (n := 0) (m := 2) (k := 1)
    (by simp) (by simp)).continuous
  have hz1 := hz.contMDiffOn_one hs (hv.comp_continuousOn hz.continuousOn)
  have heq : EqOn (curveVelocityLiftWithin I (fun t ↦ (z t).proj) s) z s :=
    fun t ht ↦ (eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hs t ht) hz ht).symm
  let _ : IsManifold I ((1 : ℕ) + (1 : ℕ∞ω)) M := by simpa [one_add_one_eq_two]
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun t ↦ (z t).proj) s :=
    contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 1) hs
      (((Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (n := 1)).comp_contMDiffOn
        hz1).mdifferentiableOn one_ne_zero) (hz1.congr heq)
  exact (isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hbase).1 (hz.congr heq)

/-! ### Regularity of geodesics -/

/-- **The velocity lift of a geodesic is `C^(n + 1)`** on its parameter set, for a `C^k` metric
on a `C^m` manifold with `n + 1 ≤ k` and `n + 2 ≤ m`. The parameter set only needs unique
derivatives, so this includes the endpoints of a nondegenerate closed interval. -/
theorem IsGeodesicCurveOn.contMDiffOn_curveVelocityLiftWithin_of_le
    [IsManifold I 2 M] [IsManifold I m M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} (h : IsGeodesicCurveOn I γ s) (n : ℕ)
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1) (curveVelocityLiftWithin I γ s) s := by
  induction n with
  | zero =>
    have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I ((1 : ℕ) + 1) γ s := h.contMDiffOn
    simpa using hγ2.contMDiffOn_curveVelocityLiftWithin le_rfl h.uniqueDiffOn.uniqueMDiffOn
  | succ n ih =>
    have hm' : (n : ℕ∞ω) + 2 ≤ m :=
      (by norm_cast; omega : (n : ℕ∞ω) + 2 ≤ (n + 1 : ℕ) + 2).trans hm
    have hk' : (n : ℕ∞ω) + 1 ≤ k :=
      (by norm_cast; omega : (n : ℕ∞ω) + 1 ≤ (n + 1 : ℕ) + 1).trans hk
    have ih_vel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1 : ℕ) (curveVelocityLiftWithin I γ s) s := by
      exact_mod_cast ih hm' hk'
    let _ : IsManifold I ((n + 1 : ℕ) + 1) M := IsManifold.of_le (n := m) (by exact_mod_cast hm')
    let _ : IsManifold I (n + 2 : ℕ) M := IsManifold.of_le (n := m) (by exact_mod_cast hm')
    let _ : IsManifold I (1 + 1) M := ‹IsManifold I 2 M›
    let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    let _ : ContMDiffVectorBundle (n + 2 : ℕ) E (TangentSpace I : M → Type _) I := by
      let _ : IsManifold I ((n + 2 : ℕ) + 1) M := IsManifold.of_le (n := m) (by exact_mod_cast hm)
      exact TangentBundle.contMDiffVectorBundle
    let _ : ContMDiffVectorBundle (n + 1 : ℕ) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hγ_succ : ContMDiffOn 𝓘(ℝ, ℝ) I (n + 2 : ℕ) γ s :=
      contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin h.uniqueDiffOn
        h.mdifferentiableOn ih_vel
    let cov := leviCivitaConnection I M
    have hcov (t : ℝ) (_ : t ∈ s) :
        ContMDiffCovariantDerivativeOn E (n + 1 : ℕ) cov.toFun
          (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
      contMDiffCovariantDerivativeOn_leviCivitaConnection (n := (n + 1 : ℕ)) (m := m) (k := k)
        (trivializationAt E (TangentSpace I) (γ t)).open_baseSet
        (by exact_mod_cast hm) (by exact_mod_cast hk)
    have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1 : ℕ)
        (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s := by
      simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ s)] using ih_vel
    have hacc : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1 : ℕ)
        (fun r ↦ TotalSpace.mk' E (γ r)
          (alongCurveWithin cov γ (curveVelocityWithin I γ s) s r)) s :=
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (n := (n + 1 : ℕ))).comp_contMDiffOn
        (hγ_succ.of_le (by exact_mod_cast Nat.le_succ (n + 1)))).congr fun r hr ↦
          congrArg (TotalSpace.mk' E (γ r))
            (accelerationWithin_def cov γ s r ▸ h.accelerationWithin_eq_zero r hr)
    have hvel_succ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 2 : ℕ)
        (curveVelocityLiftWithin I γ s) s := by
      simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ s)] using
        contMDiffOn_succ_of_alongCurveWithin cov γ (curveVelocityWithin I γ s)
          (by omega) hcov h.uniqueDiffOn hγ_succ hvel hacc
    exact_mod_cast hvel_succ

/-- **A geodesic is `C^(n + 2)`** on its parameter set, for a `C^k` metric on a `C^m` manifold
with `n + 1 ≤ k` and `n + 2 ≤ m`. -/
theorem IsGeodesicCurveOn.contMDiffOn_of_le
    [IsManifold I 2 M] [IsManifold I m M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} (h : IsGeodesicCurveOn I γ s) (n : ℕ)
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 2) γ s := by
  let _ : IsManifold I ((n + 1 : ℕ) + 1) M := IsManifold.of_le (n := m) (by exact_mod_cast hm)
  have := contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin h.uniqueDiffOn
    h.mdifferentiableOn (by exact_mod_cast h.contMDiffOn_curveVelocityLiftWithin_of_le n hm hk)
  exact_mod_cast this

/-- **The velocity lift of a geodesic of a smooth metric is smooth** on its parameter set. -/
theorem IsGeodesicCurveOn.contMDiffOn_curveVelocityLiftWithin_infty
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} (h : IsGeodesicCurveOn I γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLiftWithin I γ s) s :=
  contMDiffOn_infty.2 fun n ↦
    (h.contMDiffOn_curveVelocityLiftWithin_of_le (m := ∞) (k := ∞) n (by simp) (by simp)).of_le
      (by exact_mod_cast Nat.le_succ n)

/-- **Geodesics of a smooth metric are smooth.** A geodesic, which is required only to be `C²`,
is `C^∞` on its parameter set. The parameter set only needs unique derivatives, so this includes
the endpoints of a nondegenerate closed interval. -/
theorem IsGeodesicCurveOn.contMDiffOn_infty
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} (h : IsGeodesicCurveOn I γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s :=
  _root_.contMDiffOn_infty.2 fun n ↦
    (h.contMDiffOn_of_le (m := ∞) (k := ∞) n (by simp) (by simp)).of_le
      (by exact_mod_cast Nat.le_add_right n 2)

/-- A geodesic of a smooth metric is smooth at every interior point of its parameter set. -/
theorem IsGeodesicCurveOn.contMDiffAt_infty
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (h : IsGeodesicCurveOn I γ s) (ht : s ∈ 𝓝 t) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t :=
  h.contMDiffOn_infty.contMDiffAt ht

/-- An all-time geodesic of a smooth metric is smooth. -/
theorem IsGeodesicCurve.contMDiff_infty
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} (h : IsGeodesicCurve I γ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  contMDiffOn_univ.1 (isGeodesicCurveOn_univ.2 h).contMDiffOn_infty

/-- A geodesic velocity field is smooth and parallel. -/
theorem IsGeodesicCurve.contMDiffAt_curveVelocity_and_alongCurve_eq_zero
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) :
    ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) t ∧
      alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
  intro t
  refine ⟨?_, ?_⟩
  · exact ((hγ.contMDiff_infty.contMDiff_curveVelocityLift (m := ∞) (by simp)).congr
      fun t ↦ (curveVelocityLift_apply (I := I) γ t).symm).contMDiffAt
  · simpa only [acceleration_def] using hγ.acceleration_eq_zero t


end TauCeti.Manifold

namespace IsMIntegralCurveOn

open TauCeti.Manifold

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The projection of an integral curve of the geodesic spray on a parameter set with unique
derivatives is the geodesic whose initial data are encoded by its value at zero. -/
theorem isGeodesicCurveOnFrom_proj
    {z : ℝ → TangentBundle I M} {s : Set ℝ} {w : TangentBundle I M}
    (hz : IsMIntegralCurveOn z (geodesicSpray I M) s) (hs : UniqueDiffOn ℝ s)
    (h0s : (0 : ℝ) ∈ s) (h0 : z 0 = w) :
    IsGeodesicCurveOnFrom I (fun t ↦ (z t).proj) s w.proj w.snd := by
  refine ⟨hz.isGeodesicCurveOn_proj hs, h0s, ?_⟩
  simpa only [curveVelocityLiftWithin_apply] using
    (eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hs 0 h0s) hz h0s).symm.trans h0

end IsMIntegralCurveOn

end
