/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Spray
public import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Regularity of the geodesic spray of a connection

The geodesic spray of a connection `∇` on the tangent bundle is, in tangent-bundle coordinates,
`(x, v) ↦ (v, -Γ_x (v, v))`, so it is as regular as the Christoffel map of `∇`. Here this is stated
as a vector field on the tangent bundle: the spray of a `C^n` connection is a `C^n` vector field.
This is the regularity input needed to apply existence and uniqueness theorems for integral curves
to the geodesic equation.

As a first consequence, the projection of an integral curve of a `C¹` spray is a geodesic, with no
separate regularity assumption on the projection. Together with
`CovariantDerivative.isMIntegralCurveOn_curveVelocityLiftWithin_iff` this identifies the integral
curves of the spray with the velocity lifts of geodesics.

## Main results

* `CovariantDerivative.contMDiff_geodesicSpray_of_forall_baseSet`: the spray is `C^n` if the
  connection is `C^n` on the domain of each preferred tangent-bundle trivialization, on a manifold
  of class `C^(n + 2)`.
* `CovariantDerivative.contMDiff_geodesicSpray`: **the spray of a `C^n` connection on a smooth
  manifold is `C^n`.**
* `CovariantDerivative.isGeodesicOn_proj_of_isMIntegralCurveOn`: **every integral curve of a `C¹`
  spray projects to a geodesic.**

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
-/

public section

open Bundle Module Set
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ∞ω}

section Local

variable [IsManifold I 2 M] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- In the trivialization of the iterated tangent bundle centred at `z₀`, the geodesic spray has
the Christoffel-coordinate formula associated to the tangent trivialization centred at `z₀.proj`.
This isolates the coordinate identification between the two tangent-space wrappers. -/
private theorem trivializationAt_geodesicSpray_coord
    (z₀ z : TangentBundle I M) (hz : z.proj ∈ (chartAt H z₀.proj).source) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (cov.geodesicSpray z))).2 =
      ((e z).2, -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj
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
  exact cov.tangentCoordChange_geodesicSpray hbase z.snd

/-- In the trivialisation of the tangent bundle at `z₀`, the geodesic spray is
`(x, v) ↦ (v, -Γₓ(v, v))`, which is `C^n` on the source of the trivialisation. -/
private theorem contMDiffOn_geodesicSpray_coord [IsManifold I m M]
    (hm : n + 2 ≤ m) (z₀ : TangentBundle I M)
    (hcov : ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) z₀.proj).baseSet) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    ContMDiffOn I.tangent 𝓘(ℝ, E × E) n
      (fun z : TangentBundle I M ↦
        ((e z).2, -christoffelMap (finBasis ℝ E)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj
          (e z).2 (e z).2)) e.source := by
  intro e
  let _ : IsManifold I (n + 2) M := IsManifold.of_le (n := m) hm
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : IsManifold I (n + 1 + 1) M :=
    IsManifold.of_le (n := m) (by rwa [add_assoc, one_add_one_eq_two])
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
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
        (cov.isCovariantDerivativeOn (s := e.baseSet))) e.baseSet :=
    contMDiffOn_christoffelMap (finBasis ℝ E) _
  have hΓ' : ContMDiffOn I.tangent 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
      (fun z : TangentBundle I M ↦ christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) z.proj) e.source :=
    hΓ.comp hproj hmaps
  exact (contMDiffOn_prod_module_iff _).2
    ⟨hv, ((hΓ'.clm_apply hv).clm_apply hv).neg⟩

/-- **The geodesic spray is a `C^n` vector field on the tangent bundle** of a `C^(n + 2)` manifold
as soon as the connection is `C^n` on the domain of each preferred trivialization of the tangent
bundle. For a smooth manifold and a globally `C^n` connection see
`CovariantDerivative.contMDiff_geodesicSpray`. -/
theorem contMDiff_geodesicSpray_of_forall_baseSet [IsManifold I m M] (hm : n + 2 ≤ m)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet) :
    ContMDiff I.tangent I.tangent.tangent n
      (fun z : TangentBundle I M ↦
        TotalSpace.mk' (E × E) z (cov.geodesicSpray z)) := by
  let _ : IsManifold I (n + 2) M := IsManifold.of_le (n := m) hm
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : IsManifold I (n + 1 + 1) M :=
    IsManifold.of_le (n := m) (by rwa [add_assoc, one_add_one_eq_two])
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
  have hcoord := contMDiffOn_geodesicSpray_coord cov (n := n) (m := m) hm z₀ (hcov z₀.proj)
  refine (hcoord z₀ hz₀e).contMDiffAt (hopen.mem_nhds hz₀e) |>.congr_of_eventuallyEq ?_
  · filter_upwards [hopen.mem_nhds hz₀e] with z hz
    have hzbase : z.proj ∈ (chartAt H z₀.proj).source := by
      simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using hz
    exact trivializationAt_geodesicSpray_coord cov z₀ z hzbase

/-- **The base curve of an integral curve of a `C¹` geodesic spray is a geodesic.** The integral
curve equation supplies the `C²` regularity of the projection within any parameter set with unique
derivatives. -/
theorem isGeodesicOn_proj_of_contMDiff_geodesicSpray [I.Boundaryless] [IsManifold I 3 M]
    (hcov : CMDiff 1 (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))))
    {z : ℝ → TangentBundle I M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hz : IsMIntegralCurveOn z cov.geodesicSpray s) :
    cov.IsGeodesicOn (fun t ↦ (z t).proj) s := by
  have : IsManifold I (2 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  let _ : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hz2 := contMDiffOn_two_of_isMIntegralCurveOn hz (fun _ _ ↦ hcov.contMDiffAt)
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun t ↦ (z t).proj) s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x)
      (IB := I) (n := (2 : ℕ∞ω))).comp_contMDiffOn hz2
  exact (cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff hs hbase).1 (hz.congr fun t ht ↦
    (cov.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hs t ht) hz ht).symm)

end Local

section Smooth

variable [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- **The geodesic spray of a `C^n` connection on a smooth manifold is a `C^n` vector field** on
the tangent bundle, for `n ≤ ∞`. -/
protected theorem contMDiff_geodesicSpray [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n] :
    CMDiff n (fun z : TangentBundle I M ↦
      (⟨z, cov.geodesicSpray z⟩ : TangentBundle I.tangent (TangentBundle I M))) :=
  contMDiff_geodesicSpray_of_forall_baseSet cov (m := ∞)
    (by simpa using (ENat.LEInfty.out : n ≤ ∞))
    fun x ↦ cov.contMDiffCovariantDerivativeOn_of_isOpen
      (trivializationAt E (TangentSpace I) x).open_baseSet

/-- **The base curve of an integral curve of the spray of a `C¹` connection is a geodesic.** -/
theorem isGeodesicOn_proj_of_isMIntegralCurveOn [I.Boundaryless]
    [ContMDiffCovariantDerivative cov 1]
    {z : ℝ → TangentBundle I M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hz : IsMIntegralCurveOn z cov.geodesicSpray s) :
    cov.IsGeodesicOn (fun t ↦ (z t).proj) s :=
  isGeodesicOn_proj_of_contMDiff_geodesicSpray cov cov.contMDiff_geodesicSpray hs hz

end Smooth

end CovariantDerivative

end
