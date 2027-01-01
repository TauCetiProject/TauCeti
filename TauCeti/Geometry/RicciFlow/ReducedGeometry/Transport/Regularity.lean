/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Transport.Local
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.SquareTime
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Family
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Regularity of the local adapted coefficient

The coefficient `ricciAdaptedChartCoefficient` is continuous within a parameter set whose
clock stays in the flow domain, at `C¹` curve points in the interior of the manifold chart.
This continuity lets us solve the adapted equation on a parameter interval in a single chart.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T t : ℝ} {γ : ℝ → M} {s : Set ℝ} {x : M}

attribute [local instance] familyMetricDualNormedAddCommGroup familyMetricDualNormedSpace
  familyMetricBilinearNormedAddCommGroup familyMetricBilinearNormedSpace

private theorem neg_half_inverse_comp_fderivWithin_squareTimeChartMetric (hg : IsRicciFlowOn g s)
    {K : Set ℝ} {W : Set E} {y : M} (ht : t ∈ K) (hu : UniqueDiffWithinAt ℝ K t)
    (hv : MapsTo (fun r : ℝ ↦ T - r ^ 2) K s) (hy : y ∈ (extChartAt I x).source)
    (hyW : extChartAt I x y ∈ W) (hF : DifferentiableWithinAt ℝ (squareTimeChartMetric g T x)
      (K ×ˢ W) (t, extChartAt I x y)) :
    let e := trivializationAt E (TangentSpace I) x
    let F := squareTimeChartMetric g T x
    let p := (t, extChartAt I x y)
    (-1 / 2 : ℝ) • ((F p).inverse.comp (fderivWithin ℝ F (K ×ˢ W) p (1, 0))) =
      (e.continuousLinearMapAt ℝ y).comp
      ((squareTimeRicciEndomorphism g T t y).comp (e.symmL ℝ y)) := by
  let e := trivializationAt E (TangentSpace I) x
  let F := squareTimeChartMetric g T x
  let p := (t, extChartAt I x y)
  have hinv : (F p).IsInvertible :=
    isInvertible_squareTimeChartMetric g T x p ((extChartAt I x).map_source hy)
  have hb : y ∈ e.baseSet := by simpa [e] using hy
  ext u
  apply hinv.injective
  ext w
  -- Lower the raised index with the chart metric before using the Ricci flow equation.
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hclock : HasDerivAt (fun r : ℝ ↦ T - r ^ 2) (-2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_sub T using 1
    ring
  have hD : HasDerivWithinAt (fun r ↦ F (r, p.2))
      (fderivWithin ℝ F (K ×ˢ W) p (1, 0)) K t := by
    have hm : MapsTo (fun r : ℝ ↦ (r, p.2)) K (K ×ˢ W) := fun _ hr ↦ ⟨hr, hyW⟩
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      using (hF.hasFDerivWithinAt.comp t (hasFDerivAt_prodMk_left t p.2).hasFDerivWithinAt
        hm).hasDerivWithinAt
  have hflow := (hg.hasDerivWithinAt (T - t ^ 2) (hv ht) y
    (e.symmL ℝ y u) (e.symmL ℝ y w)).comp t hclock.hasDerivWithinAt hv
  have hframe (r : ℝ) (z : E) : F (r, p.2) z w = (g (T - r ^ 2)).inner y (e.symmL ℝ y z)
      (e.symmL ℝ y w) := by
    dsimp only [F]
    rw [squareTimeChartMetric_apply]
    simpa only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      (g (T - r ^ 2)).toNondegenerateMetric.chartMetric_extChartAt_apply_symmL hy z w
  have hR := ((hasDerivWithinAt_clm_apply₂.mp hD u w).derivWithin hu).symm.trans
    ((hflow.congr (fun r _ ↦ hframe r u) (hframe t u)).derivWithin hu)
  have hframe_t (z : E) : F p z w = (g (T - t ^ 2)).inner y (e.symmL ℝ y z)
      (e.symmL ℝ y w) := hframe t z
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hinv.self_apply_inverse, hR, hframe_t]
  rw [e.symmL_continuousLinearMapAt hb, inner_squareTimeRicciEndomorphism]
  ring

private theorem ricciAdaptedChartCoefficient_eq_squareTimeChartMetric (hg : IsRicciFlowOn g s)
    {K : Set ℝ} {W : Set E} (ht : t ∈ K) (hu : UniqueDiffWithinAt ℝ K t)
    (htime : MapsTo (fun r : ℝ ↦ T - r ^ 2) K s) (hx : γ t ∈ (extChartAt I x).source)
    (hi : I.IsInteriorPoint (γ t)) (htW : extChartAt I x (γ t) ∈ W)
    (hF : DifferentiableWithinAt ℝ (squareTimeChartMetric g T x) (K ×ˢ W)
      (t, extChartAt I x (γ t))) :
    let F := squareTimeChartMetric g T x
    let c := extChartAt I x ∘ γ
    let p := (t, c t)
    ricciAdaptedChartCoefficient g T γ x t =
      (-1 / 2 : ℝ) • ((F p).inverse.comp (fderivWithin ℝ F (K ×ˢ W) p (1, 0))) -
        christoffelSecondKind (fun z ↦ F (t, z)) (c t) (deriv c t) := by
  dsimp only
  have hA := neg_half_inverse_comp_fderivWithin_squareTimeChartMetric hg ht hu htime hx htW hF
  have hint :=
    (ModelWithCorners.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional hx).mp hi
  have hΓ := ((g (T - t ^ 2)).isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection
    (by simp)).christoffelSecondKind_eq_christoffelMap_flip (Module.finBasis ℝ E) (by simp) hx hint
  simp only [ricciAdaptedChartCoefficient_def]
  simpa only [Function.comp_apply, squareTimeChartMetric_apply] using
    congrArg₂ (· - ·) hA.symm (DFunLike.congr_fun hΓ (deriv (extChartAt I x ∘ γ) t)).symm

private theorem continuousWithinAt_raisedTimeDerivative
    {K : Set ℝ} {W : Set E} {p : ℝ × E} (hK : UniqueDiffOn ℝ K) (hW : IsOpen W)
    {F : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} (hp : p ∈ K ×ˢ W)
    (hF : ContDiffOn ℝ ∞ F (K ×ˢ W)) (hinv : (F p).IsInvertible) :
    ContinuousWithinAt (fun z ↦ (-1 / 2 : ℝ) •
      ((F z).inverse.comp (fderivWithin ℝ F (K ×ˢ W) z (1, 0)))) (K ×ˢ W) p := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hi := (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
    (hF.continuousOn p hp)
  have hD := ((hF.fderivWithin (hK.prod hW.uniqueDiffOn)
    (m := (0 : ℕ∞ω)) (by simp)).continuousOn.clm_apply
      (continuousOn_const (c := ((1, 0) : ℝ × E)))) p hp
  exact (continuousWithinAt_const (b := (-1 / 2 : ℝ))).smul (hi.clm_comp hD)

/-- The adapted ODE coefficient is continuous within a parameter set with unique derivatives
when the curve is `C¹`, lies in the chart at a manifold interior point, and the clock takes
that set into the flow domain. -/
theorem IsRicciFlowOn.continuousWithinAt_ricciAdaptedChartCoefficient (hg : IsRicciFlowOn g s)
    {K : Set ℝ} (ht : t ∈ K) (hK : UniqueDiffOn ℝ K)
    (htime : MapsTo (fun r : ℝ ↦ T - r ^ 2) K s)
    (hγ : ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hγ_int : I.IsInteriorPoint (γ t)) (hx : γ t ∈ (extChartAt I x).source) :
    ContinuousWithinAt (ricciAdaptedChartCoefficient g T γ x) K t := by
  -- Work in the interior of the chart target and keep the parameter in the flow slab.
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F := squareTimeChartMetric g T x
  let c := extChartAt I x ∘ γ
  let q (r : ℝ) := (r, c r)
  let W := interior (extChartAt I x).target
  have htarget := ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
    (k := ∞) (by simp) x hx hγ_int
  have htW : c t ∈ W := mem_interior_iff_mem_nhds.mpr htarget
  have hc : ContDiffAt ℝ 1 c t := hγ.contDiffAt_extChartAt_comp hx
  have hq_cont : ContinuousAt q t := continuousAt_id.prodMk hc.continuousAt
  have hW_near := hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds htW)
  have hg_near := hγ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hx)
  have hi_near := hγ.continuousAt.preimage_mem_nhds
    ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hγ_int)
  have hq : q ⁻¹' (K ×ˢ W) ∈ 𝓝[K] t := by
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hW_near] with r hr hwr
    exact ⟨hr, hwr⟩
  have hinv := isInvertible_squareTimeChartMetric g T x (q t) (interior_subset htW)
  have hclock : ContDiff ℝ ∞ (fun r : ℝ ↦ T - r ^ 2) := contDiff_const.sub (contDiff_id.pow 2)
  have hF_on : ContDiffOn ℝ ∞ F (K ×ˢ W) :=
    (((hg.isSmoothMetricFamilyOn.comp_preimage hclock.contDiffOn).contDiffOn_chartMetric x).mono
      (prod_mono htime interior_subset)).congr (fun z _ ↦ squareTimeChartMetric_apply g T x z)
  -- The time derivative and inverse of the sampled metric give the Ricci term.
  have hF := hF_on.continuousOn (q t) ⟨ht, htW⟩
  let A (r : ℝ) : E →L[ℝ] E :=
    (-1 / 2 : ℝ) • ((F (q r)).inverse.comp (fderivWithin ℝ F (K ×ˢ W) (q r) (1, 0)))
  have hA_time := continuousWithinAt_raisedTimeDerivative (p := q t) hK isOpen_interior
    ⟨ht, htW⟩ hF_on hinv
  have hA : ContinuousWithinAt A K t :=
    hA_time.comp_of_preimage_mem_nhdsWithin hq_cont.continuousWithinAt hq
  -- The spatial derivative gives the Christoffel term evaluated on the chart velocity.
  have hspatial := (hF_on.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen hK isOpen_interior
    (m := (0 : ℕ∞ω)) (by simp)).continuousOn (q t) ⟨ht, htW⟩
  have hΓ := hF.christoffelSecondKind_family (B := fun r z ↦ F (r, z)) hspatial hinv
  have hΓc : ContinuousWithinAt (fun r ↦ christoffelSecondKind (fun z ↦ F ((q r).1, z))
      (q r).2 (deriv c r)) K t :=
    (hΓ.comp_of_preimage_mem_nhdsWithin hq_cont.continuousWithinAt hq).clm_apply
      (hc.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  -- Match the difference with the stated coefficient near t, even at slab endpoints.
  have heq (r : ℝ) (hr : q r ∈ K ×ˢ W) (hxr : γ r ∈ (extChartAt I x).source)
      (hir : I.IsInteriorPoint (γ r)) : ricciAdaptedChartCoefficient g T γ x r =
      A r - christoffelSecondKind (fun z ↦ F ((q r).1, z)) (q r).2 (deriv c r) :=
    ricciAdaptedChartCoefficient_eq_squareTimeChartMetric hg hr.1 (hK r hr.1) htime hxr hir hr.2
      (hF_on.differentiableOn (by simp) (q r) hr)
  refine (hA.sub hΓc).congr_of_eventuallyEq ?_ (heq t ⟨ht, htW⟩ hx hγ_int)
  filter_upwards [hq, nhdsWithin_le_nhds hg_near, nhdsWithin_le_nhds hi_near]
    with r hr hxr hir
  exact heq r hr hxr hir

end TauCeti
