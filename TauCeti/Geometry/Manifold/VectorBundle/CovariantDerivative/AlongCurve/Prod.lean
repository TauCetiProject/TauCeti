/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Covariant differentiation along product curves

The canonical tangent trivialization of a product reads tangent fields factor by factor.
For the product Riemannian metric the Levi-Civita connection therefore splits along arbitrary
curves. The same formula splits the covariant acceleration of a product curve.

* `tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection`: covariant differentiation
  commutes with the projections of a curve into a product and of its tangent field.
* `tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection`: the projected accelerations
  are the components of the product acceleration.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Chapter 5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Module Set VectorField
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

variable
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]

variable {γ : ℝ → M} {δ : ℝ → N} {s : Set ℝ} {t : ℝ}
  {V : ∀ r, TangentSpace I (γ r)} {W : ∀ r, TangentSpace J (δ r)}

variable
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- On the product Riemannian metric, the covariant derivative within a parameter set
is the pair of the two covariant derivatives. The vector fields can vary along both curves. -/
theorem tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection_prod
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t)
    (hδ : MDifferentiableWithinAt 𝓘(ℝ) J δ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := F) δ W (δ t)) s t) :
    tangentSpaceProdEquiv (γ t, δ t)
      (alongCurveWithin (leviCivitaConnection (I.prod J) (M × N)) (fun r ↦ (γ r, δ r))
        (fun r ↦ (tangentSpaceProdEquiv (γ r, δ r)).symm (V r, W r)) s t) =
      (alongCurveWithin (leviCivitaConnection I M) γ V s t,
        alongCurveWithin (leviCivitaConnection J N) δ W s t) := by
  by_cases hs : UniqueDiffWithinAt ℝ s t
  swap
  · simp only [alongCurveWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_zero_of_not_uniqueDiffWithinAt hs, map_zero, add_zero]
    exact Prod.mk_zero_zero.symm
  have hcoord := sectionCoord_prod_eventuallyEq (V := V) (W := W)
    hγ.continuousWithinAt hδ.continuousWithinAt
  have hVprod := (hV.hasDerivWithinAt.prodMk hW.hasDerivWithinAt).congr_of_eventuallyEq
    hcoord (sectionCoord_prod_apply (mem_chart_source (ModelProd H G) (γ t, δ t)))
  have hγ' := hasMFDerivWithinAt_curveVelocityWithin hγ
  have hδ' := hasMFDerivWithinAt_curveVelocityWithin hδ
  have hu := hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source _ _)) hγ'
  have hv := hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := J) (mem_chart_source _ _)) hδ'
  have hchart : derivWithin (extChartAt (I.prod J) (γ t, δ t) ∘ fun r ↦ (γ r, δ r)) s t =
      (derivWithin (extChartAt I (γ t) ∘ γ) s t,
        derivWithin (extChartAt J (δ t) ∘ δ) s t) := by
    simp only [Function.comp_def, extChartAt_prod_apply]
    exact ((hu.differentiableWithinAt.hasDerivWithinAt.prodMk
      hv.differentiableWithinAt.hasDerivWithinAt).derivWithin hs)
  rw [tangentSpaceProdEquiv_apply (I := I) (J := J)]
  simp only [alongCurveWithin_apply, symmL_trivializationAt_self,
    alongCurveInChartWithin_apply, hVprod.derivWithin hs, hchart, sectionCoord_apply,
    continuousLinearMapAt_trivializationAt_self]
  rw [tangentSpaceProdEquiv_symm_apply (I := I) (J := J) (γ t, δ t) (V t, W t)]
  have hprod := christoffelMap_leviCivitaConnection_prod (I := I) (J := J) (γ t, δ t) (V t, W t)
    (derivWithin (extChartAt I (γ t) ∘ γ) s t, derivWithin (extChartAt J (δ t) ∘ δ) s t)
  have hsum := congrArg (fun z : E × F ↦
    (derivWithin (sectionCoord ℝ (F := E) γ V (γ t)) s t,
      derivWithin (sectionCoord ℝ (F := F) δ W (δ t)) s t) + z) hprod
  rw [Prod.mk_add_mk] at hsum
  -- At the chart centers the tangent-space fibers use the model-space operations.
  exact hsum

/-- Covariant differentiation along a product curve splits into the two factor derivatives. -/
theorem tangentSpaceProdEquiv_alongCurve_leviCivitaConnection_prod
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hδ : MDifferentiableAt 𝓘(ℝ) J δ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := F) δ W (δ t)) t) :
    tangentSpaceProdEquiv (γ t, δ t)
      (alongCurve (leviCivitaConnection (I.prod J) (M × N)) (fun r ↦ (γ r, δ r))
        (fun r ↦ (tangentSpaceProdEquiv (γ r, δ r)).symm (V r, W r)) t) =
      (alongCurve (leviCivitaConnection I M) γ V t,
        alongCurve (leviCivitaConnection J N) δ W t) := by
  simpa only [alongCurveWithin_univ] using
    tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection_prod
      (s := Set.univ) (t := t) hγ.mdifferentiableWithinAt
      hδ.mdifferentiableWithinAt hV.differentiableWithinAt hW.differentiableWithinAt

/-- Projecting a covariant derivative along a curve into a product gives the derivatives of
the projected fields along the projected curves. -/
theorem tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection {η : ℝ → M × N}
    {Q : ∀ r, TangentSpace (I.prod J) (η r)}
    (hη : MDifferentiableWithinAt 𝓘(ℝ) (I.prod J) η s t)
    (hQ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E × F) η Q (η t)) s t) :
    tangentSpaceProdEquiv (η t) (alongCurveWithin (leviCivitaConnection (I.prod J) (M × N))
        η Q s t) =
      (alongCurveWithin (leviCivitaConnection I M) (Prod.fst ∘ η)
          (fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).1) s t,
        alongCurveWithin (leviCivitaConnection J N) (Prod.snd ∘ η)
          (fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).2) s t) := by
  let α := Prod.fst ∘ η
  let β := Prod.snd ∘ η
  let U := fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).1
  let Z := fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).2
  have hα : MDifferentiableWithinAt 𝓘(ℝ) I α s t := hη.fst
  have hβ : MDifferentiableWithinAt 𝓘(ℝ) J β s t := hη.snd
  have hpair := sectionCoord_prod_eventuallyEq (V := U) (W := Z)
    hα.continuousWithinAt hβ.continuousWithinAt
  have hcenter := sectionCoord_prod_apply (V := U) (W := Z)
    (mem_chart_source (ModelProd H G) (α t, β t))
  simp only [U, Z, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at hpair hcenter
  have hdiff := hQ.congr_of_eventuallyEq hpair.symm hcenter.symm
  have hU : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) α U (α t)) s t := hdiff.fst
  have hZ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := F) β Z (β t)) s t := hdiff.snd
  have h :=
    tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection_prod
      (V := U) (W := Z) hα hβ hU hZ
  simp only [U, Z, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- The unrestricted covariant derivative commutes with the two product projections. -/
theorem tangentSpaceProdEquiv_alongCurve_leviCivitaConnection {η : ℝ → M × N}
    {Q : ∀ r, TangentSpace (I.prod J) (η r)}
    (hη : MDifferentiableAt 𝓘(ℝ) (I.prod J) η t)
    (hQ : DifferentiableAt ℝ (sectionCoord ℝ (F := E × F) η Q (η t)) t) :
    tangentSpaceProdEquiv (η t) (alongCurve (leviCivitaConnection (I.prod J) (M × N)) η Q t) =
      (alongCurve (leviCivitaConnection I M) (Prod.fst ∘ η)
          (fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).1) t,
        alongCurve (leviCivitaConnection J N) (Prod.snd ∘ η)
          (fun r ↦ (tangentSpaceProdEquiv (η r) (Q r)).2) t) := by
  simpa only [alongCurveWithin_univ] using
    tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection
      (s := Set.univ) hη.mdifferentiableWithinAt hQ.differentiableWithinAt

/-- The covariant acceleration of a `C²` product curve within a parameter set splits into its two
factor accelerations. -/
theorem tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection_prod
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) (hδ : ContMDiffOn 𝓘(ℝ) J 2 δ s) :
    tangentSpaceProdEquiv (γ t, δ t)
      (accelerationWithin (leviCivitaConnection (I.prod J) (M × N)) (fun r ↦ (γ r, δ r)) s t) =
      (accelerationWithin (leviCivitaConnection I M) γ s t,
        accelerationWithin (leviCivitaConnection J N) δ s t) := by
  have hγd := hγ.mdifferentiableOn two_ne_zero
  have hδd := hδ.mdifferentiableOn two_ne_zero
  have hv r (hr : r ∈ s) := ((tangentSpaceProdEquiv (I := I) (J := J) (γ r, δ r)).symm_apply_eq.mpr
    (tangentSpaceProdEquiv_curveVelocityWithin ((hγd r hr).prodMk (hδd r hr))).symm).symm
  have hcongr := alongCurveWithin_congr (leviCivitaConnection (I.prod J) (M × N))
    (fun r ↦ (γ r, δ r)) (curveVelocityWithin (I.prod J) (fun r ↦ (γ r, δ r)) s)
    (eventually_mem_nhdsWithin.mono hv) (hv t ht)
  rw [accelerationWithin_def, hcongr, accelerationWithin_def, accelerationWithin_def]
  exact tangentSpaceProdEquiv_alongCurveWithin_leviCivitaConnection_prod
    (hγd t ht) (hδd t ht)
    (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
      (FiberBundle.mem_baseSet_trivializationAt' (γ t)))
    (differentiableWithinAt_sectionCoord_curveVelocityWithin δ hs hδ ht
      (FiberBundle.mem_baseSet_trivializationAt' (δ t)))

/-- The unrestricted acceleration of a `C²` product curve is the pair of the two accelerations. -/
theorem tangentSpaceProdEquiv_acceleration_leviCivitaConnection_prod
    (hγ : ContMDiff 𝓘(ℝ) I 2 γ) (hδ : ContMDiff 𝓘(ℝ) J 2 δ) :
    tangentSpaceProdEquiv (γ t, δ t)
      (acceleration (leviCivitaConnection (I.prod J) (M × N)) (fun r ↦ (γ r, δ r)) t) =
      (acceleration (leviCivitaConnection I M) γ t,
        acceleration (leviCivitaConnection J N) δ t) := by
  simpa only [accelerationWithin_univ] using
    tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection_prod
      uniqueDiffOn_univ (mem_univ t) hγ.contMDiffOn hδ.contMDiffOn

/-- The components of the covariant acceleration of a product-valued curve are the accelerations
of its projections. -/
theorem tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection {η : ℝ → M × N}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (hη : ContMDiffOn 𝓘(ℝ) (I.prod J) 2 η s) :
    tangentSpaceProdEquiv (η t)
        (accelerationWithin (leviCivitaConnection (I.prod J) (M × N)) η s t) =
      (accelerationWithin (leviCivitaConnection I M) (Prod.fst ∘ η) s t,
        accelerationWithin (leviCivitaConnection J N) (Prod.snd ∘ η) s t) :=
  tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection_prod hs ht
    (contMDiff_fst.comp_contMDiffOn hη) (contMDiff_snd.comp_contMDiffOn hη)

/-- The unrestricted acceleration commutes with the two product projections. -/
theorem tangentSpaceProdEquiv_acceleration_leviCivitaConnection {η : ℝ → M × N}
    (hη : ContMDiff 𝓘(ℝ) (I.prod J) 2 η) :
    tangentSpaceProdEquiv (η t)
        (acceleration (leviCivitaConnection (I.prod J) (M × N)) η t) =
      (acceleration (leviCivitaConnection I M) (Prod.fst ∘ η) t,
        acceleration (leviCivitaConnection J N) (Prod.snd ∘ η) t) :=
  tangentSpaceProdEquiv_acceleration_leviCivitaConnection_prod
    (contMDiff_fst.comp hη) (contMDiff_snd.comp hη)

end TauCeti.Manifold
