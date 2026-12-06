/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Prod

/-!
# Geodesics of product Riemannian manifolds

A curve in a product Riemannian manifold is a geodesic exactly when its two components
are geodesics with the same parameter. This also holds within a parameter set.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold TauCeti

namespace TauCeti.Manifold

variable
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]

variable
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

variable {γ : ℝ → M} {δ : ℝ → N} {s : Set ℝ}

/-- A product curve is a geodesic on a parameter set exactly when each of its factors is. -/
theorem isGeodesicCurveOn_prod_iff :
    IsGeodesicCurveOn (I.prod J) (fun r ↦ (γ r, δ r)) s ↔
      IsGeodesicCurveOn I γ s ∧ IsGeodesicCurveOn J δ s := by
  constructor
  · intro h
    have hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s := contMDiff_fst.comp_contMDiffOn h.contMDiffOn
    have hδ : ContMDiffOn 𝓘(ℝ) J 2 δ s := contMDiff_snd.comp_contMDiffOn h.contMDiffOn
    have hzero r (hr : r ∈ s) := tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection_prod
      h.uniqueDiffOn hr hγ hδ
    have hpair r (hr : r ∈ s) := (hzero r hr).symm.trans
      (by rw [h.accelerationWithin_eq_zero r hr, map_zero])
    exact ⟨⟨h.uniqueDiffOn, hγ, fun r hr ↦ congrArg Prod.fst (hpair r hr)⟩,
      ⟨h.uniqueDiffOn, hδ, fun r hr ↦ congrArg Prod.snd (hpair r hr)⟩⟩
  · rintro ⟨hγ, hδ⟩
    refine ⟨hγ.uniqueDiffOn, hγ.contMDiffOn.prodMk hδ.contMDiffOn, fun r hr ↦ ?_⟩
    apply (tangentSpaceProdEquiv (γ r, δ r)).injective
    rw [map_zero, tangentSpaceProdEquiv_accelerationWithin_leviCivitaConnection_prod
      hγ.uniqueDiffOn hr hγ.contMDiffOn hδ.contMDiffOn, hγ.accelerationWithin_eq_zero r hr,
      hδ.accelerationWithin_eq_zero r hr]
    exact Prod.mk_zero_zero.symm

/-- On the whole real line, a product of curves is a geodesic exactly when both factors are. -/
theorem isGeodesicCurve_prod_iff :
    IsGeodesicCurve (I.prod J) (fun r ↦ (γ r, δ r)) ↔
      IsGeodesicCurve I γ ∧ IsGeodesicCurve J δ := by
  simpa only [isGeodesicCurveOn_univ] using
    isGeodesicCurveOn_prod_iff (I := I) (J := J) (γ := γ) (δ := δ) (s := univ)

end TauCeti.Manifold
