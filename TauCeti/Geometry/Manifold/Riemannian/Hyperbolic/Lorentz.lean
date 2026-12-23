/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Lorentz
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Lorentz transformations are isometries of hyperbolic space

Hyperbolic space is a finite-dimensional real inner product space `E` with the metric
`TauCeti.Manifold.hyperboloidGraphMetric`, induced from the Lorentz form of `ℝ × E` by the
parametrization `x ↦ (√(1 + ‖x‖²), x)` of the hyperboloid. A linear automorphism `L` of `ℝ × E`
which preserves the Minkowski square norm and the future cone maps the hyperboloid to itself, so it
induces an isometry of hyperbolic space (`TauCeti.Manifold.hyperboloidGraphIsometry`).

## Main definitions

* `TauCeti.Manifold.hyperboloidGraphIsometry`: the isometry of hyperbolic space induced by a Lorentz
  transformation preserving the future cone.

## Main results

* `TauCeti.Manifold.coe_parametrization_hyperboloidGraphIsometry`: on the hyperboloid the isometry
  is `L`.
* `TauCeti.Manifold.mfderiv_hyperboloidGraphIsometry_apply`: its differential is `L` on tangent
  hyperplanes.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the Lorentz group and the hyperboloid model).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : (ℝ × E) ≃L[ℝ] ℝ × E} (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
  (hL : MapsTo L (futureCone E) (futureCone E))

/-- A Lorentz transformation read on the graph of the hyperboloid. -/
private def graphMap (L : (ℝ × E) ≃L[ℝ] ℝ × E) (x : E) : E :=
  (L (Hyperboloid.parametrization x)).2

include hq hL in
private theorem coe_parametrization_graphMap (x : E) :
    (Hyperboloid.parametrization (graphMap L x) : ℝ × E) = L (Hyperboloid.parametrization x) := by
  let q : hyperboloid E := ⟨L (Hyperboloid.parametrization x),
    map_mem_hyperboloid (L := (L : (ℝ × E) →L[ℝ] ℝ × E)) hq hL
      (Hyperboloid.parametrization x).property⟩
  have h : graphMap L x = Hyperboloid.parametrization.symm q :=
    (Hyperboloid.parametrization_symm_apply q).symm
  rw [h, Homeomorph.apply_symm_apply]

private theorem contDiff_graphMap : ContDiff ℝ ∞ (graphMap L) := by
  have h : ContDiff ℝ ∞ fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E) := by
    simp only [Hyperboloid.coe_parametrization]
    exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity).prodMk contDiff_id
  exact contDiff_snd.comp (L.contDiff.comp h)

private theorem hasFDerivAt_graphMap (x : E) :
    HasFDerivAt (graphMap L) ((ContinuousLinearMap.snd ℝ ℝ E).comp
      ((L : (ℝ × E) →L[ℝ] ℝ × E).comp (Hyperboloid.tangentLift (Hyperboloid.parametrization x))))
      x :=
  hasFDerivAt_snd.comp x (L.hasFDerivAt.comp x (Hyperboloid.hasFDerivAt_parametrization x))

include hq hL in
private theorem fderiv_parametrization_graphMap (x v : E) :
    fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) (graphMap L x)
        (fderiv ℝ (graphMap L) x v) =
      L (fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) x v) := by
  have h1 := (Hyperboloid.hasFDerivAt_parametrization (graphMap L x)).comp x
    (hasFDerivAt_graphMap (L := L) x)
  have h2 := L.hasFDerivAt.comp x (Hyperboloid.hasFDerivAt_parametrization x)
  rw [(hasFDerivAt_graphMap x).fderiv, (Hyperboloid.hasFDerivAt_parametrization _).fderiv,
    (Hyperboloid.hasFDerivAt_parametrization _).fderiv]
  exact DFunLike.congr_fun (h1.unique
    (h2.congr_of_eventuallyEq (.of_forall (coe_parametrization_graphMap hq hL)))) v

include hq hL in
private theorem graphMap_symm_graphMap (x : E) : graphMap L.symm (graphMap L x) = x := by
  rw [graphMap, coe_parametrization_graphMap hq hL, L.symm_apply_apply,
    Hyperboloid.coe_parametrization]

include hq hL in
private theorem graphMap_graphMap_symm (x : E) : graphMap L (graphMap L.symm x) = x :=
  graphMap_symm_graphMap (L := L.symm) (fun v ↦ by rw [← hq, L.apply_symm_apply])
    (mapsTo_futureCone_symm hq hL) x

variable [FiniteDimensional ℝ E]

/-- `graphMap` on the metric copy of `E`. -/
private def graphMapWithMetric (L : (ℝ × E) ≃L[ℝ] ℝ × E) :
    WithMetric (hyperboloidGraphMetric E) → WithMetric (hyperboloidGraphMetric E) :=
  WithMetric.toWithMetric (hyperboloidGraphMetric E) ∘ (graphMap L ∘ WithMetric.ofWithMetric)

private theorem contMDiff_graphMapWithMetric :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (graphMapWithMetric L) :=
  WithMetric.contMDiff_toWithMetric.comp
    (contDiff_graphMap.contMDiff.comp WithMetric.contMDiff_ofWithMetric)

private theorem mfderiv_graphMapWithMetric_apply (x : WithMetric (hyperboloidGraphMetric E))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (graphMapWithMetric L) x v =
      fderiv ℝ (graphMap L) x.ofWithMetric v := by
  refine (WithMetric.mfderiv_toWithMetric_comp_ofWithMetric_apply
    (hyperboloidGraphMetric E) (u := graphMap L) x v).trans ?_
  rw [mfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `E` by definition
  rfl

include hq hL in
private theorem hyperboloidGraphMetric_inner_fderiv_graphMap (x v w : E) :
    (hyperboloidGraphMetric E).inner (graphMap L x) (fderiv ℝ (graphMap L) x v)
        (fderiv ℝ (graphMap L) x w) = (hyperboloidGraphMetric E).inner x v w := by
  refine (hyperboloidGraphMetric_inner_eq_lorentzForm _ _ _).trans
    (.trans ?_ (hyperboloidGraphMetric_inner_eq_lorentzForm _ _ _).symm)
  have hd := fderiv_parametrization_graphMap hq hL x
  -- `NormedSpace.fromTangentSpace` is the identity of `E` by definition
  exact (congrArg₂ (fun a b ↦ lorentzForm a b) (hd v) (hd w)).trans
    (lorentzForm_map_map (L := (L : (ℝ × E) →L[ℝ] ℝ × E)) hq _ _)

/-- **The isometry of hyperbolic space induced by a Lorentz transformation** `L` of `ℝ × E`
preserving the future cone. On the hyperboloid it is `L`, see
`TauCeti.Manifold.coe_parametrization_hyperboloidGraphIsometry`. -/
def hyperboloidGraphIsometry : Isom 𝓘(ℝ, E) (WithMetric (hyperboloidGraphMetric E)) where
  toFun := graphMapWithMetric L
  invFun := graphMapWithMetric L.symm
  left_inv x := WithMetric.ofWithMetric_injective (graphMap_symm_graphMap hq hL x.ofWithMetric)
  right_inv x := WithMetric.ofWithMetric_injective (graphMap_graphMap_symm hq hL x.ofWithMetric)
  contMDiff_toFun := contMDiff_graphMapWithMetric
  contMDiff_invFun := contMDiff_graphMapWithMetric
  inner_mfderiv' x v w := by
    have h := hyperboloidGraphMetric_inner_fderiv_graphMap hq hL x.ofWithMetric v w
    have hd := mfderiv_graphMapWithMetric_apply (L := L) x
    rw [WithMetric.inner_def, WithMetric.inner_def]
    simp only [WithMetric.mfderiv_ofWithMetric_apply]
    -- the tangent spaces of `E` and of its metric copy are `E` by definition
    exact (congrArg₂ (fun a b : E ↦ (hyperboloidGraphMetric E).inner (graphMap L _) a b)
      (hd v) (hd w)).trans h

@[simp]
theorem ofWithMetric_hyperboloidGraphIsometry (x : WithMetric (hyperboloidGraphMetric E)) :
    (hyperboloidGraphIsometry hq hL x).ofWithMetric =
      (L (Hyperboloid.parametrization x.ofWithMetric)).2 :=
  (rfl)

/-- **On the hyperboloid, the isometry induced by `L` is `L`.** -/
theorem coe_parametrization_hyperboloidGraphIsometry
    (x : WithMetric (hyperboloidGraphMetric E)) :
    (Hyperboloid.parametrization (hyperboloidGraphIsometry hq hL x).ofWithMetric : ℝ × E) =
      L (Hyperboloid.parametrization x.ofWithMetric) :=
  coe_parametrization_graphMap hq hL _

/-- The differential of the isometry induced by `L` is `L` on tangent hyperplanes of the
hyperboloid, read on `E`. -/
theorem mfderiv_hyperboloidGraphIsometry_apply (x : WithMetric (hyperboloidGraphMetric E))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hyperboloidGraphIsometry hq hL) x v =
      (L (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric) v)).2 := by
  refine (mfderiv_graphMapWithMetric_apply x v).trans ?_
  rw [(hasFDerivAt_graphMap _).fderiv]
  -- evaluate the composite; the tangent spaces of `E` are `E` by definition
  rfl

end TauCeti.Manifold
