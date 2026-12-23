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

/-!
# Lorentz transformations are isometries of hyperbolic space

Hyperbolic space is a finite-dimensional real inner product space `E` with the metric
`TauCeti.Manifold.hyperboloidGraphMetric`, induced from the Lorentz form of `ℝ × E` by the
parametrization `x ↦ (√(1 + ‖x‖²), x)` of the hyperboloid. An orthochronous isometry `g` of the
Minkowski form, that is one which preserves the future cone, maps the hyperboloid to itself, so it
induces an isometry of hyperbolic space (`TauCeti.Manifold.hyperboloidGraphIsometry`).

## Main definitions

* `TauCeti.Manifold.hyperboloidGraphIsometry`: the homomorphism from the orthochronous isometries of
  the Minkowski form to the isometries of hyperbolic space.

## Main results

* `TauCeti.Manifold.coe_parametrization_hyperboloidGraphIsometry`: on the hyperboloid the isometry
  is `g`.
* `TauCeti.Manifold.mfderiv_hyperboloidGraphIsometry_apply`: its differential is `g` on tangent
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
  (g : (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E)))

/-- An orthochronous isometry read on the graph of the hyperboloid. -/
private def graphMap (x : E) : E :=
  ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization x)).2

private theorem coe_parametrization_graphMap (x : E) :
    (Hyperboloid.parametrization (graphMap g x) : ℝ × E) =
      (g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization x) := by
  let q : hyperboloid E := ⟨(g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization x),
    map_mem_hyperboloid_of_mem_orthochronousSubgroup g.property
      (Hyperboloid.parametrization x).property⟩
  have h : graphMap g x = Hyperboloid.parametrization.symm q :=
    (Hyperboloid.parametrization_symm_apply q).symm
  rw [h, Homeomorph.apply_symm_apply]

private theorem graphMap_one (x : E) :
    graphMap (1 : (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E))) x = x := by
  rw [graphMap, Subgroup.coe_one, Subgroup.coe_one, one_apply_eq_self,
    Hyperboloid.coe_parametrization]

private theorem graphMap_mul (h : (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E)))
    (x : E) : graphMap (g * h) x = graphMap g (graphMap h x) := by
  rw [graphMap, graphMap, coe_parametrization_graphMap, Subgroup.coe_mul, Subgroup.coe_mul,
    mul_apply_eq_comp]

private theorem graphMap_inv_graphMap (x : E) : graphMap g⁻¹ (graphMap g x) = x := by
  rw [← graphMap_mul, inv_mul_cancel, graphMap_one]

private theorem graphMap_graphMap_inv (x : E) : graphMap g (graphMap g⁻¹ x) = x := by
  simpa only [inv_inv] using graphMap_inv_graphMap g⁻¹ x

variable [FiniteDimensional ℝ E]

private theorem contDiff_graphMap : ContDiff ℝ ∞ (graphMap g) :=
  contDiff_snd.comp ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toContinuousLinearEquiv.contDiff.comp
    Hyperboloid.contDiff_parametrization)

private theorem hasFDerivAt_parametrization_comp (x : E) :
    HasFDerivAt (fun y : E ↦ (g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization y))
      (((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toContinuousLinearEquiv : (ℝ × E) →L[ℝ] ℝ × E).comp
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x))) x :=
  (g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toContinuousLinearEquiv.hasFDerivAt.comp x
    (Hyperboloid.hasFDerivAt_parametrization x)

private theorem hasFDerivAt_graphMap (x : E) :
    HasFDerivAt (graphMap g) ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toContinuousLinearEquiv : (ℝ × E) →L[ℝ] ℝ × E).comp
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x)))) x :=
  hasFDerivAt_snd.comp x (hasFDerivAt_parametrization_comp g x)

private theorem fderiv_parametrization_graphMap (x v : E) :
    fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) (graphMap g x)
        (fderiv ℝ (graphMap g) x v) =
      (g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E)
        (fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) x v) := by
  have h := (Hyperboloid.hasFDerivAt_parametrization (graphMap g x)).comp x
    (hasFDerivAt_graphMap g x)
  rw [(hasFDerivAt_graphMap g x).fderiv, (Hyperboloid.hasFDerivAt_parametrization _).fderiv,
    (Hyperboloid.hasFDerivAt_parametrization _).fderiv]
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_parametrization_comp g x).congr_of_eventuallyEq
    (.of_forall (coe_parametrization_graphMap g)))) v

/-- `graphMap` on the metric copy of `E`. -/
private def graphMapWithMetric :
    WithMetric (hyperboloidGraphMetric E) → WithMetric (hyperboloidGraphMetric E) :=
  WithMetric.toWithMetric (hyperboloidGraphMetric E) ∘ (graphMap g ∘ WithMetric.ofWithMetric)

private theorem contMDiff_graphMapWithMetric :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (graphMapWithMetric g) :=
  WithMetric.contMDiff_toWithMetric.comp
    ((contDiff_graphMap g).contMDiff.comp WithMetric.contMDiff_ofWithMetric)

private theorem mfderiv_graphMapWithMetric_apply (x : WithMetric (hyperboloidGraphMetric E))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (graphMapWithMetric g) x v =
      fderiv ℝ (graphMap g) x.ofWithMetric v := by
  refine (WithMetric.mfderiv_toWithMetric_comp_ofWithMetric_apply
    (hyperboloidGraphMetric E) (u := graphMap g) x v).trans ?_
  rw [mfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `E` by definition
  rfl

private theorem hyperboloidGraphMetric_inner_fderiv_graphMap (x v w : E) :
    (hyperboloidGraphMetric E).inner (graphMap g x) (fderiv ℝ (graphMap g) x v)
        (fderiv ℝ (graphMap g) x w) = (hyperboloidGraphMetric E).inner x v w := by
  refine (hyperboloidGraphMetric_inner_eq_lorentzForm _ _ _).trans
    (.trans ?_ (hyperboloidGraphMetric_inner_eq_lorentzForm _ _ _).symm)
  have hd := fderiv_parametrization_graphMap g x
  have hg (a b : ℝ × E) : lorentzForm ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) a)
      ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) b) = lorentzForm a b := by
    simpa only [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply] using
      LinearMap.isometryGroup_map_app (minkowskiForm E) g.val a b
  -- `NormedSpace.fromTangentSpace` is the identity of `E` by definition
  exact (congrArg₂ (fun a b ↦ lorentzForm a b) (hd v) (hd w)).trans (hg _ _)

/-- `graphMapWithMetric` as an isometry. -/
private def graphIsometry : Isom 𝓘(ℝ, E) (WithMetric (hyperboloidGraphMetric E)) where
  toFun := graphMapWithMetric g
  invFun := graphMapWithMetric g⁻¹
  left_inv x := WithMetric.ofWithMetric_injective (graphMap_inv_graphMap g x.ofWithMetric)
  right_inv x := WithMetric.ofWithMetric_injective (graphMap_graphMap_inv g x.ofWithMetric)
  contMDiff_toFun := contMDiff_graphMapWithMetric g
  contMDiff_invFun := contMDiff_graphMapWithMetric g⁻¹
  inner_mfderiv' x v w := by
    have h := hyperboloidGraphMetric_inner_fderiv_graphMap g x.ofWithMetric v w
    have hd := mfderiv_graphMapWithMetric_apply g x
    rw [WithMetric.inner_def, WithMetric.inner_def]
    simp only [WithMetric.mfderiv_ofWithMetric_apply]
    -- the tangent spaces of `E` and of its metric copy are `E` by definition
    exact (congrArg₂ (fun a b : E ↦ (hyperboloidGraphMetric E).inner (graphMap g _) a b)
      (hd v) (hd w)).trans h

/-- **The isometry of hyperbolic space induced by an orthochronous isometry** `g` of the Minkowski
form, as a group homomorphism. On the hyperboloid the isometry is `g`, see
`TauCeti.Manifold.coe_parametrization_hyperboloidGraphIsometry`. -/
def hyperboloidGraphIsometry :
    (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E)) →*
      Isom 𝓘(ℝ, E) (WithMetric (hyperboloidGraphMetric E)) where
  toFun g := graphIsometry g
  map_one' := RiemannianIsometry.ext fun x ↦ by
    rw [RiemannianIsometry.one_apply]
    exact WithMetric.ofWithMetric_injective (graphMap_one x.ofWithMetric)
  map_mul' g h := RiemannianIsometry.ext fun x ↦ by
    rw [RiemannianIsometry.mul_apply]
    exact WithMetric.ofWithMetric_injective (graphMap_mul g h x.ofWithMetric)

@[simp]
theorem ofWithMetric_hyperboloidGraphIsometry (x : WithMetric (hyperboloidGraphMetric E)) :
    (hyperboloidGraphIsometry g x).ofWithMetric =
      ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization x.ofWithMetric)).2 :=
  (rfl)

/-- **On the hyperboloid, the isometry induced by `g` is `g`.** -/
theorem coe_parametrization_hyperboloidGraphIsometry
    (x : WithMetric (hyperboloidGraphMetric E)) :
    (Hyperboloid.parametrization (hyperboloidGraphIsometry g x).ofWithMetric : ℝ × E) =
      (g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (Hyperboloid.parametrization x.ofWithMetric) :=
  coe_parametrization_graphMap g _

/-- The differential of the isometry induced by `g` is `g` on tangent hyperplanes of the
hyperboloid, read on `E`. -/
theorem mfderiv_hyperboloidGraphIsometry_apply (x : WithMetric (hyperboloidGraphMetric E))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hyperboloidGraphIsometry g) x v =
      ((g.val : (ℝ × E) ≃ₗ[ℝ] ℝ × E)
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric) v)).2 := by
  refine (mfderiv_graphMapWithMetric_apply g x v).trans ?_
  rw [(hasFDerivAt_graphMap g _).fderiv]
  -- evaluate the composite; the tangent spaces of `E` are `E` by definition
  rfl

end TauCeti.Manifold
