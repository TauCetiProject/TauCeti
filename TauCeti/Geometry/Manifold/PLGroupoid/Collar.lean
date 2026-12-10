/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Chart
public import TauCeti.Geometry.Manifold.PLGroupoid.Transport

/-!
# PL structure in collar coordinates

The collar identification of the half-space with boundary and inward-normal
coordinates is linear when read through the models. Consequently the existing
collar charted space transports a PL atlas to a PL atlas over the product model.
This is local product-coordinate structure; global PL collars and gluing still
require further work.
-/

public section

noncomputable section

open Function Set
open scoped Manifold

namespace TauCeti

/-- The standard collar identification is PL in the product and half-space models. -/
theorem isPLOn_collarDiffeomorph (n : ℕ) :
    IsPLOn ((𝓡∂ (n + 1)) ∘ EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n ∘
      ((𝓡 n).prod (𝓡∂ 1)).symm) (range ((𝓡 n).prod (𝓡∂ 1))) := by
  refine (isPLOn_continuousAffineMap
    (EuclideanHalfSpace.collarAmbientEquiv n : _ →L[ℝ] _).toContinuousAffineMap _).congr ?_
  rintro x ⟨p, rfl⟩
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  exact EuclideanHalfSpace.model_collarDiffeomorph n p

/-- The inverse collar identification is PL in the half-space and product models. -/
theorem isPLOn_collarDiffeomorph_symm (n : ℕ) :
    IsPLOn (((𝓡 n).prod (𝓡∂ 1)) ∘
      (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm ∘ (𝓡∂ (n + 1)).symm)
      (range (𝓡∂ (n + 1))) := by
  refine (isPLOn_continuousAffineMap
    ((EuclideanHalfSpace.collarAmbientEquiv n).symm : _ →L[ℝ] _).toContinuousAffineMap _).congr ?_
  rintro x ⟨y, rfl⟩
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  have h := EuclideanHalfSpace.model_collarDiffeomorph n (k := ⊤)
    ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm y)
  simpa only [Diffeomorph.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe] using
    (congrArg (EuclideanHalfSpace.collarAmbientEquiv n).symm h).symm

/-- A PL half-space atlas remains PL in the existing collar product coordinates.

The charted-space argument is explicit, as in the smooth collar atlas theorem:
the manifold already has its original half-space atlas, and the product model
uses Mathlib's model type tag. -/
theorem hasGroupoid_PLGroupoid_collarChartedSpace (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [HasGroupoid M (PLGroupoid (𝓡∂ (n + 1)))] :
    @HasGroupoid (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) _ M _
      (collarChartedSpace n M) (PLGroupoid ((𝓡 n).prod (𝓡∂ 1))) := by
  rw [collarChartedSpace_eq_chartedSpaceComp]
  exact Homeomorph.hasGroupoid_PLGroupoid_chartedSpaceComp
    (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm.toHomeomorph
    (isPLOn_collarDiffeomorph_symm n) (isPLOn_collarDiffeomorph n) M

end TauCeti
