/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Adjoining a constant parameter to the Floer target

For Floer data depending on a parameter `a : P`, domain point `z : D`, and target point `x : F`,
lift a solution `u` to `z ↦ ((a, 0), u z)`. On the enlarged target `(P × P) × F` the almost complex
structure rotates the parameter pair by a quarter turn and acts on `F` by the original structure.
The perturbing one-form has zero parameter component. Both fields retain their order of
differentiability on the preimage of the original data window.

In real coordinates `D = ℝ × ℝ` this construction is used for the mean-value inequality over
a compact parameter window and for convergence of derivatives along converging parameters.
-/

public section

open ContinuousLinearMap Set

namespace TauCeti.Floer

variable {D P F : Type*}

section

variable [SeminormedAddCommGroup D] [NormedSpace ℝ D] [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The point of `(P × D) × F` read off from a point `(z, ((a, b), x))`: the parameter `a`,
the domain point `z` and the target point `x`. -/
noncomputable def augmentedPoint :
    D × ((P × P) × F) →L[ℝ] (P × D) × F :=
  ((fst ℝ P P ∘L fst ℝ (P × P) F ∘L snd ℝ D _).prod (fst ℝ D _)).prod
    (snd ℝ (P × P) F ∘L snd ℝ D _)

/-- `augmentedPoint` keeps the first parameter coordinate, the domain point and the target
point. -/
@[simp]
theorem augmentedPoint_apply (z : D) (a b : P) (x : F) :
    augmentedPoint (z, ((a, b), x)) = ((a, z), x) := (rfl)

/-- The structure on `(P × P) × F` adjoining the parameter: the standard structure
`(a, b) ↦ (-b, a)` on `P × P` and `J` on `F`. -/
noncomputable def augmentedJ (J : (P × D) × F → F →L[ℝ] F)
    (q : D × ((P × P) × F)) : (P × P) × F →L[ℝ] (P × P) × F :=
  ContinuousLinearMap.prodMapL ℝ (P × P) (P × P) F F
    (⟨(AlmostComplexStructure.product P).toLinearMap, continuous_snd.neg.prodMk continuous_fst⟩,
      J (augmentedPoint q))

/-- The adjoined structure rotates the parameter block and applies `J` on `F`. -/
@[simp]
theorem augmentedJ_apply (J : (P × D) × F → F →L[ℝ] F)
    (q : D × ((P × P) × F)) (ζ : (P × P) × F) :
    augmentedJ J q ζ = ((-ζ.1.2, ζ.1.1), J (augmentedPoint q) ζ.2) :=
  Prod.ext (AlmostComplexStructure.product_apply ζ.1) rfl

/-- The one-form with values in `(P × P) × F` adjoining the parameter. -/
noncomputable def augmentedX (X : (P × D) × F → D →L[ℝ] F)
    (q : D × ((P × P) × F)) : D →L[ℝ] (P × P) × F :=
  ContinuousLinearMap.inr ℝ (P × P) F ∘L X (augmentedPoint q)

/-- The adjoined one-form has no component in the parameter block. -/
@[simp]
theorem augmentedX_apply (X : (P × D) × F → D →L[ℝ] F)
    (q : D × ((P × P) × F)) (v : D) :
    augmentedX X q v = (0, X (augmentedPoint q) v) := (rfl)

end

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The adjoined structure is as regular as `J`. -/
theorem contDiffOn_augmentedJ {J : (P × D) × F → F →L[ℝ] F}
    {W : Set ((P × D) × F)} {n : WithTop ℕ∞} (hJ : ContDiffOn ℝ n J W) :
    ContDiffOn ℝ n (augmentedJ J) (augmentedPoint ⁻¹' W) :=
  (ContinuousLinearMap.prodMapL ℝ (P × P) (P × P) F F).contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk (hJ.comp
      (augmentedPoint (D := D) (P := P) (F := F)).contDiff.contDiffOn (mapsTo_preimage _ _)))

/-- The adjoined one-form is as regular as `X`. -/
theorem contDiffOn_augmentedX {X : (P × D) × F → D →L[ℝ] F}
    {W : Set ((P × D) × F)} {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) :
    ContDiffOn ℝ n (augmentedX X) (augmentedPoint ⁻¹' W) :=
  contDiffOn_const.clm_comp
    (hX.comp (augmentedPoint (D := D) (P := P) (F := F)).contDiff.contDiffOn (mapsTo_preimage _ _))

end TauCeti.Floer
