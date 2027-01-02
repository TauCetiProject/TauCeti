/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Transition

/-!
# Field families in cotangent coordinates

Joint smoothness in the parameter includes the derivatives of the transition
itself. Vertical derivatives keep the parameter fixed. Both the difference
support of two phase sections in common charts and the support of a tangent
variation are intrinsic. In particular a common compact bound can be used on
both sides of the transition.
-/

public section

noncomputable section

namespace TauCeti

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [TopologicalSpace X] (e : X → OpenPartialHomeomorph E F) (r : X → ℝ)
  {z : X → E × StrongDual ℝ E}

/-- A base-dependent cotangent transition with nonzero scale and dense inverse
derivative range preserves the closed support of the difference of two sections. -/
theorem tsupport_sub_cotangentPointTransform
    (hd : ∀ x, DenseRange (fderiv ℝ (e x).symm (e x (z x).1)))
    (hz : ∀ x, (z x).1 ∈ (e x).source) {w : X → E × StrongDual ℝ E}
    (hw : ∀ x, (w x).1 ∈ (e x).source) (hr : ∀ x, r x ≠ 0) :
    tsupport (fun x ↦ cotangentPointTransform (e x) (e x).symm (r x) (z x) -
      cotangentPointTransform (e x) (e x).symm (r x) (w x)) = tsupport (z - w) := by
  apply congrArg closure
  ext x
  simp only [Function.mem_support, Pi.sub_apply, Ne, sub_eq_zero]
  exact not_congr ((e x).cotangentPointTransform_inj (hr x) (hz x) (hw x) (hd x))

/-- The derivative of a cotangent transition preserves the closed support of a variation. -/
theorem tsupport_fderiv_cotangentPointTransform
    (he : ∀ x, DifferentiableAt ℝ (e x) (z x).1)
    (hg : ∀ x, DifferentiableAt ℝ (e x).symm (e x (z x).1))
    (hA : ∀ x, DifferentiableAt ℝ (fderiv ℝ (e x).symm) (e x (z x).1))
    (hz : ∀ x, (z x).1 ∈ (e x).source) (hr : ∀ x, r x ≠ 0)
    (v : X → E × StrongDual ℝ E) :
    tsupport (fun x ↦ fderiv ℝ (cotangentPointTransform (e x) (e x).symm (r x))
      (z x) (v x)) = tsupport v := by
  apply congrArg closure
  ext x
  have hi := (e x).isInvertible_fderiv_cotangentPointTransform (r x) (hr x)
    (z := z x) (hz x) (he x) (hg x) (hA x)
  simp only [Function.mem_support, Ne, map_eq_zero_iff _ hi.bijective.1]

end TauCeti
