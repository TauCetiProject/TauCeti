/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Transition
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations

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

open scoped ContDiff

namespace TauCeti

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parameter can include both the spatial coordinate and a variation parameter. -/
theorem contDiffAt_cotangentPointTransform_family [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : ℕ∞ω} {x : X} {f : X → E → F} {g : X → F → E}
    {z : X → E × StrongDual ℝ E} {r : X → ℝ}
    (hz : ContDiffAt ℝ m z x) (hr : ContDiffAt ℝ m r x)
    (hf : ContDiffAt ℝ m (Function.uncurry f) (x, (z x).1))
    (hg : ContDiffAt ℝ n (Function.uncurry g) (x, f x (z x).1)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y ↦ cotangentPointTransform (f y) (g y) (r y) (z y)) x := by
  have hQ : ContDiffAt ℝ m (fun y ↦ f y (z y).1) x :=
    ContDiffAt.comp (g := Function.uncurry f) (f := fun y ↦ (y, (z y).1)) x hf
      (contDiffAt_id.prodMk hz.fst)
  exact hQ.prodMk (hr.smul (hz.snd.clm_comp (hg.fderiv hQ hmn)))

/-- Dense range of the inverse derivative is enough to recover a momentum.
This does not require differentiability of the forward chart. -/
theorem cotangentPointTransform_eq_iff (e : OpenPartialHomeomorph E F)
    {r : ℝ} (hr : r ≠ 0) {u v : E × StrongDual ℝ E} (hu : u.1 ∈ e.source)
    (hv : v.1 ∈ e.source) (hd : DenseRange (fderiv ℝ e.symm (e u.1))) :
    cotangentPointTransform e e.symm r u = cotangentPointTransform e e.symm r v ↔ u = v := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have he := congrArg Prod.fst h
  rw [cotangentPointTransform_fst, cotangentPointTransform_fst] at he
  refine Prod.ext (e.injOn hu hv he) (DFunLike.coe_injective (hd.equalizer
    u.2.continuous v.2.continuous (funext fun w ↦ ?_)))
  have hp := congrArg (fun y : F × StrongDual ℝ F ↦ y.2 w) h
  simp only [cotangentPointTransform_snd_apply, ← he] at hp
  exact mul_left_cancel₀ hr hp

variable [TopologicalSpace X] (e : X → OpenPartialHomeomorph E F) (r : X → ℝ)
  {z : X → E × StrongDual ℝ E}

/-- Use the same reference and section in different charts, allowing the change of
field coordinates to depend on the base point. -/
theorem tsupport_sub_cotangentPointTransform
    (hd : ∀ x, DenseRange (fderiv ℝ (e x).symm (e x (z x).1)))
    (hz : ∀ x, (z x).1 ∈ (e x).source) {w : X → E × StrongDual ℝ E}
    (hw : ∀ x, (w x).1 ∈ (e x).source) (hr : ∀ x, r x ≠ 0) :
    tsupport (fun x ↦ cotangentPointTransform (e x) (e x).symm (r x) (z x) -
      cotangentPointTransform (e x) (e x).symm (r x) (w x)) = tsupport (z - w) := by
  apply congrArg closure
  ext x
  rw [Function.mem_support, Function.mem_support, Pi.sub_apply, Ne, Ne,
    sub_eq_zero, sub_eq_zero]
  exact not_congr (cotangentPointTransform_eq_iff (e x) (hr x) (hz x) (hw x) (hd x))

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
  rw [Function.mem_support, Function.mem_support, Ne, Ne, map_eq_zero_iff _ hi.bijective.1]

end TauCeti
