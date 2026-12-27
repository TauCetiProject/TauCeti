/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Cotangent coordinates for a point transformation

In a local field chart let `f` be the new configuration coordinate and `g` its local
inverse. A momentum is a covector with values in the spatial density line. In a
trivialization, its coordinate therefore picks up a scalar `r` in addition to the
usual inverse derivative. At a fixed spatial point this scalar is constant in the
phase variables. For the ordinary cotangent lift take `r = 1`.

The evaluation and composition laws only need derivatives at the points in question.
Inverse hypotheses are local, so that transformations such as squaring on the
positive half-line are included.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The local cotangent lift, including the change of density coordinate `r`. -/
def cotangentPointTransform (f : E → F) (g : F → E) (r : ℝ) (z : E × StrongDual ℝ E) :
    F × StrongDual ℝ F :=
  (f z.1, r • z.2.comp (fderiv ℝ g (f z.1)))

/-- In components the momentum is pulled back by the inverse derivative and scaled by `r`. -/
theorem cotangentPointTransform_def (f : E → F) (g : F → E) (r : ℝ) :
    cotangentPointTransform f g r = fun z ↦ (f z.1, r • z.2.comp (fderiv ℝ g (f z.1))) :=
  (rfl)

variable {f : E → F} {g : F → E} (r : ℝ) {z : E × StrongDual ℝ E}

/-- The configuration coordinate changes by `f`. -/
@[simp]
theorem cotangentPointTransform_fst (f : E → F) (g : F → E) (r : ℝ) (z : E × StrongDual ℝ E) :
    (cotangentPointTransform f g r z).1 = f z.1 :=
  (rfl)

/-- The momentum acts on the variation pulled back along `g`, with multiplier `r`. -/
@[simp]
theorem cotangentPointTransform_snd_apply (f : E → F) (g : F → E) (r : ℝ)
    (z : E × StrongDual ℝ E) (v : F) :
    (cotangentPointTransform f g r z).2 v = r * z.2 (fderiv ℝ g (f z.1) v) :=
  (rfl)

/-- The transformed momentum paired with a transformed field variation. -/
theorem cotangentPointTransform_snd_fderiv (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1)) (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v : E) :
    (cotangentPointTransform f g r z).2 (fderiv ℝ f z.1 v) = r * z.2 v := by
  rw [cotangentPointTransform_snd_apply,
    fderiv_apply_fderiv_of_eventually_leftInverse hf hg hi]

/-- The identity chart with unit density multiplier fixes each phase point. -/
@[simp]
theorem cotangentPointTransform_id (z : E × StrongDual ℝ E) :
    cotangentPointTransform id id 1 z = z := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [cotangentPointTransform_snd_apply, fderiv_id, ContinuousLinearMap.id_apply, one_mul]

/-- Successive cotangent transforms compose and their density multipliers multiply. -/
theorem cotangentPointTransform_comp {h : F → G} {k : G → F} (s : ℝ)
    (hg : DifferentiableAt ℝ g (f z.1)) (hk : DifferentiableAt ℝ k (h (f z.1)))
    (hi : k (h (f z.1)) = f z.1) :
    cotangentPointTransform h k s (cotangentPointTransform f g r z) =
      cotangentPointTransform (h ∘ f) (g ∘ k) (s * r) z := by
  have hg' : DifferentiableAt ℝ g (k (h (f z.1))) := hi.symm ▸ hg
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [cotangentPointTransform_snd_apply, cotangentPointTransform_fst,
    cotangentPointTransform_snd_apply, cotangentPointTransform_snd_apply,
    Function.comp_apply, fderiv_comp _ hg' hk, hi, ContinuousLinearMap.comp_apply, mul_assoc]

/-- The inverse chart with reciprocal multiplier undoes the cotangent transform. -/
theorem cotangentPointTransform_inv_cotangentPointTransform (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1)) (hi : g ∘ f =ᶠ[𝓝 z.1] id) :
    cotangentPointTransform g f r⁻¹ (cotangentPointTransform f g r z) = z := by
  have h : g (f z.1) = z.1 := hi.eq_of_nhds
  refine Prod.ext h (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [cotangentPointTransform_snd_apply, cotangentPointTransform_fst, h,
    cotangentPointTransform_snd_fderiv r hf hg hi, inv_mul_cancel_left₀ hr]

/-- In linear coordinates this is the standard continuous linear cotangent lift. -/
theorem _root_.ContinuousLinearEquiv.cotangentPointTransform_eq_cotangent (e : E ≃L[ℝ] F) :
    cotangentPointTransform e e.symm 1 = e.cotangent := by
  funext y
  refine Prod.ext (by rw [cotangentPointTransform_fst, e.cotangent_apply_fst])
    (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [cotangentPointTransform_snd_apply, e.symm.hasFDerivAt.fderiv, one_mul,
    ContinuousLinearEquiv.cotangent_apply_snd_apply]
  rfl

end TauCeti
