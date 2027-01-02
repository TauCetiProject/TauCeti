/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.FDeriv.Equiv.LocalInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The momentum variation under a point transformation

At `(q,p)` in the direction `(v,α)`, the momentum variation is `r` times the sum
of `p ∘ D²g(f(q))[Df(q)v, ·]`, from the second derivative of the inverse map `g`,
and `α ∘ Dg(f(q))`. The formula uses the Fréchet derivative on the product.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
  (r : ℝ) {z : E × StrongDual ℝ E}

/-- A family of phase points of class `C^m` transforms to one of the same class if the
density scale and the forward chart are jointly `C^m` and the inverse chart is jointly
`C^n` with `m + 1 ≤ n`. The parameter may include space and a variation parameter. -/
theorem _root_.ContDiffAt.cotangentPointTransform {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : ℕ∞ω} {x : X} {f : X → E → F} {g : X → F → E}
    {z : X → E × StrongDual ℝ E} {r : X → ℝ}
    (hz : ContDiffAt ℝ m z x) (hr : ContDiffAt ℝ m r x)
    (hf : ContDiffAt ℝ m (Function.uncurry f) (x, (z x).1))
    (hg : ContDiffAt ℝ n (Function.uncurry g) (x, f x (z x).1)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y ↦ cotangentPointTransform (f y) (g y) (r y) (z y)) x := by
  have hQ : ContDiffAt ℝ m (fun y ↦ f y (z y).1) x :=
    ContDiffAt.comp (g := Function.uncurry f) (f := fun y ↦ (y, (z y).1)) x hf
      (contDiffAt_id.prodMk hz.fst)
  simp only [cotangentPointTransform_def]
  exact hQ.prodMk (hr.smul (hz.snd.clm_comp (hg.fderiv hQ hmn)))

/-- A fixed chart change of class `C^m` lifts to a map of class `C^m` if the inverse
has one more derivative. -/
theorem contDiffAt_cotangentPointTransform {m n : ℕ∞ω} (hf : ContDiffAt ℝ m f z.1)
    (hg : ContDiffAt ℝ n g (f z.1)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (cotangentPointTransform f g r) z := by
  exact ContDiffAt.cotangentPointTransform (f := fun _ ↦ f) (g := fun _ ↦ g)
    (z := id) (r := fun _ ↦ r) (x := z) contDiffAt_id contDiffAt_const
    (hf.comp (f := @Prod.snd (E × StrongDual ℝ E) E) (z, z.1) contDiffAt_snd)
    (hg.comp (f := @Prod.snd (E × StrongDual ℝ E) F) (z, f z.1) contDiffAt_snd) hmn

/-- Differentiability of the forward chart and the inverse derivative suffices for
differentiability of the cotangent transform. -/
theorem differentiableAt_cotangentPointTransform (hf : DifferentiableAt ℝ f z.1)
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) :
    DifferentiableAt ℝ (cotangentPointTransform f g r) z := by
  rw [cotangentPointTransform_def]
  have hQ := hf.comp z differentiableAt_fst
  exact hQ.prodMk ((differentiableAt_snd.clm_comp (hA.comp z hQ)).const_smul r)

/-- The derivative, with the two contributions to the momentum variation separated. -/
theorem fderiv_cotangentPointTransform_apply (hf : DifferentiableAt ℝ f z.1)
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) (v : E × StrongDual ℝ E) :
    fderiv ℝ (cotangentPointTransform f g r) z v =
      (fderiv ℝ f z.1 v.1,
        r • (z.2.comp (fderiv ℝ (fderiv ℝ g) (f z.1) (fderiv ℝ f z.1 v.1)) +
          v.2.comp (fderiv ℝ g (f z.1)))) := by
  have hQ := hf.hasFDerivAt.comp z hasFDerivAt_fst
  have hB := hA.hasFDerivAt.comp z hQ
  have hP := (hasFDerivAt_snd.clm_comp hB).const_smul r
  let A := (fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))
  let B := (fderiv ℝ (fderiv ℝ g) (f z.1)).comp A
  let C := ContinuousLinearMap.compL ℝ F E ℝ
  let P := (C z.2).comp B + (C.flip (fderiv ℝ g (f z.1))).comp
    (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  have ht : HasFDerivAt (cotangentPointTransform f g r) (A.prod (r • P)) z := by
    rw [cotangentPointTransform_def]
    exact hQ.prodMk hP
  rw [ht.fderiv]
  simp only [A, B, C, P, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The configuration component of the derivative is independent of the momentum. -/
theorem fderiv_cotangentPointTransform_fst (hf : DifferentiableAt ℝ f z.1)
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) (v : E × StrongDual ℝ E) :
    (fderiv ℝ (cotangentPointTransform f g r) z v).1 = fderiv ℝ f z.1 v.1 := by
  rw [fderiv_cotangentPointTransform_apply r hf hA]

/-- Evaluate the momentum variation on another transformed configuration variation. -/
theorem fderiv_cotangentPointTransform_snd_fderiv (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1)) (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1))
    (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v : E × StrongDual ℝ E) (w : E) :
    (fderiv ℝ (cotangentPointTransform f g r) z v).2 (fderiv ℝ f z.1 w) =
      r * (z.2 (fderiv ℝ (fderiv ℝ g) (f z.1) (fderiv ℝ f z.1 v.1)
        (fderiv ℝ f z.1 w)) + v.2 w) := by
  have h := hf.fderiv_apply_fderiv_of_eventually_leftInverse hg hi w
  rw [fderiv_cotangentPointTransform_apply r hf hA]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, h]

end TauCeti
