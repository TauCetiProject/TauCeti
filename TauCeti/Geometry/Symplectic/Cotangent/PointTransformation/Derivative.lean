/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The momentum variation under a point transformation

At `(q,p)` the momentum variation in a direction `(v,α)` contains the inverse
Hessian term `p ∘ D²g(f(q))[Df(q)v, ·]` as well as the transformed covector
`α ∘ Dg(f(q))`. The formula uses the Fréchet derivative on the product.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
  (r : ℝ) {z : E × StrongDual ℝ E}

theorem contDiffAt_cotangentPointTransform {m n : ℕ∞ω} (hf : ContDiffAt ℝ m f z.1)
    (hg : ContDiffAt ℝ n g (f z.1)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (cotangentPointTransform f g r) z := by
  have hQ : ContDiffAt ℝ m (fun y : E × StrongDual ℝ E ↦ f y.1) z :=
    hf.comp z contDiffAt_fst
  have hA := (hg.fderiv_right hmn).comp z hQ
  exact hQ.prodMk ((contDiffAt_snd.clm_comp hA).const_smul r)

theorem differentiableAt_cotangentPointTransform (hf : DifferentiableAt ℝ f z.1)
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) :
    DifferentiableAt ℝ (cotangentPointTransform f g r) z := by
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
  exact DFunLike.congr_fun (hQ.prodMk hP).fderiv v

/-- Evaluate the momentum variation on another transformed configuration variation. -/
theorem fderiv_cotangentPointTransform_snd_fderiv (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1)) (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1))
    (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v : E × StrongDual ℝ E) (w : E) :
    (fderiv ℝ (cotangentPointTransform f g r) z v).2 (fderiv ℝ f z.1 w) =
      r * (z.2 (fderiv ℝ (fderiv ℝ g) (f z.1) (fderiv ℝ f z.1 v.1)
        (fderiv ℝ f z.1 w)) + v.2 w) := by
  have h : fderiv ℝ g (f z.1) (fderiv ℝ f z.1 w) = w := by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hg hf, hi.fderiv_eq,
      fderiv_id, ContinuousLinearMap.id_apply]
  rw [fderiv_cotangentPointTransform_apply r hf hA]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, h]

end TauCeti
