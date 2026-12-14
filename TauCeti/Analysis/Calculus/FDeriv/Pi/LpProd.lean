/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp

/-!
# Partial derivatives of coordinates of families into finite `L^p` products

For a function `f : G × H → PiLp p F` on a product, differentiable at `q`, the derivative in the
second variable of a coordinate `y ↦ f (q.1, y) i` is the coordinate `i` of the joint derivative
of `f` in the directions `(0, v)` (`DifferentiableAt.fderiv_slice_snd_piLp_apply`). For a family
of fields `f : P × ℂ → EuclideanSpace ℝ (Fin 4)` this reads the spatial derivatives of the field
coordinates at a fixed parameter off the joint derivative of the family.
-/

public section

noncomputable section

variable {𝕜 G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] {p : ENNReal} [Fact (1 ≤ p)]

/-- The partial derivatives in the second variable of a coordinate of a function on a product
into a finite `L^p` product, at a point where the function is differentiable, are the coordinates
of its joint derivative in the directions `(0, v)`. The factors are indexed by `Fin n`, as in
`HasDerivWithinAt.piLp_apply`: the composition of derivatives needs `ContinuousAdd (PiLp p F)`,
which Mathlib provides only for a `Fintype` index. -/
theorem DifferentiableAt.fderiv_slice_snd_piLp_apply {n : ℕ} {F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] {f : G × H → PiLp p F}
    {q : G × H} (hf : DifferentiableAt 𝕜 f q) (i : Fin n) (v : H) :
    fderiv 𝕜 (fun y ↦ f (q.1, y) i) q.2 v = fderiv 𝕜 f q (0, v) i := by
  have h : HasFDerivAt (fun y ↦ f (q.1, y)) ((fderiv 𝕜 f q).comp
      (ContinuousLinearMap.inr 𝕜 G H)) q.2 :=
    hf.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.differentiableAt.fderiv_piLp_apply, h.fderiv]
  rfl
