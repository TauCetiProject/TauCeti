/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# The `L^p` product of two continuous linear equivalences

Two continuous linear equivalences `f : α ≃L[𝕜] α'` and `g : β ≃L[𝕜] β'` act componentwise on
`WithLp p (α × β)`, giving a continuous linear equivalence
`f.withLpProdCongr p g : WithLp p (α × β) ≃L[𝕜] WithLp p (α' × β')`. This is the continuous
counterpart of Mathlib's `LinearIsometryEquiv.withLpProdCongr`, for maps that need not preserve
norms, and the invertible case of `ContinuousLinearMap.withLpProdMap`.

For instance, `(EuclideanSpace.equiv ιₛ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv ιᵤ ℝ)` reads a
pair of Euclidean vectors as a pair of vectors with the sup norm, without changing the underlying
coordinates.

## Main declarations

* `ContinuousLinearEquiv.withLpProdCongr`: the componentwise action of two continuous linear
  equivalences on an `L^p` product.
* `ContinuousLinearEquiv.withLpProdCongr_apply`, `ContinuousLinearEquiv.withLpProdCongr_symm`,
  `ContinuousLinearEquiv.coe_withLpProdCongr`: its value, its inverse, and its underlying
  continuous linear map.
-/

public section

open scoped ENNReal

namespace ContinuousLinearEquiv

variable (p : ℝ≥0∞) {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

/-- The `L^p` product of two continuous linear equivalences, acting componentwise on
`WithLp p (α × β)`. -/
noncomputable def withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    WithLp p (α × β) ≃L[𝕜] WithLp p (α' × β') :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 α β).trans
    ((f.prodCongr g).trans (WithLp.prodContinuousLinearEquiv p 𝕜 α' β').symm)

variable {p}

@[simp]
theorem withLpProdCongr_apply (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    f.withLpProdCongr p g x = WithLp.toLp p (f x.fst, g x.snd) :=
  (rfl)

theorem withLpProdCongr_toLp (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : α) (y : β) :
    f.withLpProdCongr p g (WithLp.toLp p (x, y)) = WithLp.toLp p (f x, g y) :=
  (rfl)

theorem fst_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    (f.withLpProdCongr p g x).fst = f x.fst := by
  simp

theorem snd_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    (f.withLpProdCongr p g x).snd = g x.snd := by
  simp

/-- The inverse of the `L^p` product of two equivalences is the product of their inverses. -/
@[simp]
theorem withLpProdCongr_symm (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    (f.withLpProdCongr p g).symm = f.symm.withLpProdCongr p g.symm :=
  ContinuousLinearEquiv.ext (funext fun _ ↦ (rfl))

/-- The underlying continuous linear map of `f.withLpProdCongr p g` is the block sum of `f` and
`g`. -/
@[simp]
theorem coe_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    (f.withLpProdCongr p g : WithLp p (α × β) →L[𝕜] WithLp p (α' × β')) =
      (f : α →L[𝕜] α').withLpProdMap p (g : β →L[𝕜] β') :=
  ContinuousLinearMap.ext fun _ ↦ by simp

end ContinuousLinearEquiv
