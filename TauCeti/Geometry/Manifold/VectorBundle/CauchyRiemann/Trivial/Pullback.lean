/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Pullback of the Cauchy–Riemann derivative of a function

The Cauchy–Riemann derivative commutes with precomposition by a pseudoholomorphic map,
using its tangent map to pull back the resulting one-form. In particular, along any
complex-differentiable map out of a complex normed space, such as an inverse holomorphic chart,
the native derivative reads as the conjugate Wirtinger derivative, with the same normalization
as on the complex normed model space.
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Precomposing a function by a pseudoholomorphic map pulls back its Cauchy–Riemann derivative
by the tangent map. -/
theorem dbarFunction_comp_of_isPseudoholomorphicAt
    {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' N}
    {g : M → N} {f : N → F} {x : M} (hg : IsPseudoholomorphicAt j J g x)
    (hf : MDifferentiableAt I' 𝓘(ℝ, F) f (g x)) :
    j.dbarFunction (f ∘ g) x = (J.dbarFunction f (g x)).comp (mfderiv I I' g x) := by
  ext v
  simp only [dbarFunction_apply, mvfderiv_comp x hf hg.mdifferentiableAt,
    ContinuousLinearMap.comp_apply, hg.mfderiv_apply_commute]

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : M → F}

/-- For a complex-differentiable map `g` from a complex normed space, the conjugate Wirtinger
derivative of `f ∘ g` at `z` is the native Cauchy–Riemann derivative of `f` evaluated on the
vector carried forward by the derivative of `g`. -/
theorem conjWirtingerDeriv_comp_apply_of_mdifferentiableAt
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g : E' → M} {z : E'}
    (hg : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) g z)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (g z)) (v : E') :
    conjWirtingerDeriv (f ∘ g) z v =
      (ofComplexManifold E M).dbarFunction f (g z) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) g z v) := by
  have hhol : IsPseudoholomorphicAt (ofComplexManifold E' E') (ofComplexManifold E M) g z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2 hg
  rw [← dbarFunction_ofComplexManifold_self_apply,
    dbarFunction_comp_of_isPseudoholomorphicAt hhol hf]
  -- The `show` moves `v : E'` into the type synonym `TangentSpace 𝓘(ℝ, E') z`, so that
  -- `comp_apply` elaborates at the tangent space of the source.
  exact ContinuousLinearMap.comp_apply _ _ (show TangentSpace 𝓘(ℝ, E') z from v)

/-- In an inverse holomorphic chart, the conjugate Wirtinger derivative at `z` is the native
Cauchy–Riemann derivative evaluated on the vector carried back by the derivative of the chart
inverse. -/
theorem conjWirtingerDeriv_comp_symm_apply_of_mem_maximalAtlas
    {n : ℕ∞ω} (hn : n ≠ 0) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) n M) {z : E} (hz : z ∈ e.target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (e.symm z)) (v : E) :
    conjWirtingerDeriv (f ∘ e.symm) z v =
      (ofComplexManifold E M).dbarFunction f (e.symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z v) :=
  conjWirtingerDeriv_comp_apply_of_mdifferentiableAt
    ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt hn) hf v

/-- In the preferred inverse holomorphic chart, the native Cauchy–Riemann derivative has the
conjugate Wirtinger normalization. -/
theorem conjWirtingerDeriv_comp_chartAt_symm_apply (x : M) {z : E}
    (hz : z ∈ (chartAt E x).target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f ((chartAt E x).symm z)) (v : E) :
    conjWirtingerDeriv (f ∘ (chartAt E x).symm) z v =
      (ofComplexManifold E M).dbarFunction f ((chartAt E x).symm z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z v) :=
  conjWirtingerDeriv_comp_symm_apply_of_mem_maximalAtlas (n := ∞) (by simp)
    (IsManifold.chart_mem_maximalAtlas x) hz hf v

end TauCeti
