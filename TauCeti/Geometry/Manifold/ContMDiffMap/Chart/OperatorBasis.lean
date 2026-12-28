/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply

/-!
# Weak Whitney continuity of operator-valued maps, tested on a basis

Let `F` be a finite-dimensional normed space with a basis `b`. A family of `C^n` maps from a
manifold to the space `F →L[𝕜] G` of operators is continuous in the weak Whitney topology as soon as
its values on each vector of `b` are
(`ContMDiffMap.continuous_manifoldWeakWhitney_of_forall_apply_basis`). It applies to the
coefficients of sections of a bundle of homomorphisms in local frames.
-/

public section

open scoped Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : WithTop ℕ∞} [IsManifold I n M]

/-- **Families of operators from a finite-dimensional space, tested on a basis.** Let `b` be a basis
of a finite-dimensional normed space `F`. A family of `C^n` maps from a manifold to `F →L[𝕜] G`
depends continuously on its parameter in the weak Whitney topology if its values on each vector of
`b` do. -/
theorem continuous_manifoldWeakWhitney_of_forall_apply_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι 𝕜 F) {X : Type*} [TopologicalSpace X]
    {f : X → C^n⟮I, M; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯} {g : ι → X → C^n⟮I, M; 𝓘(𝕜, G), G⟯}
    (hg : ∀ i, Continuous (g i)) (h : ∀ i x y, f x y (b i) = g i x y) : Continuous f := by
  cases nonempty_fintype ι
  have := Module.Finite.of_basis b
  have := isTopologicalAddGroup_manifoldWeakWhitney (I := I) (M := M) (F := F →L[𝕜] G) (n := n)
  -- `f x` is the sum of the rank-one operators `v ↦ bᵢ*(v) • g i x`.
  let L (i : ι) : G →L[𝕜] F →L[𝕜] G :=
    StrongDual.smulRightL 𝕜 F G (LinearMap.toContinuousLinearMap (b.coord i))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_clmApplyLinearMap (I := I) (M := M) (n := n) (const (L i))).comp (hg i)).congr
      fun x ↦ ContMDiffMap.ext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hsum : (∑ i, clmApplyLinearMap (const (L i)) (g i x) :
      C^n⟮I, M; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯) y = ∑ i, L i (g i x y) := by
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, coe_add, Pi.add_apply, ih, clmApplyLinearMap_apply]
      rfl
  calc _ = ∑ i, L i (g i x y) v := by simp only [Function.comp_apply, hsum, sum_apply]
    _ = ∑ i, b.repr v i • f x y (b i) := by simp [L, h]
    _ = f x y v := by simpa only [map_sum, map_smul] using congrArg (f x y) (b.sum_repr v)

end ContMDiffMap
