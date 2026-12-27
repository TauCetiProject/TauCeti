/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Topology.Algebra.Module.Span

/-!
# Universal kernels

A kernel `k : X → X → 𝕜` with values in a topological semiring `𝕜` is *universal*
(`TauCeti.IsUniversalKernel`) when its continuous sections `k x` span a dense `𝕜`-submodule of
`C(X, 𝕜)` for the compact-open topology. For real or complex scalars (`RCLike 𝕜`) on a compact
space the compact-open topology is that of uniform convergence, and for a continuous kernel the
condition is Steinwart's universality. On a finite discrete space every kernel with invertible
matrix is universal, over any topological semiring. For real or complex scalars this includes every
positive-definite kernel. A universal kernel separates every pair of points that continuous
functions separate (for Hausdorff `𝕜`), so a constant kernel, such as the positive-semidefinite
kernel `1`, is not universal on a discrete space with two points.

A real or complex kernel given by a continuous feature map `Φ` into a Hilbert space,
`k x y = ⟪Φ x, Φ y⟫`, is universal as soon as the functions `y ↦ ⟪u, Φ y⟫` span a dense
subspace of `C(X, 𝕜)`: each such function is a limit, in the compact-open topology, of
combinations of sections, since `u` may be replaced by its orthogonal projection onto the closed
span of the features. This is how one proves the universality of a kernel from a feature map
whose functions `y ↦ ⟪u, Φ y⟫` are known to be rich, such as the canonical feature map of the
Gaussian kernel.

## Main definitions

* `TauCeti.IsUniversalKernel`: the continuous sections of a kernel span a dense subspace of
  `C(X, 𝕜)` for the compact-open topology.

## Main results

* `TauCeti.isUniversalKernel_of_isUnit`: on a finite discrete space, a kernel with invertible
  matrix over a topological semiring is universal.
* `Matrix.PosDef.isUniversalKernel`: on a finite discrete space, a positive-definite kernel with
  real or complex values is universal.
* `TauCeti.IsUniversalKernel.exists_apply_ne`: the sections of a universal kernel separate every
  two points that continuous functions separate.
* `TauCeti.not_isUniversalKernel_const`: a constant kernel is not universal on a space with two
  points that a continuous function separates.
* `Continuous.isUniversalKernel_inner_of_dense`: the kernel of a continuous feature map into a
  real or complex Hilbert space is universal when the functions `y ↦ ⟪u, Φ y⟫` span a dense
  subspace.

## References

* I. Steinwart, *On the influence of the kernel on the consistency of support vector machines*,
  J. Mach. Learn. Res. 2 (2001), 67--93, Definition 4.
-/

public section

open scoped ComplexOrder

namespace TauCeti

section Semiring

variable {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
  [TopologicalSpace X]

/-- A kernel `k : X → X → 𝕜` is *universal* when its continuous sections `k x` span a dense
subspace of `C(X, 𝕜)` for the compact-open topology; sections that are not continuous are
ignored. For real or complex scalars (`RCLike 𝕜`) on a compact space this says that every
continuous function is a uniform limit of finite linear combinations `∑ i, c i • k (x i)` of
sections, so for a continuous real or complex kernel on a compact space it is Steinwart's
universality. -/
def IsUniversalKernel (k : X → X → 𝕜) : Prop :=
  Dense (Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k x} : Set C(X, 𝕜))

theorem isUniversalKernel_def (k : X → X → 𝕜) :
    IsUniversalKernel k ↔ Dense (Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k x} : Set C(X, 𝕜)) :=
  Iff.rfl

open Matrix in
/-- On a finite discrete space, a kernel whose matrix is invertible is universal: its sections are
the rows of the matrix, which span every function. -/
theorem isUniversalKernel_of_isUnit [Fintype X] [DecidableEq X] [DiscreteTopology X]
    {k : X → X → 𝕜} (hk : IsUnit (Matrix.of k)) : IsUniversalKernel k := by
  have htop : Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k x} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun f ↦ ?_
    -- `f` is the combination of the sections with coefficients `f ᵥ* k⁻¹`.
    have hf : f = ∑ x, (⇑f ᵥ* (↑hk.unit⁻¹ : Matrix X X 𝕜)) x •
        (⟨k x, continuous_of_discreteTopology⟩ : C(X, 𝕜)) := by
      ext y
      have h : (⇑f ᵥ* (↑hk.unit⁻¹ : Matrix X X 𝕜)) ᵥ* Matrix.of k = ⇑f := by
        rw [vecMul_vecMul, hk.val_inv_mul, vecMul_one]
      simpa [vecMul, dotProduct] using (congrFun h y).symm
    rw [hf]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  rw [isUniversalKernel_def, htop, Submodule.top_coe]
  exact dense_univ

/-- The sections of a universal kernel separate every two points that continuous functions
separate: if a continuous function takes different values at `a` and `b`, then so does some
section `k x`. -/
theorem IsUniversalKernel.exists_apply_ne [T2Space 𝕜] {k : X → X → 𝕜} (hk : IsUniversalKernel k)
    {a b : X} {f : C(X, 𝕜)} (hf : f a ≠ f b) : ∃ x, k x a ≠ k x b := by
  by_contra! h
  -- Evaluations at `a` and at `b` are continuous linear maps that agree on the continuous
  -- sections, whose span is dense, so they agree everywhere.
  refine hf (DFunLike.congr_fun (ContinuousLinearMap.ext_on hk
    (f := ContinuousMap.evalCLM 𝕜 a) (g := ContinuousMap.evalCLM 𝕜 b) ?_) f)
  rintro g ⟨x, hg⟩
  simpa [hg] using h x

/-- A constant kernel is not universal on a space with two points that a continuous function
separates: its only section is a constant function. -/
theorem not_isUniversalKernel_const [T2Space 𝕜] {a b : X} {f : C(X, 𝕜)} (hf : f a ≠ f b)
    (c : 𝕜) : ¬IsUniversalKernel fun _ _ : X ↦ c := fun hk ↦ by
  obtain ⟨_, hx⟩ := hk.exists_apply_ne hf
  exact hx rfl

end Semiring

end TauCeti

namespace Continuous

open scoped InnerProductSpace

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

/-- The kernel `k x y = ⟪Φ x, Φ y⟫` of a continuous feature map `Φ` into a real or complex Hilbert
space is universal as soon as the functions `y ↦ ⟪u, Φ y⟫`, for `u` in the Hilbert space, span a
dense subspace of `C(X, 𝕜)`. -/
theorem isUniversalKernel_inner_of_dense {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {Φ : X → E} (hΦ : Continuous Φ)
    (hdense : Dense (Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ u : E, ⇑f = fun y ↦ ⟪u, Φ y⟫_𝕜} :
      Set C(X, 𝕜))) :
    TauCeti.IsUniversalKernel fun x y ↦ ⟪Φ x, Φ y⟫_𝕜 := by
  set S := Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = fun y ↦ ⟪Φ x, Φ y⟫_𝕜}
  -- The function `y ↦ ⟪u, Φ y⟫` depends continuously and conjugate-linearly on `u`.
  let T : C(E, C(X, 𝕜)) := ContinuousMap.curry ⟨fun p : E × X ↦ ⟪p.1, Φ p.2⟫_𝕜, by fun_prop⟩
  have hT : ∀ u y, T u y = ⟪u, Φ y⟫_𝕜 := fun _ _ ↦ by simp [T]
  let L : E →ₗ⋆[𝕜] C(X, 𝕜) :=
    { toFun := T
      map_add' := fun u w ↦ by ext; simp [hT, inner_add_left]
      map_smul' := fun c u ↦ by ext; simp [hT, inner_smul_left] }
  -- Replacing `u` by its projection onto the closed span of the features does not change
  -- `y ↦ ⟪u, Φ y⟫`, so this function lies in the closure of the span of the sections.
  set V := (Submodule.span 𝕜 (Set.range Φ)).topologicalClosure
  have hsub : {f : C(X, 𝕜) | ∃ u : E, ⇑f = fun y ↦ ⟪u, Φ y⟫_𝕜} ⊆ S.topologicalClosure := by
    rintro f ⟨u, hf⟩
    have hfT : f = L (V.starProjection u) := by
      ext y
      have hy : Φ y ∈ V :=
        (Submodule.span 𝕜 (Set.range Φ)).le_topologicalClosure (Submodule.subset_span ⟨y, rfl⟩)
      simp [L, hT, hf, Submodule.inner_starProjection_left_of_mem hy u]
    -- `L` sends each feature to a section, hence the closed span of the features into the closure
    -- of the span of the sections.
    rw [hfT]
    exact Continuous.apply_mem_of_mem_topologicalClosure_span (f := L) (s := Set.range Φ)
      T.continuous S.isClosed_topologicalClosure (fun _ ⟨x, hx⟩ ↦
        S.le_topologicalClosure (Submodule.subset_span ⟨x, by ext; simp [L, hT, ← hx]⟩))
      (V.starProjection_apply_mem u)
  rw [TauCeti.isUniversalKernel_def, ← dense_closure, ← Submodule.topologicalClosure_coe]
  exact hdense.mono (Submodule.span_le.2 hsub)

end Continuous


namespace Matrix.PosDef

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

/-- On a finite discrete space, a positive-definite kernel is universal. A positive-semidefinite
kernel need not be: the constant kernel `1` on two points has only constant sections
(`TauCeti.not_isUniversalKernel_const`). -/
theorem isUniversalKernel [Finite X] [DiscreteTopology X] {k : X → X → 𝕜}
    (hk : Matrix.PosDef k) : TauCeti.IsUniversalKernel k := by
  classical
  have := Fintype.ofFinite X
  exact TauCeti.isUniversalKernel_of_isUnit hk.isUnit

end Matrix.PosDef
