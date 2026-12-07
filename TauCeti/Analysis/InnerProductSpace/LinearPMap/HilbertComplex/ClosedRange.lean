/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian

/-!
# Closed ranges in a Hilbert complex whose Laplacian has closed range

Let `d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G` be one segment of a Hilbert complex, with `d₀` densely
defined and closable, `d₁` closed and densely defined and `range d₀ ≤ ker d₁`, and let
`Δ = d₀†† d₀† + d₁† d₁` be its Laplacian (`LinearPMap.hodgeLaplacian`). The weak Hodge
decomposition
(`LinearPMap.topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint`)
splits `F` into the closure of the range of `d₀`, the harmonic space `ℋ = ker d₁ ⊓ ker d₀†` and
the closure of the range of `d₁†`. This file shows that the closures are not needed once **the
Laplacian has closed range**, for instance when it has compact resolvent
(`LinearPMap.HasCompactResolvent.isClosed_range`), as for the `L²` de Rham complex of a compact
manifold.

Since `Δ` is self-adjoint with kernel `ℋ`, closed range means that `Δ` maps onto `ℋᗮ`
(`LinearPMap.range_hodgeLaplacian_of_isClosed_range`). A vector `x` in the closure of the range
of `d₀` is orthogonal to `ℋ`, so `x = Δ u = d₀†† (d₀† u) + d₁† (d₁ u)`. The first summand lies in
the closure of the range of `d₀` too, so the second summand lies both there and in the range of
`d₁†`; these are orthogonal, so it vanishes and `x = d₀†† (d₀† u)`. Hence the closure of the range
of `d₀` is the range of the closure `d₀††` of `d₀`
(`LinearPMap.range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian`).
In the same way the range of `d₁†` is closed
(`LinearPMap.isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian`). By the closed range
theorem (`LinearPMap.isClosed_range_adjoint_iff`), the ranges of `d₀†` and of `d₁` are closed as
well.

This gives the **strong Hodge decomposition**

`F = range d₀†† ⊕ ℋ ⊕ range d₁†`

(`range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian`, in
the namespace `LinearPMap`), and `ker d₁ = range d₀†† ⊕ ℋ`
(`LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian`): every
class of the cohomology `ker d₁ ⧸ range d₀††` of the closed complex, not only of its reduced
cohomology, has a harmonic representative.

## Main results

* `LinearPMap.range_hodgeLaplacian_of_isClosed_range`: a Laplacian with closed range maps onto the
  orthogonal complement of the harmonic space.
* `LinearPMap.range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian`,
  `LinearPMap.isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian`,
  `LinearPMap.isClosed_range_adjoint_left_of_isClosed_range_hodgeLaplacian`,
  `LinearPMap.isClosed_range_right_of_isClosed_range_hodgeLaplacian`,
  `LinearPMap.isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian`: the ranges of `d₀††`,
  `d₀†`, `d₁` and `d₁†` are closed.
* `LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian`,
  `range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian`:
  the Hodge decomposition without closures (all in the namespace `LinearPMap`).

## References

* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2.
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- **A Laplacian with closed range maps onto the complement of the harmonic space.** For `d₀`
densely defined and closable, `d₁` closed and densely defined and `range d₀ ≤ ker d₁`, if the
Laplacian `d₀†† d₀† + d₁† d₁` has closed range, then its range is the orthogonal complement of the
harmonic space: `Δ u = f` has a solution exactly when `f` is orthogonal to every harmonic
vector. -/
theorem range_hodgeLaplacian_of_isClosed_range (hd₀ : Dense (d₀.domain : Set E))
    (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range (hodgeLaplacian d₀ d₁).toFun = (harmonicSpace d₀ d₁)ᗮ := by
  rw [← ker_hodgeLaplacian hc₀ hd₁,
    ← (isSelfAdjoint_hodgeLaplacian hd₀ hc₀ hc₁ hd₁ hcomplex).orthogonal_range_eq_ker,
    Submodule.orthogonal_orthogonal_eq_closure, hR.submodule_topologicalClosure_eq]

/-- If the Laplacian has closed range, every vector `x` orthogonal to the harmonic space is
`a + b` with `a = d₀†† (d₀† u)` in the range of `d₀††` and in the closure of the range of `d₀`, and
`b = d₁† (d₁ u)` in the range of `d₁†`: `x = Δ u`. -/
private theorem exists_add_eq_of_mem_orthogonal_harmonicSpace (hd₀ : Dense (d₀.domain : Set E))
    (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) {x : F}
    (hx : x ∈ (harmonicSpace d₀ d₁)ᗮ) :
    ∃ a ∈ LinearMap.range d₀††.toFun, a ∈ (LinearMap.range d₀.toFun).topologicalClosure ∧
      ∃ b ∈ LinearMap.range d₁†.toFun, a + b = x := by
  rw [← range_hodgeLaplacian_of_isClosed_range hd₀ hc₀ hc₁ hd₁ hcomplex hR] at hx
  obtain ⟨u, rfl⟩ := hx
  exact ⟨_, adjointComp_mem_range_adjoint _ _, adjointComp_adjoint_mem_topologicalClosure_range hd₀
    hc₀ _, _, adjointComp_mem_range_adjoint _ _, (hodgeLaplacian_apply u).symm⟩

/-- **The closure of `d₀` has closed range.** For `d₀` densely defined and closable, `d₁` closed
and densely defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed range,
then the closure of the range of `d₀` is the range of the closure `d₀††` of `d₀`. -/
theorem range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun = (LinearMap.range d₀.toFun).topologicalClosure := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [topologicalClosure_range_eq_orthogonal_ker_adjoint hd₀]
    exact (adjoint_isFormalAdjoint (dense_adjoint_domain hc₀)).range_le_orthogonal_ker
  obtain ⟨a, ha, ha', b, hb, rfl⟩ := exists_add_eq_of_mem_orthogonal_harmonicSpace hd₀ hc₀ hc₁ hd₁
    hcomplex hR (Submodule.isOrtho_iff_le.1 (isOrtho_topologicalClosure_range_harmonicSpace hd₀) hx)
  -- `b = x - a` lies in the closures of the ranges of `d₀` and of `d₁†`, which are orthogonal.
  have hb' : b ∈ (LinearMap.range d₀.toFun).topologicalClosure := by
    simpa using Submodule.sub_mem _ hx ha'
  rwa [Submodule.disjoint_def.1
    (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex).disjoint b hb'
    (Submodule.le_topologicalClosure _ hb), add_zero]

/-- **The closure of `d₀` has closed range.** For `d₀` densely defined and closable, `d₁` closed
and densely defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed range,
then so has `d₀††`. -/
theorem isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₀††.toFun : Set F) := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR]
  exact Submodule.isClosed_topologicalClosure _

/-- **`d₀†` has closed range.** For `d₀` densely defined and closable, `d₁` closed and densely
defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed range, then so
has `d₀†`. -/
theorem isClosed_range_adjoint_left_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₀†.toFun : Set E) :=
  (isClosed_range_adjoint_iff (adjoint_isClosed hd₀) (dense_adjoint_domain hc₀)).1 <|
    isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian hd₀ hc₀ hc₁ hd₁ hcomplex
      hR

/-- **`d₁†` has closed range.** For `d₀` densely defined and closable, `d₁` closed and densely
defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed range, then so
has `d₁†`. -/
theorem isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₁†.toFun : Set F) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe] at hx
  obtain ⟨a, -, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_orthogonal_harmonicSpace hd₀ hc₀ hc₁ hd₁
    hcomplex hR (Submodule.isOrtho_iff_le.1
      (isOrtho_harmonicSpace_topologicalClosure_range_adjoint hd₁).symm hx)
  -- `a = x - b` lies in the closures of the ranges of `d₀` and of `d₁†`, which are orthogonal.
  have ha' : a ∈ (LinearMap.range d₁†.toFun).topologicalClosure := by
    simpa using Submodule.sub_mem _ hx (Submodule.le_topologicalClosure _ hb)
  rwa [Submodule.disjoint_def.1
    (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex).disjoint a ha
    ha', zero_add]

/-- **`d₁` has closed range.** For `d₀` densely defined and closable, `d₁` closed and densely
defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed range, then so
has `d₁`. -/
theorem isClosed_range_right_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₁.toFun : Set G) :=
  (isClosed_range_adjoint_iff hc₁ hd₁).1 <|
    isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian hd₀ hc₀ hc₁ hd₁ hcomplex hR

/-- **The Hodge decomposition of the closed vectors, without closure.** For `d₀` densely defined
and closable, `d₁` closed and densely defined and `range d₀ ≤ ker d₁`, if the Laplacian
`d₀†† d₀† + d₁† d₁` has closed range, then the kernel of `d₁` is the sum of the range of the
closure `d₀††` of `d₀` and of the harmonic space. So every class of `ker d₁ ⧸ range d₀††` has a
harmonic representative. -/
theorem range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun ⊔ harmonicSpace d₀ d₁ = d₁.ker := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR]
  exact topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex

/-- **The Hodge decomposition without closures.** For `d₀` densely defined and closable, `d₁`
closed and densely defined and `range d₀ ≤ ker d₁`, if the Laplacian `d₀†† d₀† + d₁† d₁` has closed
range, then `F` is the sum of the range of the closure `d₀††` of `d₀`, the harmonic space and the
range of `d₁†`. The three summands are pairwise orthogonal. -/
theorem range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun ⊔ harmonicSpace d₀ d₁ ⊔ LinearMap.range d₁†.toFun = ⊤ := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR, ← (isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR).submodule_topologicalClosure_eq]
  exact topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint hd₀ hc₁ hd₁
    hcomplex

end LinearPMap
