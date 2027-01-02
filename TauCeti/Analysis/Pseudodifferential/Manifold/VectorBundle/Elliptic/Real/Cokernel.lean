/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.RealComplexification
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The cokernel of a real elliptic operator and real elliptic complexes

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `V`, `W` smooth real
vector bundles with smooth Riemannian metrics. Let `D : Γ(V) → Γ(W)` be a real elliptic differential
operator (`TauCeti.IsSectionElliptic`) and `D' : Γ(W) → Γ(V)` a formal adjoint of `D` for `μ` and
the metrics (`LinearMap.IsFormalAdjoint`). This file proves the Fredholm alternative for `D` on
smooth sections:

`Γ(W) = D Γ(V) ⊕ ker D'`

(`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`). It holds more generally for a
real operator `D` whose complexification is an elliptic classical pseudodifferential operator
(`isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap` in the namespace
`TauCeti.IsSectionClassicalElliptic`). Thus `D u = f` has a smooth solution exactly when `f` is
`L²`-orthogonal to `ker D'`
(`TauCeti.IsSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero`), and `ker D'` is
finite-dimensional (`TauCeti.IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint`). So the
cokernel `Γ(W) ⧸ D Γ(V)` of `D` is represented by the smooth solutions of `D' v = 0`, and has
their dimension
(`TauCeti.IsSectionElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`), so the
index of `D` is `dim ker D - dim ker D'`
(`TauCeti.IsSectionElliptic.index_eq_finrank_sub_of_isFormalAdjoint`).
The kernel of `D` is finite-dimensional as well (`TauCeti.IsSectionElliptic.finiteDimensional_ker`),
and so is its cokernel `Γ(W) ⧸ D Γ(V)` for any real elliptic `D`, with no measure, metric or formal
adjoint (`TauCeti.IsSectionElliptic.finiteDimensional_coker`). Both hold more generally for a real
operator whose complexification is an elliptic classical pseudodifferential operator
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_of_complexifyLinearMap`,
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker_of_complexifyLinearMap`).
The same splitting `Γ(W) = D Γ(V) ⊕ ker D'` holds when only `D' ∘ D` is elliptic and formally
self-adjoint, provided the range of `D` meets `ker D'` trivially and the range of `D'` meets
`ker D` trivially (`TauCeti.IsSectionElliptic.isCompl_range_ker_of_disjoint`), for instance for a
metric connection and its formal adjoint.

For instance, the Atiyah–Hitchin–Singer operator `δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` of an
oriented Riemannian four-manifold is elliptic
(`TauCeti.SeibergWitten.isSectionElliptic_asdDeformationSection`), and the kernel of its formal
adjoint consists of the closed functions and the closed self-dual forms
(`TauCeti.SeibergWitten.ker_asdDeformationFormalAdjoint`), the harmonic representatives of
`H⁰ ⊕ H⁺`. Applied to `δ₀` and its formal adjoint read on sections, the decomposition above says
that these harmonic forms complement the range of `δ₀`, the complement through which its
determinant line is identified with that of the harmonic model.

**Complexification.** The elliptic theory of `TauCeti.IsSectionClassicalElliptic` is set up for
complex bundles. The complexification `D_ℂ` of `D` (`ContMDiffSection.complexifyLinearMap`),
acting on the sections of the complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W`, is an elliptic classical
pseudodifferential operator
(`TauCeti.complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.isSectionClassicalElliptic_complexifyLinearMap_iff`). The complexified metric
`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`
(`Bundle.ContMDiffRiemannianMetric.complexification`) is invariant under multiplication by `i`,
and for it the complexification `D'_ℂ` of `D'` is a formal adjoint of `D_ℂ`, since `D_ℂ` and
`D'_ℂ` act on real and imaginary parts separately
(`LinearMap.IsFormalAdjoint.complexifyLinearMap`). The complex decomposition
`Γ(ℂ ⊗ W) = D_ℂ Γ(ℂ ⊗ V) ⊕ ker D'_ℂ`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`) then gives the real one
by taking real parts.

**Elliptic complexes.** Let `Γ(V) --P--> Γ(W) --Q--> Γ(U)` be real operators between bundles with
Riemannian metrics, with formal adjoints `P'` and `Q'` for `μ` and the metrics, such that the
Laplacian `Δ = P P' + Q' Q` at `W` is an elliptic differential operator, for instance the de Rham
complex with `P = d`, `Q = d` and the codifferentials. The Laplacian is its own formal adjoint
(`LinearMap.IsFormalAdjoint.isFormalAdjoint_comp_add_comp`) and its kernel is `ker P' ⊓ ker Q`
(`LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`), so the decomposition above, applied to
`Δ`, gives `Γ(W) = Δ Γ(W) ⊕ (ker P' ⊓ ker Q)`
(`TauCeti.IsSectionElliptic.isCompl_range_comp_add_comp_ker_inf_ker`), with finite-dimensional
space of harmonic sections `ker P' ⊓ ker Q`
(`TauCeti.IsSectionElliptic.finiteDimensional_ker_inf_ker`).
Expanding `Δ w = P (P' w) + Q' (Q w)` gives the smooth Hodge decomposition
`Γ(W) = P Γ(V) + (ker P' ⊓ ker Q) + Q' Γ(U)`
(`TauCeti.IsSectionElliptic.range_sup_ker_inf_ker_sup_range_eq_top`). When `Q ∘ P = 0`, the
summand `Q' (Q w)` of a section killed by `Q` lies in the range of `Q'` and in the kernel of `Q`,
which meet trivially (`LinearMap.IsFormalAdjoint.disjoint_range_ker`), so it vanishes. Hence
`ker Q = P Γ(V) ⊕ (ker P' ⊓ ker Q)`
(`TauCeti.IsSectionElliptic.ker_eq_range_sup_ker_inf_ker`): the smooth cohomology
`ker Q ⧸ range P` at `W` is isomorphic to the space of harmonic sections
(`TauCeti.IsSectionElliptic.kerQuotientRangeEquiv`) and is finite-dimensional
(`TauCeti.IsSectionElliptic.finiteDimensional_ker_quotient_range`). These are the real forms of the
smooth Hodge theory of complex elliptic complexes of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge`, here with no
common order of `P` and `Q` and no condition on them beyond the ellipticity of `Δ`. Both are
instances of the linear algebra of `TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition`
(`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`,
`LinearMap.kerQuotientRangeEquivOfCodisjoint`). In its terms, the operators `P`, `Q`, `P'` and `Q'`
have a Hodge decomposition (`TauCeti.IsSectionElliptic.hasHodgeDecomposition`).

## Main results

* `TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`: `Γ(W) = D Γ(V) ⊕ ker D'` on
  smooth sections.
* `isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the same for a real operator `D` whose complexification is
  an elliptic classical pseudodifferential operator.
* `TauCeti.IsSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero`: `D u = f` is solvable
  exactly when `f` is orthogonal to `ker D'`.
* `TauCeti.IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint`: `ker D'` is
  finite-dimensional.
* `TauCeti.IsSectionElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`: `ker D'`
  has the dimension of the cokernel of `D`.
* `TauCeti.IsSectionElliptic.index_eq_finrank_sub_of_isFormalAdjoint`: the index of `D` on
  smooth sections is `dim ker D - dim ker D'`.
* `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_of_complexifyLinearMap`,
  `TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker_of_complexifyLinearMap`: `ker D` and
  `Γ(W) ⧸ D Γ(V)` are finite-dimensional for a real operator `D` whose complexification is an
  elliptic classical pseudodifferential operator.
* `finiteDimensional_ker_of_isFormalAdjoint_of_complexifyLinearMap` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for such a `D`, the kernel of a formal adjoint is
  finite-dimensional.
* `TauCeti.IsSectionElliptic.finiteDimensional_ker`: `ker D` is finite-dimensional.
* `TauCeti.IsSectionElliptic.finiteDimensional_coker`: `Γ(W) ⧸ D Γ(V)` is finite-dimensional.
* `TauCeti.IsSectionElliptic.isCompl_range_ker_of_disjoint`: `Γ(W) = D Γ(V) ⊕ ker D'` when only
  `D' ∘ D` is elliptic.
* `TauCeti.IsSectionElliptic.isCompl_range_comp_add_comp_ker_inf_ker`: the Laplacian of a real
  elliptic complex satisfies `Γ(W) = Δ Γ(W) ⊕ (ker P' ⊓ ker Q)`.
* `TauCeti.IsSectionElliptic.finiteDimensional_ker_inf_ker`: the harmonic sections form a
  finite-dimensional space.
* `TauCeti.IsSectionElliptic.range_sup_ker_inf_ker_sup_range_eq_top`,
  `TauCeti.IsSectionElliptic.ker_eq_range_sup_ker_inf_ker`: the smooth Hodge decomposition.
* `TauCeti.IsSectionElliptic.kerQuotientRangeEquiv`,
  `TauCeti.IsSectionElliptic.sub_kerQuotientRangeEquiv_mk_mem_range`,
  `TauCeti.IsSectionElliptic.finiteDimensional_ker_quotient_range`,
  `TauCeti.IsSectionElliptic.finrank_ker_quotient_range`: the smooth cohomology is
  finite-dimensional and represented by the harmonic sections.
* `TauCeti.IsSectionElliptic.hasHodgeDecomposition`: a real elliptic complex with formal adjoints
  has a Hodge decomposition in the sense of `LinearMap.HasHodgeDecomposition`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint),
  and §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§9 and 11
  (the range of an elliptic operator on a compact manifold and its orthogonal complement).
-/

public section

noncomputable section

open Bundle MeasureTheory ContMDiffSection
open scoped ContDiff Manifold TensorProduct RealInnerProductSpace TauCeti.Complexification

namespace TauCeti

/-! ### The kernel -/

section Kernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

section Classical

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)] {m : ℝ}

/-- **The kernel of a real elliptic pseudodifferential operator is finite-dimensional.** On a
compact manifold, if the complexification of a real operator `D : Γ(V) → Γ(W)` is an elliptic
classical pseudodifferential operator, the smooth solutions of `D u = 0` form a finite-dimensional
real vector space. The operator `D` need not be a differential operator. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_of_complexifyLinearMap
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (LinearMap.ker D) :=
  ContMDiffSection.finiteDimensional_ker_of_complexifyLinearMap
    (hDe.finiteDimensional_ker_restrictScalars hD)

/-- **The cokernel of a real elliptic pseudodifferential operator is finite-dimensional.** On a
compact manifold, if the complexification of a real operator `D : Γ(V) → Γ(W)` is an elliptic
classical pseudodifferential operator, the cokernel `Γ(W) ⧸ D Γ(V)` of `D` acting on smooth sections
is finite-dimensional. This is the real form of
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`. -/
theorem IsSectionClassicalElliptic.finiteDimensional_coker_of_complexifyLinearMap
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) :
    FiniteDimensional ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) := by
  have := hDe.finiteDimensional_coker hD
  have : FiniteDimensional ℝ (_ ⧸ LinearMap.range (complexifyLinearMap D)) :=
    Module.Finite.trans ℂ _
  exact finiteDimensional_quotient_range_of_complexifyLinearMap
    (Submodule.Quotient.restrictScalarsEquiv ℝ _).symm.finiteDimensional

end Classical

/-- **The kernel of a real elliptic operator is finite-dimensional.** On a compact manifold, the
smooth solutions of `D u = 0` for a real elliptic differential operator `D : Γ(V) → Γ(W)` form a
finite-dimensional real vector space. -/
theorem IsSectionElliptic.finiteDimensional_ker
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) : FiniteDimensional ℝ (LinearMap.ker D) :=
  ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).finiteDimensional_ker_of_complexifyLinearMap
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD)

/-- **The cokernel of a real elliptic operator is finite-dimensional.** On a compact manifold, the
cokernel `Γ(W) ⧸ D Γ(V)` of a real elliptic differential operator `D : Γ(V) → Γ(W)` acting on
smooth sections is finite-dimensional. This is the real form of
`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`, and involves no measure, metric or
formal adjoint. -/
theorem IsSectionElliptic.finiteDimensional_coker
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) :
    FiniteDimensional ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) :=
  ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).finiteDimensional_coker_of_complexifyLinearMap
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD)

end Kernel

/-! ### The cokernel -/

section Cokernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] in
/-- **The formal adjoint of a real elliptic pseudodifferential operator has a finite-dimensional
kernel.** On a compact manifold, let `D : Γ(V) → Γ(W)` be a real operator whose complexification is
an elliptic classical pseudodifferential operator, between bundles with Riemannian metrics, and
`D'` a formal adjoint of `D` for these metrics and a measure which is finite and positive on
nonempty open sets. Then the smooth solutions of `D' v = 0` form a finite-dimensional real vector
space, since the cokernel of `D` is finite-dimensional
(`LinearMap.IsFormalAdjoint.finiteDimensional_ker_of_finiteDimensional_coker`). -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_of_isFormalAdjoint_of_complexifyLinearMap
    [μ.IsOpenPosMeasure] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)]
    [∀ x, IsComplexificationTopology (V x)] [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)]
    [∀ x, IsComplexificationTopology (W x)] {m : ℝ}
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (hDD' : D.IsFormalAdjoint D' μ) :
    FiniteDimensional ℝ (LinearMap.ker D') := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have := hDe.finiteDimensional_coker_of_complexifyLinearMap hD
  exact hDD'.finiteDimensional_ker_of_finiteDimensional_coker

section Classical

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)] {m : ℝ}

/-- The complexification of a real elliptic pseudodifferential operator and of its formal adjoint
satisfy the complex Fredholm alternative, `Γ(ℂ ⊗ W) = D_ℂ Γ(ℂ ⊗ V) ⊕ ker D'_ℂ`. This is the input
of the real statement below. -/
private theorem IsSectionClassicalElliptic.isCompl_range_ker_complexifyLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (hDD' : D.IsFormalAdjoint D' μ) :
    IsCompl (LinearMap.range (complexifyLinearMap D))
      (LinearMap.ker (complexifyLinearMap D')) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  -- Install the complexified metrics on the fibres of `ℂ ⊗ V` and `ℂ ⊗ W`, keeping their
  -- topologies and their real and complex module structures.
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V
  let g' := ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ G W
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] V x) := g.complexificationNormedAddCommGroup
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] W x) := g'.complexificationNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] V x) := g.complexificationRealInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] W x) := g'.complexificationRealInnerProductSpace
  have hV (x : M) (v w : ℂ ⊗[ℝ] V x) : ⟪v, w⟫ = g.complexification.inner x v w :=
    g.complexificationRealInnerProductSpace_inner x v w
  have hW (x : M) (v w : ℂ ⊗[ℝ] W x) : ⟪v, w⟫ = g'.complexification.inner x v w :=
    g'.complexificationRealInnerProductSpace_inner x v w
  have := g.isContMDiffRiemannianBundle_complexification
  have := g'.isContMDiffRiemannianBundle_complexification
  -- `D'_ℂ` is a formal adjoint of `D_ℂ`: both act on real and imaginary parts separately.
  have hadj : ((complexifyLinearMap D).restrictScalars ℝ).IsFormalAdjoint
      ((complexifyLinearMap D').restrictScalars ℝ) μ :=
    hDD'.complexifyLinearMap (n := ∞)
  -- The complexified metrics are invariant under multiplication by `i`.
  have hE (x : M) (v w : ℂ ⊗[ℝ] V x) : ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫ := by
    rw [hV, hV, g.complexification_inner_smul_I]
  have hF (x : M) (v w : ℂ ⊗[ℝ] W x) : ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫ := by
    rw [hW, hW, g'.complexification_inner_smul_I]
  exact hDe.isCompl_range_ker_of_isFormalAdjoint hμ hE hF hD hadj

/-- **The smooth sections are the range of a real elliptic pseudodifferential operator plus the
kernel of its formal adjoint.** On a compact manifold with a finite measure `μ` having a smooth
positive density, let `D : Γ(V) → Γ(W)` be a real operator whose complexification is an elliptic
classical pseudodifferential operator, between bundles with smooth Riemannian metrics, and `D'` a
formal adjoint of `D` for `μ` and these metrics. Then `Γ(W) = D Γ(V) ⊕ ker D'`, so the smooth
solutions of `D' v = 0` represent the cokernel of `D`. This is the real form of
`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`. -/
theorem IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D)) (hDD' : D.IsFormalAdjoint D' μ) :
    IsCompl (LinearMap.range D) (LinearMap.ker D') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  refine ⟨hDD'.disjoint_range_ker, codisjoint_iff.2 (eq_top_iff.2 fun f _ ↦ ?_)⟩
  -- Decompose `1 ⊗ f = D_ℂ u + v` with `D'_ℂ v = 0` and take real parts.
  obtain ⟨_, ⟨u, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.1
    ((hDe.isCompl_range_ker_complexifyLinearMap hμ hD hDD').sup_eq_top ▸
      Submodule.mem_top (x := oneTmulLinearMap I₀ G ∞ W f))
  refine Submodule.mem_sup.2 ⟨_, ⟨realPartLinearMap I₀ F ∞ V u, rfl⟩,
    realPartLinearMap I₀ G ∞ W v, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ← realPartLinearMap_complexifyLinearMap, LinearMap.mem_ker.1 hv,
      map_zero]
  · simpa using congrArg (realPartLinearMap I₀ G ∞ W) huv

end Classical

namespace IsSectionElliptic

/-- **The smooth sections are the range of a real elliptic operator plus the kernel of its formal
adjoint.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`D : Γ(V) → Γ(W)` be a real elliptic differential operator between bundles with smooth Riemannian
metrics, and `D'` a formal adjoint of `D` for `μ` and these metrics. Then `Γ(W) = D Γ(V) ⊕ ker D'`,
so the smooth solutions of `D' v = 0` represent the cokernel of `D`. It is the case of
differential operators of
`IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap`. -/
theorem isCompl_range_ker_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    IsCompl (LinearMap.range D) (LinearMap.ker D') :=
  ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).isCompl_range_ker_of_isFormalAdjoint_of_complexifyLinearMap hμ
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD) hDD'

/-- **Solvability of a real elliptic equation.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the equation `D u = f` has a
smooth solution exactly when `f` is `L²`-orthogonal to every smooth solution of `D' v = 0`. This is
the real form of `TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`.
-/
theorem exists_eq_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) (f : Cₛ^∞⟮I₀; G, W⟯) :
    (∃ u, D u = f) ↔ ∀ v ∈ LinearMap.ker D', ∫ x, ⟪f x, v x⟫ ∂μ = 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have hK (σ : Cₛ^∞⟮I₀; G, W⟯) : IsCompact σ.tsupport :=
    (ContMDiffSection.isClosed_tsupport σ).isCompact
  -- `∫ ⟪D u, v⟫ dμ = ∫ ⟪u, D' v⟫ dμ = 0` for `v ∈ ker D'`.
  have horth (u : Cₛ^∞⟮I₀; F, V⟯) (v) (hv : v ∈ LinearMap.ker D') : ∫ x, ⟪D u x, v x⟫ ∂μ = 0 := by
    rw [hDD'.integral_inner_eq (.inr (hK v)), LinearMap.mem_ker.1 hv]
    simp
  refine ⟨fun ⟨u, hu⟩ v hv ↦ hu ▸ horth u v hv, fun h ↦ ?_⟩
  -- Write `f = D u + v` with `v ∈ ker D'`; then `∫ ‖v‖² dμ = ∫ ⟪f, v⟫ dμ = 0`.
  obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD').sup_eq_top ▸ Submodule.mem_top (x := f))
  refine ⟨u, ?_⟩
  have h0 : ∫ x, ⟪v x, v x⟫ ∂μ = 0 := by
    have := h v hv
    simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left] at this
    rwa [integral_add (integrable_inner (.inr (hK v))) (integrable_inner (.inr (hK v))),
      horth u v hv, zero_add] at this
  simp [eq_zero_of_integral_inner_self_eq_zero (hK v) h0]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] in
/-- **The formal adjoint of a real elliptic operator has a finite-dimensional kernel.** Under the
hypotheses of `TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the smooth
solutions of `D' v = 0` form a finite-dimensional real vector space. -/
theorem finiteDimensional_ker_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    FiniteDimensional ℝ (LinearMap.ker D') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).finiteDimensional_ker_of_isFormalAdjoint_of_complexifyLinearMap
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD) hDD'

/-- **The kernel of the formal adjoint has the dimension of the cokernel.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the smooth solutions of
`D' v = 0` have the dimension of the cokernel `Γ(W) ⧸ D Γ(V)` of `D` acting on smooth sections,
which involves neither `μ` nor the metrics. -/
theorem finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    Module.finrank ℝ (LinearMap.ker D') =
      Module.finrank ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD')).finrank_eq.symm

/-- **The index of a real elliptic operator is `dim ker D - dim ker D'`.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint`, the index of `D` on smooth
sections (`LinearMap.index`) is the dimension of its kernel minus that of the kernel of its formal
adjoint `D'`. -/
theorem index_eq_finrank_sub_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (hDD' : D.IsFormalAdjoint D' μ) :
    D.index = (Module.finrank ℝ (LinearMap.ker D) : ℤ) - Module.finrank ℝ (LinearMap.ker D') :=
  LinearMap.index_eq_finrank_sub_of_isCompl D
    (isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hDD')

end IsSectionElliptic

end Cokernel

/-! ### Splittings by operators `D` with `D' ∘ D` elliptic -/

section Splitting

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The splitting `Γ(W) = D Γ(V) ⊕ ker D'` when `D' ∘ D` is elliptic.** Let
`D : Γ(V) → Γ(W)` and `D' : Γ(W) → Γ(V)` be such that `D' ∘ D` is an elliptic differential operator
and formally self-adjoint. If the range of `D` meets the kernel of `D'` trivially and the range of
`D'` meets the kernel of `D` trivially, then `Γ(W) = D Γ(V) ⊕ ker D'`, although `D` need not be
elliptic. This is `LinearMap.isCompl_range_ker_of_codisjoint` applied to the splitting
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint` for `D' ∘ D`. -/
theorem IsSectionElliptic.isCompl_range_ker_of_disjoint
    {hL : D' ∘ₗ D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hLe : IsSectionElliptic ⟨D' ∘ₗ D, hL⟩)
    (hLL : (D' ∘ₗ D).IsFormalAdjoint (D' ∘ₗ D) μ)
    (hDk : Disjoint (LinearMap.range D) (LinearMap.ker D'))
    (hD'k : Disjoint (LinearMap.range D') (LinearMap.ker D)) :
    IsCompl (LinearMap.range D) (LinearMap.ker D') :=
  LinearMap.isCompl_range_ker_of_codisjoint
    (isCompl_range_ker_of_isFormalAdjoint hμ hL hLe hLL).codisjoint hDk hD'k

end Splitting

/-! ### Elliptic complexes -/

section Complex

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G W]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {U : M → Type*} [TopologicalSpace (TotalSpace L U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle L U] [VectorBundle ℝ L U]
  [IsContinuousRiemannianBundle L U]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); L, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {k : ℕ}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hΔ : P ∘ₗ P' + Q' ∘ₗ Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ k)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

namespace IsSectionElliptic

include hμ in
/-- **The Hodge decomposition at a term of a real elliptic complex.** On a compact manifold with a
finite measure `μ` having a smooth positive density, let `P : Γ(V) → Γ(W)` and `Q : Γ(W) → Γ(U)`
be real operators between bundles with Riemannian metrics, with formal adjoints `P'` and `Q'` for
`μ` and the metrics, such that the Laplacian `Δ = P P' + Q' Q` at `W` is an elliptic differential
operator. Then `Γ(W) = Δ Γ(W) ⊕ (ker P' ⊓ ker Q)`: every smooth section `f` of `W` is `Δ w + h`
for a smooth section `w` and a unique harmonic section `h`, killed by `P'` and `Q`. -/
theorem isCompl_range_comp_add_comp_ker_inf_ker (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) :
    IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  rw [← hPP'.ker_comp_add_comp_eq_inf_ker hQQ']
  exact isCompl_range_ker_of_isFormalAdjoint hμ hΔ hΔe
    (hPP'.isFormalAdjoint_comp_add_comp hQQ')

include hμ in
/-- **The harmonic sections of a real elliptic complex form a finite-dimensional space.** Under the
hypotheses of `TauCeti.IsSectionElliptic.isCompl_range_comp_add_comp_ker_inf_ker`, the smooth
sections of `W` killed by `P'` and `Q` form a finite-dimensional real vector space. -/
theorem finiteDimensional_ker_inf_ker (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) :
    FiniteDimensional ℝ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  rw [← hPP'.ker_comp_add_comp_eq_inf_ker hQQ']
  exact finiteDimensional_ker hΔ hΔe

include hμ in
/-- **The smooth Hodge splitting at a term of a real elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionElliptic.isCompl_range_comp_add_comp_ker_inf_ker`, the smooth sections of `W`
are the sums of an element of the range of `P`, a smooth harmonic section, killed by `P'` and `Q`,
and an element of the range of `Q'`. This is the real form of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`. -/
theorem range_sup_ker_inf_ker_sup_range_eq_top (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) :
    LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔ LinearMap.range Q' = ⊤ :=
  LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint
    (isCompl_range_comp_add_comp_ker_inf_ker hμ hΔ hΔe hPP' hQQ').codisjoint

include hμ in
/-- **Closed smooth sections of a real elliptic complex are exact up to harmonic ones.** Under the
hypotheses of `TauCeti.IsSectionElliptic.isCompl_range_comp_add_comp_ker_inf_ker`, if
`Q ∘ P = 0`, a smooth section `f` of `W` with `Q f = 0` is the sum of an element of the range of
`P` and a smooth harmonic section, killed by `P'` and `Q`. This is the real form of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`. -/
theorem ker_eq_range_sup_ker_inf_ker (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  haveI := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint
    (isCompl_range_comp_add_comp_ker_inf_ker hμ hΔ hΔe hPP' hQQ').codisjoint
    hQQ'.symm.disjoint_range_ker hQP

include hμ in
/-- **The smooth cohomology of a real elliptic complex is represented by harmonic sections.** Under
the hypotheses of `TauCeti.IsSectionElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology
`ker Q ⧸ range P` of the complex of smooth sections at `W` is isomorphic to the space of smooth
harmonic sections, killed by `P'` and `Q`. The inverse sends a harmonic section to its class
(`TauCeti.IsSectionElliptic.kerQuotientRangeEquiv_symm_apply`). This is the real form of
`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`. -/
noncomputable def kerQuotientRangeEquiv (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) :
    (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) ≃ₗ[ℝ]
      ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  haveI := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  haveI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  LinearMap.kerQuotientRangeEquivOfCodisjoint
    (isCompl_range_comp_add_comp_ker_inf_ker hμ hΔ hΔe hPP' hQQ').codisjoint
    hPP'.disjoint_range_ker hQQ'.symm.disjoint_range_ker hQP

/-- The isomorphism `TauCeti.IsSectionElliptic.kerQuotientRangeEquiv` sends the class of a smooth
harmonic section to itself: its inverse sends a smooth section `h` of `W` with `P' h = 0` and
`Q h = 0` to the class of `h` in `ker Q ⧸ range P`. -/
@[simp]
theorem kerQuotientRangeEquiv_symm_apply (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0)
    (h : ↥(LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    (kerQuotientRangeEquiv hμ hΔ hΔe hPP' hQQ' hQP).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquiv, LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply]

/-- **The harmonic representative of a smooth cohomology class.** The isomorphism
`TauCeti.IsSectionElliptic.kerQuotientRangeEquiv` sends the class of a smooth section `f` of `W`
with `Q f = 0` to a smooth harmonic section differing from `f` by an element of the range of `P`. -/
theorem sub_kerQuotientRangeEquiv_mk_mem_range (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0)
    (f : LinearMap.ker Q) :
    (f : Cₛ^∞⟮I₀; G, W⟯) - (kerQuotientRangeEquiv hμ hΔ hΔe hPP' hQQ' hQP
      (Submodule.Quotient.mk f) : Cₛ^∞⟮I₀; G, W⟯) ∈ LinearMap.range P := by
  rw [kerQuotientRangeEquiv]
  exact LinearMap.sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range _ _ _ hQP f

include hμ in
/-- **The smooth cohomology of a real elliptic complex is finite-dimensional.** Under the
hypotheses of `TauCeti.IsSectionElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology
`ker Q ⧸ range P` of the complex of smooth sections `Γ(V) --P--> Γ(W) --Q--> Γ(U)` at `W` is
finite-dimensional. -/
theorem finiteDimensional_ker_quotient_range (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) :
    FiniteDimensional ℝ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) :=
  have := finiteDimensional_ker_inf_ker hμ hΔ hΔe hPP' hQQ'
  (kerQuotientRangeEquiv hμ hΔ hΔe hPP' hQQ' hQP).symm.finiteDimensional

include hμ in
/-- **Hodge theorem for the smooth cohomology of a real elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology `ker Q ⧸ range P` of the
complex of smooth sections at `W` has the dimension of the space of smooth harmonic sections,
killed by `P'` and `Q`. -/
theorem finrank_ker_quotient_range (hΔe : IsSectionElliptic ⟨_, hΔ⟩)
    (hPP' : P.IsFormalAdjoint P' μ) (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) :
    Module.finrank ℝ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) =
      Module.finrank ℝ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  (kerQuotientRangeEquiv hμ hΔ hΔe hPP' hQQ' hQP).finrank_eq

include hμ in
/-- **Elliptic complexes have a Hodge decomposition.** Let `P : Γ(V) → Γ(W)` and
`Q : Γ(W) → Γ(U)` be operators with `Q ∘ P = 0` between the smooth sections of bundles with
Riemannian metrics over a compact manifold, with formal adjoints `P'` and `Q'` for a smooth positive
density. If the Laplacian `P P' + Q' Q` is an elliptic differential operator, then `P` and `Q` have
a Hodge decomposition with respect to `P'` and `Q'` (`LinearMap.HasHodgeDecomposition`). -/
theorem hasHodgeDecomposition (hΔe : IsSectionElliptic ⟨_, hΔ⟩) (hPP' : P.IsFormalAdjoint P' μ)
    (hQQ' : Q.IsFormalAdjoint Q' μ) (hQP : Q ∘ₗ P = 0) : P.HasHodgeDecomposition Q P' Q' := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  refine ⟨hQP, ?_, hPP'.disjoint_range_ker, hPP'.symm.disjoint_range_ker, hQQ'.disjoint_range_ker,
    hQQ'.symm.disjoint_range_ker,
    (isCompl_range_comp_add_comp_ker_inf_ker hμ hΔ hΔe hPP' hQQ').codisjoint⟩
  -- `P' Q'` is a formal adjoint of `Q P = 0`.
  have h0 : (0 : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; L, U⟯).IsFormalAdjoint (P' ∘ₗ Q') μ := by
    rw [← hQP, LinearMap.isFormalAdjoint_iff]
    intro u w _
    simp only [LinearMap.comp_apply]
    rw [hQQ'.integral_inner_eq (.inr w.isClosed_tsupport.isCompact),
      hPP'.integral_inner_eq (.inl u.isClosed_tsupport.isCompact)]
  exact h0.unique .zero

end IsSectionElliptic

end Complex

end TauCeti
