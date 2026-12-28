/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Elliptic operators are Fredholm on the Besov and Hölder–Zygmund spaces

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M` modelled on `ℝⁿ`, `n ≠ 0`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`. For square chart partitions `A` and `B` of the
dual-density bundles of `E` and `F`, it acts on distributional sections as a bounded operator
`B^s_{p,q}(A) → B^{s - m}_{p,q}(B)`, for every real `s` and all `1 ≤ p, q ≤ ∞`
(`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`), which for `p = q = ∞` is the
operator `𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces, and restricts to the little Besov
spaces `b^s_{p,∞}(A) → b^{s - m}_{p,∞}(B)`
(`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialCLM`). This file proves that all
these operators are Fredholm, including at the endpoints `p, q ∈ {1, ∞}`.

## Main results

All are in the namespace `TauCeti.IsSectionClassicalElliptic`. The first four have forms for the
little Besov spaces, such as `isFredholm_littleBesovSectionPseudodifferentialCLM`.

* `isFredholm_besovSectionPseudodifferentialCLM`: the operator is Fredholm.
* `index_besovSectionPseudodifferentialCLM`: its index over `ℝ` is `2 * P.index`, twice the index of
  `P` acting on smooth sections, whatever `s`, `p` and `q`.
* `besovSectionPseudodifferentialCLM_eq_zero_iff`: its kernel consists of the smooth solutions of
  `P w = 0`.
* `mem_range_besovSectionPseudodifferentialCLM_iff`: the equation `P u = f` is solvable in
  `B^s_{p,q}(A)`, for `f` in `B^{s - m}_{p,q}(B)`, exactly when `f` vanishes at the dual-density
  tests killed by the density transpose `Pᵗ` of `P`.
* `finrank_quotient_range_besovSectionPseudodifferentialCLM`: the cokernel has the dimension of the
  kernel of `Pᵗ`, so these conditions are finitely many and independent.

## The argument

These spaces consist of distributional sections, contain the smooth ones, and satisfy elliptic
regularity: if `P u` is `B^{s - m}_{p,q}` then `u` is `B^s_{p,q}`
(`TauCeti.SquareChartPartition.memBesov_extendBundleDistributionCLM_iff`), and likewise for the
little Besov spaces. So the results are cases of those for Banach spaces of distributional sections,
such as `TauCeti.IsSectionClassicalElliptic.isFredholm_of_forall_eq_extendBundleDistributionCLM`.
Neither the compactness of the inclusions between Besov spaces nor the density of the smooth
sections, which fails when `p` or `q` is infinite, is used.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 19.2.1 (the Fredholm property on the Sobolev spaces).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.32)–(3.34)
  (the Zygmund spaces and the mapping theorem on them).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest SquareChartPartition

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {φ : ContDiffBump (0 : CoordinateSpace n)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Elliptic regularity on the Besov spaces, for elements of the Besov spaces. -/
private theorem exists_besovSpace_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (f : B.besovSpace φ (s - m) p q)
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      B.besovToDistribution φ (s - m) p q f) :
    ∃ v, A.besovToDistribution φ s p q v = u :=
  have hu : A.MemBesov φ s p q u := (A.memBesov_extendBundleDistributionCLM_iff B hP hPe).1
    (h ▸ B.memBesov_besovToDistribution φ f)
  ⟨A.ofMemBesov φ hu, by simp⟩

omit [NeZero n] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] [VectorBundle ℂ W F] in
/-- The Besov spaces contain the smooth sections. -/
private theorem exists_besovSpace_eq_ofSection (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ v, B.besovToDistribution φ s p q v =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W f :=
  ⟨B.ofMemBesov φ (B.memBesov_of_singularSupport_eq_empty φ
    (BundleDistribution.singularSupport_ofSection_eq_empty f.contMDiff)), by simp⟩

omit [Fact (1 ≤ q)] in
/-- Elliptic regularity on the little Besov spaces, for elements of the little Besov spaces. -/
private theorem exists_littleBesovSpace_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (f : B.littleBesovSpace φ (s - m) p)
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      B.besovToDistribution φ (s - m) p ∞ f) :
    ∃ v : A.littleBesovSpace φ s p, A.besovToDistribution φ s p ∞ v = u :=
  have hu : A.MemLittleBesov φ s p u :=
    (A.memLittleBesov_extendBundleDistributionCLM_iff B hP hPe).1
      (h ▸ (B.mem_littleBesovSpace_iff_memLittleBesov φ).1 f.property)
  ⟨A.ofMemLittleBesov φ hu, by simp⟩

omit [Fact (1 ≤ q)] [NeZero n] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] [VectorBundle ℂ W F] in
/-- The little Besov spaces contain the smooth sections. -/
private theorem exists_littleBesovSpace_eq_ofSection
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ v : B.littleBesovSpace φ s p, B.besovToDistribution φ s p ∞ v =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W f :=
  ⟨B.ofMemLittleBesov φ (B.memLittleBesov_of_singularSupport_eq_empty φ
    (BundleDistribution.singularSupport_ofSection_eq_empty f.contMDiff)), by simp⟩

/-! ### Besov spaces -/

/-- **Elliptic operators are Fredholm on the Besov spaces of distributional sections.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `A` and `B` be square chart partitions of the dual-density bundles of
`E` and `F`. For every real `s` and `1 ≤ p, q ≤ ∞`, the action of `P` on distributional sections is
a Fredholm operator `B^s_{p,q}(A) → B^{s - m}_{p,q}(B)`. For `p = q = ∞` this is the operator
`𝒞^s → 𝒞^{s - m}` between the Hölder–Zygmund spaces. -/
theorem isFredholm_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialCLM B φ s p q hP).IsFredholm :=
  hPe.isFredholm_of_forall_eq_extendBundleDistributionCLM hP
    (i := A.besovToDistribution φ s p q)
    (j := B.besovToDistribution φ (s - m) p q)
    (A.besovToDistribution_injective φ)
    (B.besovToDistribution_injective φ) (fun u ↦ by simp)
    (exists_besovSpace_eq A B hP hPe) (exists_besovSpace_eq_ofSection B)

/-- **The index of an elliptic operator on the Besov spaces of distributional sections.** On a
compact manifold of positive dimension, the index over `ℝ` of
`P : B^s_{p,q}(A) → B^{s - m}_{p,q}(B)`, for an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, is twice the index of `P` acting on smooth sections. In particular
it does not depend on `s` nor on the exponents. -/
theorem index_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialCLM B φ s p q hP).index = 2 * P.index :=
  hPe.index_eq_of_forall_eq_extendBundleDistributionCLM hP
    (i := A.besovToDistribution φ s p q)
    (j := B.besovToDistribution φ (s - m) p q)
    (A.besovToDistribution_injective φ)
    (B.besovToDistribution_injective φ) (fun u ↦ by simp)
    (exists_besovSpace_eq A B hP hPe) (exists_besovSpace_eq_ofSection B)

/-- **The kernel of an elliptic operator on the Besov spaces is smooth.** For an elliptic operator
`P` over a compact manifold, an element `u` of `B^s_{p,q}(A)` satisfies `P u = 0` exactly when it is
a smooth section `w` with `P w = 0`. -/
theorem besovSectionPseudodifferentialCLM_eq_zero_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    {u : A.besovSpace φ s p q} :
    A.besovSectionPseudodifferentialCLM B φ s p q hP u = 0 ↔
      ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, P w = 0 ∧
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V w =
          A.besovToDistribution φ s p q u :=
  hPe.apply_eq_zero_iff_of_forall_eq_extendBundleDistributionCLM hP
    (i := A.besovToDistribution φ s p q)
    (j := B.besovToDistribution φ (s - m) p q)
    (B.besovToDistribution_injective φ) fun u ↦ by simp

/-- **Solvability of elliptic equations in the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
with density transpose `Pᵗ`. An element `f` of `B^{s - m}_{p,q}(B)` is `P u` for some `u` in
`B^s_{p,q}(A)` exactly when the distributional section it represents vanishes at every
dual-density test `ψ` of `F` with `Pᵗ ψ = 0`. -/
theorem mem_range_besovSectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (f : B.besovSpace φ (s - m) p q) :
    f ∈ LinearMap.range (A.besovSectionPseudodifferentialCLM B φ s p q hP).toLinearMap ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose ψ = 0 →
          B.besovToDistribution φ (s - m) p q f ψ = 0 :=
  hPe.mem_range_iff_of_forall_eq_extendBundleDistributionCLM hP
    (i := A.besovToDistribution φ s p q)
    (j := B.besovToDistribution φ (s - m) p q)
    (B.besovToDistribution_injective φ) (fun u ↦ by simp)
    (exists_besovSpace_eq A B hP hPe) f

/-- **The cokernel of an elliptic operator on the Besov spaces.** On a compact manifold of positive
dimension, the cokernel of an elliptic operator `P : B^s_{p,q}(A) → B^{s - m}_{p,q}(B)` has the real
dimension of the space of dual-density tests `ψ` of `F` with `Pᵗ ψ = 0`: the compatibility
conditions of `mem_range_besovSectionPseudodifferentialCLM_iff` are independent. -/
theorem finrank_quotient_range_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (B.besovSpace φ (s - m) p q ⧸
        LinearMap.range (A.besovSectionPseudodifferentialCLM B φ s p q hP).toLinearMap) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  hPe.finrank_quotient_range_of_forall_eq_extendBundleDistributionCLM hP
    (i := A.besovToDistribution φ s p q) (j := B.besovToDistribution φ (s - m) p q)
    (B.besovToDistribution_injective φ) (fun u ↦ by simp) (exists_besovSpace_eq A B hP hPe)
    (exists_besovSpace_eq_ofSection B)

/-! ### Little Besov spaces -/

omit [Fact (1 ≤ q)] in
/-- **Elliptic operators are Fredholm on the little Besov spaces of distributional sections.** On a
compact manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, and let `A` and `B` be square chart partitions of the
dual-density bundles of `E` and `F`. For every real `s` and `1 ≤ p ≤ ∞`, the action of `P` on
distributional sections is a Fredholm operator `b^s_{p,∞}(A) → b^{s - m}_{p,∞}(B)`. For `p = ∞` this
is the operator `c^s → c^{s - m}` between the little Hölder–Zygmund spaces. -/
theorem isFredholm_littleBesovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.IsFredholm (E := A.littleBesovSpace φ s p)
      (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialCLM B φ s p hP) :=
  hPe.isFredholm_of_forall_eq_extendBundleDistributionCLM hP
    (X := A.littleBesovSpace φ s p) (Y := B.littleBesovSpace φ (s - m) p)
    (T := A.littleBesovSectionPseudodifferentialCLM B φ s p hP)
    (i := A.besovToDistribution φ s p ∞ ∘ₗ (A.littleBesovSpace φ s p).subtype)
    (j := B.besovToDistribution φ (s - m) p ∞ ∘ₗ (B.littleBesovSpace φ (s - m) p).subtype)
    ((A.besovToDistribution_injective φ).comp Subtype.val_injective)
    ((B.besovToDistribution_injective φ).comp Subtype.val_injective) (fun u ↦ by simp)
    (exists_littleBesovSpace_eq A B hP hPe) (exists_littleBesovSpace_eq_ofSection B)

omit [Fact (1 ≤ q)] in
/-- **The index of an elliptic operator on the little Besov spaces of distributional sections.** On
a compact manifold of positive dimension, the index over `ℝ` of
`P : b^s_{p,∞}(A) → b^{s - m}_{p,∞}(B)`, for an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, is twice the index of `P` acting on smooth sections. In particular
it does not depend on `s` nor on `p`. -/
theorem index_littleBesovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.index (E := A.littleBesovSpace φ s p)
      (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialCLM B φ s p hP) = 2 * P.index :=
  hPe.index_eq_of_forall_eq_extendBundleDistributionCLM hP
    (X := A.littleBesovSpace φ s p) (Y := B.littleBesovSpace φ (s - m) p)
    (T := A.littleBesovSectionPseudodifferentialCLM B φ s p hP)
    (i := A.besovToDistribution φ s p ∞ ∘ₗ (A.littleBesovSpace φ s p).subtype)
    (j := B.besovToDistribution φ (s - m) p ∞ ∘ₗ (B.littleBesovSpace φ (s - m) p).subtype)
    ((A.besovToDistribution_injective φ).comp Subtype.val_injective)
    ((B.besovToDistribution_injective φ).comp Subtype.val_injective) (fun u ↦ by simp)
    (exists_littleBesovSpace_eq A B hP hPe) (exists_littleBesovSpace_eq_ofSection B)

omit [Fact (1 ≤ q)] in
/-- **The kernel of an elliptic operator on the little Besov spaces is smooth.** For an elliptic
operator `P` over a compact manifold, an element `u` of `b^s_{p,∞}(A)` satisfies `P u = 0` exactly
when it is a smooth section `w` with `P w = 0`. -/
theorem littleBesovSectionPseudodifferentialCLM_eq_zero_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    {u : A.littleBesovSpace φ s p} :
    A.littleBesovSectionPseudodifferentialCLM B φ s p hP u = 0 ↔
      ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, P w = 0 ∧
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V w =
          A.besovToDistribution φ s p ∞ u :=
  hPe.apply_eq_zero_iff_of_forall_eq_extendBundleDistributionCLM hP
    (X := A.littleBesovSpace φ s p) (Y := B.littleBesovSpace φ (s - m) p)
    (T := A.littleBesovSectionPseudodifferentialCLM B φ s p hP)
    (i := A.besovToDistribution φ s p ∞ ∘ₗ (A.littleBesovSpace φ s p).subtype)
    (j := B.besovToDistribution φ (s - m) p ∞ ∘ₗ (B.littleBesovSpace φ (s - m) p).subtype)
    ((B.besovToDistribution_injective φ).comp Subtype.val_injective) fun u ↦ by simp

omit [Fact (1 ≤ q)] in
/-- **Solvability of elliptic equations in the little Besov spaces.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m` with density transpose `Pᵗ`. An element `f` of `b^{s - m}_{p,∞}(B)` is `P u` for some `u`
in `b^s_{p,∞}(A)` exactly when the distributional section it represents vanishes at every
dual-density test `ψ` of `F` with `Pᵗ ψ = 0`. -/
theorem mem_range_littleBesovSectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (f : B.littleBesovSpace φ (s - m) p) :
    f ∈ LinearMap.range (A.littleBesovSectionPseudodifferentialCLM B φ s p hP).toLinearMap ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose ψ = 0 →
          B.besovToDistribution φ (s - m) p ∞ f ψ = 0 :=
  hPe.mem_range_iff_of_forall_eq_extendBundleDistributionCLM hP
    (X := A.littleBesovSpace φ s p) (Y := B.littleBesovSpace φ (s - m) p)
    (T := A.littleBesovSectionPseudodifferentialCLM B φ s p hP)
    (i := A.besovToDistribution φ s p ∞ ∘ₗ (A.littleBesovSpace φ s p).subtype)
    (j := B.besovToDistribution φ (s - m) p ∞ ∘ₗ (B.littleBesovSpace φ (s - m) p).subtype)
    ((B.besovToDistribution_injective φ).comp Subtype.val_injective) (fun u ↦ by simp)
    (exists_littleBesovSpace_eq A B hP hPe) f

end TauCeti.IsSectionClassicalElliptic
