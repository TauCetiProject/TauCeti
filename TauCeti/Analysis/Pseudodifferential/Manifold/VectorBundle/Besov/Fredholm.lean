/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Besov.Smooth

/-!
# Elliptic operators are Fredholm on the Besov and Hölder–Zygmund spaces

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, let `E` and `F` be smooth
complex vector bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). For square chart
partitions `A` and `B` of the dual-density bundles of `E` and `F`, it acts on distributional
sections as a bounded operator `B^s_{p,q}(A) → B^{s - m}_{p,q}(B)`
(`TauCeti.SquareChartPartition.besovSectionPseudodifferentialCLM`), for every real `s` and all
`1 ≤ p, q ≤ ∞`, and on the little Besov spaces as a bounded operator
`b^s_{p,∞}(A) → b^{s - m}_{p,∞}(B)`
(`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialCLM`). This file proves that
these operators are Fredholm and determines their kernels, ranges and indices. The case
`p = q = ∞` is that of the Hölder–Zygmund spaces `𝒞^s → 𝒞^{s - m}`, for every real `s`.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `isFredholm_besovSectionPseudodifferentialCLM`: the operator on the Besov spaces is Fredholm.
* `map_ker_besovSectionPseudodifferentialCLM`: its kernel consists of the smooth solutions of
  `P u = 0`.
* `mem_range_besovSectionPseudodifferentialCLM_iff`: **solvability**. An element `S` of
  `B^{s - m}_{p,q}(B)` is `P u` for some `u ∈ B^s_{p,q}(A)` exactly when it vanishes at every
  dual-density test `φ` of `F` with `Pᵗ φ = 0`, for the density transpose `Pᵗ` of `P`.
* `finrank_quotient_range_besovSectionPseudodifferentialCLM`: the cokernel has the dimension of the
  kernel of `Pᵗ`.
* `index_besovSectionPseudodifferentialCLM`: the index is twice the index of `P` on smooth sections.
  In particular it does not depend on `s`, `p`, `q`, nor on the partitions. The factor `2` is
  `dim_ℝ ℂ`.
* `isFredholm_littleBesovSectionPseudodifferentialCLM`,
  `mem_range_littleBesovSectionPseudodifferentialCLM_iff` and
  `index_littleBesovSectionPseudodifferentialCLM`: the Fredholm property, solvability and the index
  on the little Besov spaces.

## The argument

The smooth sections are not dense in `B^s_{p,q}` when `p` or `q` is infinite, so the Fredholm
property and the index cannot be transferred from smooth sections by density. Instead, the operators
are compared with the action of `P` on all distributional sections
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BundleDistribution`). By
elliptic regularity a distributional section `u` with `P u ∈ B^{s - m}_{p,q}` lies in `B^s_{p,q}`
(`TauCeti.SquareChartPartition.memBesov_extendBundleDistributionCLM_iff`), and every distributional
section of `F` is some `P u` plus a smooth section, which lies in every Besov space. So the kernel
and the cokernel of `P` are the same on the Besov spaces as on distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §19.2
  (elliptic operators on a compact manifold without boundary).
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

open BundleTest BundleDistribution SquareChartPartition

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
  (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### The Besov spaces -/

section Besov

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Elliptic regularity: `u` is in `B^s_{p,q}` if `P u` is in `B^{s - m}_{p,q}`. -/
private theorem exists_besovToDistribution_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (y : B.besovSpace φ (s - m) p q)
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      B.besovToDistribution φ (s - m) p q y) :
    ∃ x, A.besovToDistribution φ s p q x = u :=
  ⟨A.ofMemBesov φ ((memBesov_extendBundleDistributionCLM_iff A B hP hPe).1
    (h ▸ B.memBesov_besovToDistribution φ y)), by simp⟩

omit [NeZero n] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] [VectorBundle ℂ W F] in
/-- Smooth sections are in the Besov space. -/
private theorem range_ofContMDiffSection_le_range_besovToDistribution (t : ℝ) :
    LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range (B.besovToDistribution φ t p q) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨B.besovOfContMDiffSection φ t p q f, by simp⟩

/-- Every distributional section of `F` is some `P u` plus an element of the Besov space. -/
private theorem range_sup_range_besovToDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (t : ℝ) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range (B.besovToDistribution φ t p q) = ⊤ :=
  top_unique ((hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection hP).ge.trans
    (sup_le_sup_left (range_ofContMDiffSection_le_range_besovToDistribution B φ p q t) _))

/-- **Elliptic operators are Fredholm on the Besov spaces of distributional sections.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `A` and `B` be square chart partitions of the dual-density bundles of
`E` and `F`. For every real `s` and all `1 ≤ p, q ≤ ∞`, the action of `P` on distributional sections
is a Fredholm operator from the Besov space `B^s_{p,q}` of `A` to the Besov space `B^{s - m}_{p,q}`
of `B`. For `p = q = ∞` these are the Hölder–Zygmund spaces `𝒞^s` and `𝒞^{s - m}`. -/
theorem isFredholm_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialCLM B φ s p q hP).IsFredholm :=
  hPe.isFredholm_of_extendBundleDistributionCLM_apply_eq hP
    (fun u ↦ (A.besovToDistribution_besovSectionPseudodifferentialCLM B hP u).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (range_ofContMDiffSection_le_range_besovToDistribution B φ p q _)

/-- **The kernel of an elliptic operator on the Besov spaces is smooth.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`. The kernel of `P : B^s_{p,q}(A) → B^{s - m}_{p,q}(B)` consists of the smooth solutions of
`P u = 0`. In particular it does not depend on `s`, `p`, nor `q`. -/
theorem map_ker_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (LinearMap.ker (P.restrictScalars ℝ)).map (A.besovOfContMDiffSection φ s p q) =
      LinearMap.ker (A.besovSectionPseudodifferentialCLM B φ s p q hP).toLinearMap := by
  refine LinearMap.map_ker_eq_ker_of_regularity
    (j := B.besovOfContMDiffSection φ (s - m) p q) (fun u ↦ ?_)
    (B.besovOfContMDiffSection_injective φ _ p q) fun u f h ↦ ?_
  · refine B.besovToDistribution_injective φ ?_
    simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection]
  · obtain ⟨v, hv⟩ := hPe.exists_ofContMDiffSection_eq_of_extendBundleDistributionCLM_eq hP
      (u := A.besovToDistribution φ s p q u) (f := f)
      (by simpa using congrArg (B.besovToDistribution φ (s - m) p q) h)
    exact ⟨v, A.besovToDistribution_injective φ (by simpa using hv)⟩

/-- **Solvability of elliptic equations on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
For every real `s` and all `1 ≤ p, q ≤ ∞`, an element `S` of `B^{s - m}_{p,q}(B)` is `P u` for some
`u ∈ B^s_{p,q}(A)` exactly when the distributional section it represents vanishes at every
dual-density test `ψ` of `F` with `Pᵗ ψ = 0`, for the density transpose `Pᵗ` of `P`. -/
theorem mem_range_besovSectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : B.besovSpace φ (s - m) p q} :
    S ∈ LinearMap.range (A.besovSectionPseudodifferentialCLM B φ s p q hP).toLinearMap ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose ψ = 0 →
          B.besovToDistribution φ (s - m) p q S ψ = 0 := by
  rw [← hPe.mem_range_extendBundleDistributionCLM_iff hP, ← Submodule.mem_comap]
  exact SetLike.ext_iff.1 (LinearMap.comap_range_eq_range_of_regularity
    (fun u ↦ (A.besovToDistribution_besovSectionPseudodifferentialCLM B hP u).symm)
    (B.besovToDistribution_injective φ) (exists_besovToDistribution_eq A B φ s p q hP hPe)).symm S

/-- **The cokernel of an elliptic operator on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
The cokernel of `P : B^s_{p,q}(A) → B^{s - m}_{p,q}(B)` has the real dimension of the space of
dual-density tests `ψ` of `F` with `Pᵗ ψ = 0`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_besovSectionPseudodifferentialCLM_iff` are
independent. -/
theorem finrank_quotient_range_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (B.besovSpace φ (s - m) p q ⧸
        LinearMap.range (A.besovSectionPseudodifferentialCLM B φ s p q hP).toLinearMap) =
      Module.finrank ℝ (sectionPseudodifferentialCLM P hP).densityTranspose.ker :=
  (LinearMap.cokerEquivOfRegularity
    (fun u ↦ (A.besovToDistribution_besovSectionPseudodifferentialCLM B hP u).symm)
    (B.besovToDistribution_injective φ) (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (range_sup_range_besovToDistribution B φ p q hP hPe _)).finrank_eq.trans
    (hPe.finrank_quotient_range_extendBundleDistributionCLM hP)

/-- **The index of an elliptic operator on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
For every real `s` and all `1 ≤ p, q ≤ ∞`, the index of `P : B^s_{p,q}(A) → B^{s - m}_{p,q}(B)` is
twice the index `dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth sections. The factor `2` is
`dim_ℝ ℂ`: the Besov spaces are real Banach spaces, while `P.index` counts complex dimensions. In
particular the index does not depend on `s`, `p`, `q`, the bump function, nor the partitions. -/
theorem index_besovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialCLM B φ s p q hP).index = 2 * P.index := by
  rw [ContinuousLinearMap.index_def, ← hPe.index_extendBundleDistributionCLM hP]
  exact LinearMap.index_eq_of_regularity
    (fun u ↦ (A.besovToDistribution_besovSectionPseudodifferentialCLM B hP u).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (range_sup_range_besovToDistribution B φ p q hP hPe _)

end Besov

/-! ### The little Besov spaces -/

section LittleBesov

/-- The distributional sections represented by the elements of the little Besov space. -/
private abbrev littleBesovToDistribution (t : ℝ) : B.littleBesovSpace φ t p →ₗ[ℝ]
    BundleDistribution 𝓘(ℝ, CoordinateSpace n) M W F :=
  B.besovToDistribution φ t p ∞ ∘ₗ (B.littleBesovSpace φ t p).subtype

omit [NeZero n] [CompactSpace M] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] [VectorBundle ℂ W F] in
private theorem littleBesovToDistribution_injective (t : ℝ) :
    Function.Injective (littleBesovToDistribution B φ p t) :=
  (B.besovToDistribution_injective φ).comp Subtype.val_injective

/-- The operator on the little Besov spaces is given by the action on distributional sections. -/
private theorem extendBundleDistributionCLM_littleBesovToDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.littleBesovSpace φ s p) :
    (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap
        (littleBesovToDistribution A φ p s u) =
      littleBesovToDistribution B φ p (s - m)
        ((A.littleBesovSectionPseudodifferentialCLM B φ s p hP).toLinearMap u) := by
  simp

/-- Elliptic regularity: `u` is in `b^s_{p,∞}` if `P u` is in `b^{s - m}_{p,∞}`. -/
private theorem exists_littleBesovToDistribution_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) (y : B.littleBesovSpace φ (s - m) p)
    (h : (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
      littleBesovToDistribution B φ p (s - m) y) :
    ∃ x, littleBesovToDistribution A φ p s x = u :=
  ⟨A.ofMemLittleBesov φ ((memLittleBesov_extendBundleDistributionCLM_iff A B hP hPe).1
    (h ▸ (B.mem_littleBesovSpace_iff_memLittleBesov φ).1 y.property)), by simp⟩

omit [NeZero n] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] [VectorBundle ℂ W F] in
/-- Smooth sections are in the little Besov space. -/
private theorem range_ofContMDiffSection_le_range_littleBesovToDistribution (t : ℝ) :
    LinearMap.range (ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) ≤
      LinearMap.range (littleBesovToDistribution B φ p t) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨_, B.besovOfContMDiffSection_mem_littleBesovSpace φ t p f⟩, by simp⟩

/-- Every distributional section of `F` is some `P u` plus an element of the little Besov space. -/
private theorem range_sup_range_littleBesovToDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (t : ℝ) :
    LinearMap.range (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM.toLinearMap ⊔
      LinearMap.range (littleBesovToDistribution B φ p t) = ⊤ :=
  top_unique ((hPe.range_extendBundleDistributionCLM_sup_range_ofContMDiffSection hP).ge.trans
    (sup_le_sup_left (range_ofContMDiffSection_le_range_littleBesovToDistribution B φ p t) _))

/-- **Elliptic operators are Fredholm on the little Besov spaces.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`. For every real `s` and `1 ≤ p ≤ ∞`, its action on distributional sections is a Fredholm
operator from the little Besov space `b^s_{p,∞}` of `A` to the little Besov space `b^{s - m}_{p,∞}`
of `B`. For `p = ∞` these are the little Hölder–Zygmund spaces. -/
theorem isFredholm_littleBesovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.IsFredholm (E := A.littleBesovSpace φ s p)
      (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialCLM B φ s p hP) :=
  hPe.isFredholm_of_extendBundleDistributionCLM_apply_eq (X := A.littleBesovSpace φ s p)
    (Y := B.littleBesovSpace φ (s - m) p) hP
    (extendBundleDistributionCLM_littleBesovToDistribution A B φ s p hP)
    (littleBesovToDistribution_injective A φ p s) (littleBesovToDistribution_injective B φ p _)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)
    (range_ofContMDiffSection_le_range_littleBesovToDistribution B φ p _)

/-- **Solvability of elliptic equations on the little Besov spaces.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`. An element `S` of `b^{s - m}_{p,∞}(B)` is `P u` for some `u ∈ b^s_{p,∞}(A)` exactly when
the distributional section it represents vanishes at every dual-density test `ψ` of `F` with
`Pᵗ ψ = 0`, for the density transpose `Pᵗ` of `P`. -/
theorem mem_range_littleBesovSectionPseudodifferentialCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : B.littleBesovSpace φ (s - m) p} :
    S ∈ LinearMap.range (A.littleBesovSectionPseudodifferentialCLM B φ s p hP).toLinearMap ↔
      ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
        (sectionPseudodifferentialCLM P hP).densityTranspose ψ = 0 →
          B.besovToDistribution φ (s - m) p ∞ S ψ = 0 := by
  rw [← hPe.mem_range_extendBundleDistributionCLM_iff hP]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, extendBundleDistributionCLM_littleBesovToDistribution A B φ s p hP u⟩
  · rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := exists_littleBesovToDistribution_eq A B φ s p hP hPe u S hu
    exact ⟨x, littleBesovToDistribution_injective B φ p _
      ((extendBundleDistributionCLM_littleBesovToDistribution A B φ s p hP x).symm.trans hu)⟩

/-- **The index of an elliptic operator on the little Besov spaces** is twice the index of `P` on
smooth sections, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.index_besovSectionPseudodifferentialCLM`). -/
theorem index_littleBesovSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.index (E := A.littleBesovSpace φ s p) (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialCLM B φ s p hP) = 2 * P.index := by
  rw [ContinuousLinearMap.index_def, ← hPe.index_extendBundleDistributionCLM hP]
  exact LinearMap.index_eq_of_regularity
    (extendBundleDistributionCLM_littleBesovToDistribution A B φ s p hP)
    (littleBesovToDistribution_injective A φ p s) (littleBesovToDistribution_injective B φ p _)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)
    (range_sup_range_littleBesovToDistribution B φ p hP hPe _)

end LittleBesov

end TauCeti.IsSectionClassicalElliptic
