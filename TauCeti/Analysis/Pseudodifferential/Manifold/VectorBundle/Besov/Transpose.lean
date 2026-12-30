/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.TestFunctional
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Besov

/-!
# Transposes of elliptic operators are Fredholm on the Besov and Hölder–Zygmund spaces

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, let `E` and `F` be smooth
complex vector bundles of finite rank over `M`, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). For square chart
partitions `A` of `F` and `B` of `E`, the transpose `T ↦ T ∘ P` on functionals on tests is a bounded
operator `B^s_{p,q}(A) → B^{s - m}_{p,q}(B)`
(`TauCeti.SquareChartPartition.besovSectionPseudodifferentialDualCLM`), for every real `s` and all
`1 ≤ p, q ≤ ∞`, and a bounded operator `b^s_{p,∞}(A) → b^{s - m}_{p,∞}(B)` between the little Besov
spaces (`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialDualCLM`). This file
proves that these operators are Fredholm, and determines their ranges, the dimensions of their
kernels and cokernels, and their indices. The case `p = q = ∞` is that of the Hölder–Zygmund spaces
`𝒞^s → 𝒞^{s - m}`, for every real `s`.

The same results for the action of `P` on distributional sections are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.Fredholm`.

## Main results

All results are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `isFredholm_besovSectionPseudodifferentialDualCLM`: the transpose on the Besov spaces is Fredholm.
* `mem_range_besovSectionPseudodifferentialDualCLM_iff`: **solvability**. An element `S` of
  `B^{s - m}_{p,q}(B)` is `T ∘ P` for some `T ∈ B^s_{p,q}(A)` exactly when `S v = 0` for every
  smooth solution `v` of `P v = 0`.
* `finrank_ker_besovSectionPseudodifferentialDualCLM`: the kernel has the real dimension of the
  cokernel `Γ(F) ⧸ P Γ(E)` of `P` on smooth sections.
* `finrank_quotient_range_besovSectionPseudodifferentialDualCLM`: the cokernel has the real
  dimension of the space of smooth solutions of `P v = 0`.
* `index_besovSectionPseudodifferentialDualCLM`: the index is `-2` times the index of `P` on smooth
  sections. In particular it does not depend on `s`, `p`, `q`, nor on the partitions. The factor `2`
  is `dim_ℝ ℂ`.
* `isFredholm_littleBesovSectionPseudodifferentialDualCLM`,
  `mem_range_littleBesovSectionPseudodifferentialDualCLM_iff`,
  `finrank_ker_littleBesovSectionPseudodifferentialDualCLM`,
  `finrank_quotient_range_littleBesovSectionPseudodifferentialDualCLM` and
  `index_littleBesovSectionPseudodifferentialDualCLM`: the same results on the little Besov spaces.

## The argument

The operators are compared with the transpose on all functionals on tests
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.TestFunctional`). By elliptic
regularity a functional `T` with `T ∘ P ∈ B^{s - m}_{p,q}` lies in `B^s_{p,q}`
(`TauCeti.SquareChartPartition.memBesov_sectionPseudodifferentialDualCLM_iff`), and functionals with
empty singular support lie in every Besov space. This uses neither the compactness of inclusions
between Besov spaces nor the density of the smooth functionals, which fails when `p` or `q` is
infinite.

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
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### The Besov spaces -/

section Besov

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- Elliptic regularity: `T` is in `B^s_{p,q}` if `T ∘ P` is in `B^{s - m}_{p,q}`. -/
private theorem exists_besovToDistribution_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) (y : B.besovSpace φ (s - m) p q)
    (h : sectionPseudodifferentialDualCLM P hP T = B.besovToDistribution φ (s - m) p q y) :
    ∃ x, A.besovToDistribution φ s p q x = T :=
  ⟨A.ofMemBesov φ ((memBesov_sectionPseudodifferentialDualCLM_iff A B φ hP hPe).1
    (h ▸ B.memBesov_besovToDistribution φ y)), by simp⟩

omit [NeZero n] [CompactSpace M] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] [VectorBundle ℂ V E] in
/-- Functionals with empty singular support are in the Besov space. -/
private theorem mem_range_besovToDistribution_of_singularSupport_eq_empty (t : ℝ)
    (S : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ)
    (hS : singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅) :
    S ∈ LinearMap.range (B.besovToDistribution φ t p q) :=
  ⟨B.ofMemBesov φ ((B.memBesov_iff_forall_isLocallyMemBesovAt φ).2 fun x ↦
    isLocallyMemBesovAt_of_notMem_singularSupport (hS ▸ Set.notMem_empty x)), by simp⟩

/-- **Transposes of elliptic operators are Fredholm on the Besov spaces.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
order `m`, and let `A` and `B` be square chart partitions of `F` and `E`. For every real `s` and all
`1 ≤ p, q ≤ ∞`, the transpose `T ↦ T ∘ P` is a Fredholm operator from the Besov space `B^s_{p,q}` of
`A` to the Besov space `B^{s - m}_{p,q}` of `B`. For `p = q = ∞` these are the Hölder–Zygmund spaces
`𝒞^s` and `𝒞^{s - m}`. -/
theorem isFredholm_besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialDualCLM B φ s p q hP).IsFredholm :=
  hPe.isFredholm_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (fun T ↦ (A.besovToDistribution_besovSectionPseudodifferentialDualCLM B φ hP T).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (mem_range_besovToDistribution_of_singularSupport_eq_empty B φ p q _)

/-- **Solvability for the transpose on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
For every real `s` and all `1 ≤ p, q ≤ ∞`, an element `S` of `B^{s - m}_{p,q}(B)` is `T ∘ P` for
some `T ∈ B^s_{p,q}(A)` exactly when the functional it represents vanishes at every smooth solution
`v` of `P v = 0`. For the solution `T` vanishing on a complement of the range of `P`, which is
unique, see
`TauCeti.IsSectionClassicalElliptic.existsUnique_besovSectionPseudodifferentialDualCLM_eq`. -/
theorem mem_range_besovSectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : B.besovSpace φ (s - m) p q} :
    S ∈ LinearMap.range (A.besovSectionPseudodifferentialDualCLM B φ s p q hP).toLinearMap ↔
      ∀ v, P v = 0 → B.besovToDistribution φ (s - m) p q S
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0 :=
  hPe.mem_range_iff_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (fun T ↦ (A.besovToDistribution_besovSectionPseudodifferentialDualCLM B φ hP T).symm)
    (B.besovToDistribution_injective φ) (exists_besovToDistribution_eq A B φ s p q hP hPe)

/-- **The kernel of the transpose on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
The kernel of `T ↦ T ∘ P` from `B^s_{p,q}(A)` to `B^{s - m}_{p,q}(B)` has the real dimension of the
cokernel `Γ(F) ⧸ P Γ(E)` of `P` on smooth sections. -/
theorem finrank_ker_besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ
        (LinearMap.ker (A.besovSectionPseudodifferentialDualCLM B φ s p q hP).toLinearMap) =
      Module.finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) :=
  hPe.finrank_ker_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (fun T ↦ (A.besovToDistribution_besovSectionPseudodifferentialDualCLM B φ hP T).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (exists_besovToDistribution_eq A B φ s p q hP hPe)

/-- **The cokernel of the transpose on the Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
The cokernel of `T ↦ T ∘ P` from `B^s_{p,q}(A)` to `B^{s - m}_{p,q}(B)` has the real dimension of
the space of smooth solutions of `P v = 0`: the compatibility conditions of
`TauCeti.IsSectionClassicalElliptic.mem_range_besovSectionPseudodifferentialDualCLM_iff` are
independent. -/
theorem finrank_quotient_range_besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (B.besovSpace φ (s - m) p q ⧸
        LinearMap.range (A.besovSectionPseudodifferentialDualCLM B φ s p q hP).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker P) :=
  hPe.finrank_quotient_range_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (fun T ↦ (A.besovToDistribution_besovSectionPseudodifferentialDualCLM B φ hP T).symm)
    (B.besovToDistribution_injective φ) (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (mem_range_besovToDistribution_of_singularSupport_eq_empty B φ p q _)

/-- **The index of the transpose on the Besov spaces.** On a compact manifold of positive dimension,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. For every
real `s` and all `1 ≤ p, q ≤ ∞`, the index of `T ↦ T ∘ P` from `B^s_{p,q}(A)` to
`B^{s - m}_{p,q}(B)` is `-2` times the index `dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth
sections. The factor `2` is `dim_ℝ ℂ`: the Besov spaces are real Banach spaces, while `P.index`
counts complex dimensions. In particular the index does not depend on `s`, `p`, `q`, the bump
function, nor the partitions. -/
theorem index_besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (A.besovSectionPseudodifferentialDualCLM B φ s p q hP).index = -2 * P.index :=
  (ContinuousLinearMap.index_def _).trans <|
    hPe.index_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (fun T ↦ (A.besovToDistribution_besovSectionPseudodifferentialDualCLM B φ hP T).symm)
    (A.besovToDistribution_injective φ) (B.besovToDistribution_injective φ)
    (exists_besovToDistribution_eq A B φ s p q hP hPe)
    (mem_range_besovToDistribution_of_singularSupport_eq_empty B φ p q _)

end Besov

/-! ### The little Besov spaces -/

section LittleBesov

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- The transpose on the little Besov spaces is given by the transpose on functionals. -/
private theorem sectionPseudodifferentialDualCLM_littleBesovToDistribution
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (T : A.littleBesovSpace φ s p) :
    sectionPseudodifferentialDualCLM P hP (A.littleBesovToDistribution φ s p T) =
      B.littleBesovToDistribution φ (s - m) p
        ((A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP).toLinearMap T) := by
  simp

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- Elliptic regularity: `T` is in `b^s_{p,∞}` if `T ∘ P` is in `b^{s - m}_{p,∞}`. -/
private theorem exists_littleBesovToDistribution_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) (y : B.littleBesovSpace φ (s - m) p)
    (h : sectionPseudodifferentialDualCLM P hP T = B.littleBesovToDistribution φ (s - m) p y) :
    ∃ x, A.littleBesovToDistribution φ s p x = T :=
  ⟨A.ofMemLittleBesov φ ((memLittleBesov_sectionPseudodifferentialDualCLM_iff A B φ hP hPe).1
    (h ▸ B.memLittleBesov_littleBesovToDistribution φ y)), by simp⟩

omit [NeZero n] [CompactSpace M] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] [VectorBundle ℂ V E] in
/-- Functionals with empty singular support are in the little Besov space. -/
private theorem mem_range_littleBesovToDistribution_of_singularSupport_eq_empty (t : ℝ)
    (S : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ)
    (hS : singularSupport 𝓘(ℝ, CoordinateSpace n) S = ∅) :
    S ∈ LinearMap.range (B.littleBesovToDistribution φ t p) :=
  ⟨B.ofMemLittleBesov φ ((B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).2 fun x ↦
    isLocallyMemLittleBesovAt_of_notMem_singularSupport (hS ▸ Set.notMem_empty x)), by simp⟩

/-- **Transposes of elliptic operators are Fredholm on the little Besov spaces.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`. For every real `s` and `1 ≤ p ≤ ∞`, the transpose `T ↦ T ∘ P` is a Fredholm
operator from the little Besov space `b^s_{p,∞}` of `A` to the little Besov space `b^{s - m}_{p,∞}`
of `B`. For `p = ∞` these are the little Hölder–Zygmund spaces. -/
theorem isFredholm_littleBesovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.IsFredholm (E := A.littleBesovSpace φ s p)
      (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP) :=
  hPe.isFredholm_of_sectionPseudodifferentialDualCLM_apply_eq (X := A.littleBesovSpace φ s p)
    (Y := B.littleBesovSpace φ (s - m) p) hP
    (sectionPseudodifferentialDualCLM_littleBesovToDistribution A B φ s p hP)
    (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)
    (mem_range_littleBesovToDistribution_of_singularSupport_eq_empty B φ p _)

/-- **Solvability for the transpose on the little Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
An element `S` of `b^{s - m}_{p,∞}(B)` is `T ∘ P` for some `T ∈ b^s_{p,∞}(A)` exactly when the
functional it represents vanishes at every smooth solution `v` of `P v = 0`, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.mem_range_besovSectionPseudodifferentialDualCLM_iff`). -/
theorem mem_range_littleBesovSectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {S : B.littleBesovSpace φ (s - m) p} :
    S ∈ LinearMap.range (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP).toLinearMap ↔
      ∀ v, P v = 0 → B.besovToDistribution φ (s - m) p ∞ S
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v) = 0 := by
  simpa using hPe.mem_range_iff_of_sectionPseudodifferentialDualCLM_apply_eq (S := S) hP
    (sectionPseudodifferentialDualCLM_littleBesovToDistribution A B φ s p hP)
    (B.littleBesovToDistribution_injective φ)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)

/-- **The kernel of the transpose on the little Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
The kernel of `T ↦ T ∘ P` from `b^s_{p,∞}(A)` to `b^{s - m}_{p,∞}(B)` has the real dimension of the
cokernel `Γ(F) ⧸ P Γ(E)` of `P` on smooth sections, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.finrank_ker_besovSectionPseudodifferentialDualCLM`). -/
theorem finrank_ker_littleBesovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ
        (LinearMap.ker (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP).toLinearMap) =
      Module.finrank ℝ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) :=
  hPe.finrank_ker_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (sectionPseudodifferentialDualCLM_littleBesovToDistribution A B φ s p hP)
    (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)

/-- **The cokernel of the transpose on the little Besov spaces.** On a compact manifold of positive
dimension, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`.
The cokernel of `T ↦ T ∘ P` from `b^s_{p,∞}(A)` to `b^{s - m}_{p,∞}(B)` has the real dimension of
the space of smooth solutions of `P v = 0`, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_besovSectionPseudodifferentialDualCLM`).
-/
theorem finrank_quotient_range_littleBesovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    Module.finrank ℝ (B.littleBesovSpace φ (s - m) p ⧸
        LinearMap.range (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP).toLinearMap) =
      Module.finrank ℝ (LinearMap.ker P) :=
  hPe.finrank_quotient_range_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (sectionPseudodifferentialDualCLM_littleBesovToDistribution A B φ s p hP)
    (B.littleBesovToDistribution_injective φ)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)
    (mem_range_littleBesovToDistribution_of_singularSupport_eq_empty B φ p _)

/-- **The index of the transpose on the little Besov spaces** is `-2` times the index of `P` on
smooth sections, as on the Besov spaces
(`TauCeti.IsSectionClassicalElliptic.index_besovSectionPseudodifferentialDualCLM`). -/
theorem index_littleBesovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ContinuousLinearMap.index (E := A.littleBesovSpace φ s p) (F := B.littleBesovSpace φ (s - m) p)
      (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP) = -2 * P.index :=
  (ContinuousLinearMap.index_def _).trans <|
    hPe.index_of_sectionPseudodifferentialDualCLM_apply_eq hP
    (sectionPseudodifferentialDualCLM_littleBesovToDistribution A B φ s p hP)
    (A.littleBesovToDistribution_injective φ) (B.littleBesovToDistribution_injective φ)
    (exists_littleBesovToDistribution_eq A B φ s p hP hPe)
    (mem_range_littleBesovToDistribution_of_singularSupport_eq_empty B φ p _)

end LittleBesov

end TauCeti.IsSectionClassicalElliptic
