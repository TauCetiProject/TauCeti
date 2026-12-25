/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Family

/-!
# The open set of elliptic operators, and the index on it

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a compact
manifold `M`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` carry the
topology of the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), for which the
principal symbol is continuous. Since bijectivity of the principal symbol at the nonzero covectors
over a point is an open condition and `M` is compact, the elliptic operators form an open set. Along
a continuous family of elliptic operators, the index of the extensions
`H^s(M; E) → H^{s - m}(M; F)` is locally constant.

## Main results

Both are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `isOpen_setOf_isSectionClassicalElliptic`: the elliptic operators form an open set.
* `isLocallyConstant_index_sectionChartSobolevExtension`: the index is locally constant along
  continuous families of elliptic operators.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §§5 and 6.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 19.2.2.
-/

public section

noncomputable section

open Bundle OpenPartialHomeomorph Set TauCeti Topology
open scoped ContDiff Manifold Distributions

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-- **The elliptic operators form an open set.** On a compact manifold, the elliptic operators are
open in the classical pseudodifferential operators of order `m` between two bundles, for the
topology of the coefficient and remainder seminorms of the local symbols. -/
theorem isOpen_setOf_isSectionClassicalElliptic [CompactSpace M] :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | IsSectionClassicalElliptic m P.val} := by
  refine isOpen_iff_mem_nhds.2 fun P₀ hP₀ ↦ ?_
  -- Ellipticity at `x₀` persists for `(P, x)` near `(P₀, x₀)`, and `M` is compact.
  have h (x₀ : M) (_ : x₀ ∈ univ) :=
    eventually_forall_bijective_of_continuous_chartHomogeneousSymbol
      (a := sectionClassicalPrincipalSymbolLinearMap n V E W F m)
      (fun t _ ψ hψ v t' _ χ hχ ℓ e he θ ↦
        continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol t ψ hψ v t' χ hχ ℓ he θ)
      (y₀ := P₀) (x₀ := x₀) fun ξ hξ ↦ by
        simpa using
          isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hP₀ x₀) ξ hξ
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun P x ↦ ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective ((sectionClassicalPrincipalSymbolLinearMap n V E W F m P).val x ξ)) h]
    with P hP
  refine isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  simpa using hP x (mem_univ x) ξ hξ

variable {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **The index is locally constant along continuous families of elliptic operators.** On a compact
manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators of order `m`
between two bundles, continuous for the coefficient and remainder seminorms of the local symbols.
Then the index of the extension of `P y` to `H^s(M; E) → H^{s - m}(M; F)` is a locally constant
function of `y`. -/
theorem isLocallyConstant_index_sectionChartSobolevExtension {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    IsLocallyConstant fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P y).val s (s - m)).index :=
  isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq
    (a := fun y ↦ sectionClassicalPrincipalSymbolLinearMap n V E W F m (P y))
    (fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ _ he₀ θ₀ ↦
      (continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ
        he₀ θ₀).comp hP)
    (fun y x ξ hξ ↦ by
      simpa using isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 (hPe y) x) ξ
        hξ) (fun y ↦ (P y).property) (fun y ↦ by simp)
    hψ hρψ hφ hχφ s

end TauCeti.sectionClassicalPseudodifferentialOperators
