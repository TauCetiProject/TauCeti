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

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a manifold
`M`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` carry the
topology of the coefficient and remainder seminorms of their local symbols
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), for which the
principal symbol is continuous. Since bijectivity of the principal symbol at the nonzero covectors
over a compact set is an open condition, the operators elliptic at every point of a compact set form
an open set, also when `M` is not compact. On a compact `M` the elliptic operators form an open set,
and along a continuous family of elliptic operators, the index of the extensions
`H^s(M; E) → H^{s - m}(M; F)` is locally constant.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `isOpen_setOf_forall_mem_isSectionClassicalEllipticAt`: the operators elliptic at every point of a
  compact set form an open set.
* `isOpen_setOf_isSectionClassicalElliptic`: on a compact manifold, the elliptic operators form an
  open set.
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

/-- **Ellipticity over a compact set is an open condition.** For a compact subset `K` of a manifold,
the operators that are elliptic at every point of `K` are open in the classical pseudodifferential
operators of order `m` between two bundles, for the topology of the coefficient and remainder
seminorms of the local symbols. -/
theorem isOpen_setOf_forall_mem_isSectionClassicalEllipticAt {K : Set M} (hK : IsCompact K) :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | ∀ x ∈ K, IsSectionClassicalEllipticAt m P.val x} := by
  refine isOpen_iff_mem_nhds.2 fun P₀ hP₀ ↦ ?_
  filter_upwards [eventually_forall_bijective_smul_add_smul_of_isCompact
    (a := sectionClassicalPrincipalSymbolLinearMap n V E W F m)
    (fun t _ ψ hψ v t' _ χ hχ ℓ e he θ ↦
      continuous_chartHomogeneousSymbol_sectionClassicalPrincipalSymbol t ψ hψ v t' χ hχ ℓ he θ)
    hK (y₀ := P₀) fun x hx ξ hξ ↦ by
      simpa using isSectionClassicalEllipticAt_iff.1 (hP₀ x hx) ξ hξ] with P hP
  -- The end `τ = 1` of the segment from the principal symbol of `P₀` to that of `P`.
  exact fun x hx ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
    simpa using hP 1 (right_mem_Icc.2 zero_le_one) x hx ξ hξ

/-- **The elliptic operators form an open set.** On a compact manifold, the elliptic operators are
open in the classical pseudodifferential operators of order `m` between two bundles, for the
topology of the coefficient and remainder seminorms of the local symbols. -/
theorem isOpen_setOf_isSectionClassicalElliptic [CompactSpace M] :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | IsSectionClassicalElliptic m P.val} := by
  simpa only [isSectionClassicalElliptic_iff, mem_univ, true_imp_iff] using
    isOpen_setOf_forall_mem_isSectionClassicalEllipticAt (V := V) (E := E) (W := W) (F := F)
      (m := m) (isCompact_univ (X := M))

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
