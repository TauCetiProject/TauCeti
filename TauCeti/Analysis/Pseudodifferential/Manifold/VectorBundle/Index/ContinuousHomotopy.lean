/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Homotopy

/-!
# The index along continuous homotopies of principal symbols

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres. An elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` extends to a Fredholm operator `H^s(M; E) → H^{s - m}(M; F)` whose
index is invariant along jointly smooth homotopies of elliptic principal symbols
(`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`). This file shows that the
index is invariant along homotopies `p ↦ H p` of principal symbols that are merely continuous
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`). Each `H p` is a family of
linear maps `H p (x, ξ) : E_x → F_x` indexed by covectors `ξ ∈ T*ₓM`, positively homogeneous of
degree `m` and bijective at nonzero covectors, whose readings in trivializations and charts depend
continuously on the parameter, the position and the nonzero frequency. Only the endpoints `H 0` and
`H 1` need to be principal symbols, and the intermediate `H p` need not be smooth at all: the
endpoints are also joined by a jointly smooth homotopy of elliptic symbols
(`TauCeti.exists_contDiffOn_homotopy_of_continuous_homotopy`), built over charts with cutoffs whose
pullbacks add up to `1`, which exist since `M` is compact.

## Main results

* `TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`: the index is invariant
  along continuous homotopies of elliptic principal symbols.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, (6.2) (homotopy invariance of the index in the symbol).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.2.
-/

public section

noncomputable section

open Bundle Set Metric Filter TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ}

namespace TauCeti


/-! ### Homotopy invariance of the index -/

section Index

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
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

/-- **Homotopy invariance of the index along continuous homotopies of principal symbols**
(Atiyah–Singer, (6.2)). On a compact manifold, let `p ↦ H p`, `p ∈ [0, 1]`, be a family of linear
maps `H p (x, ξ) : E_x → F_x` indexed by covectors, positively homogeneous of degree `m` and
bijective at every nonzero covector, whose readings
`χ(x) ψ(x) ℓ(t'ₓ (H p (x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas, depend continuously on the parameter, the position and the nonzero frequency. No smoothness
is assumed. If classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m` have
principal symbols `H 0` and `H 1` at nonzero covectors, then their extensions to
`H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_continuous_homotopy
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  -- A jointly smooth elliptic homotopy between the principal symbols of `P` and `R`.
  obtain ⟨a, ha₀, ha₁, ha, hab, -⟩ := exists_contDiffOn_homotopy_of_continuous_homotopy
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x₀ i)) _ _ (fun x ↦ hθ x (mem_univ x))
    (fun i ↦ (hθU i).2) hH hHh hHb
    (s₀ := ⟨_, sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P)⟩)
    (s₁ := ⟨_, sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := R)⟩)
    hPH hRH (ε := fun _ ↦ 1) fun _ ↦ one_pos
  exact index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy ha isPreconnected_univ
    (fun p _ ↦ hab p) hP hR (mem_univ 0) (mem_univ 1) (by rw [ha₀ 0 le_rfl])
    (by rw [ha₁ 1 le_rfl]) hψ hρψ hφ hχφ s

end Index

end TauCeti
