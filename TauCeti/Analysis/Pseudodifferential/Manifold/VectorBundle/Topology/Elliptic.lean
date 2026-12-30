/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Family
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Compact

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
`H^s(M; E) → H^{s - m}(M; F)` is locally constant, and so is the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` on smooth sections. The dimensions of the kernel and of the
cokernel on smooth sections need not be locally constant. They are upper semicontinuous: near an
elliptic operator both can only drop, and they drop by the same amount. So surjectivity and
injectivity on smooth sections are open conditions on elliptic operators.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `isOpen_setOf_forall_mem_isSectionClassicalEllipticAt`: the operators elliptic at every point of a
  compact set form an open set.
* `isOpen_setOf_isSectionClassicalElliptic`: on a compact manifold, the elliptic operators form an
  open set.
* `isLocallyConstant_index_sectionChartSobolevExtension`: the index is locally constant along
  continuous families of elliptic operators.
* `isLocallyConstant_index` and `eventually_index_eq`: the same for the index on smooth sections.
* `eventually_finrank_ker_le` and `eventually_finrank_quotient_range_le`: near an elliptic operator
  the dimensions of the kernel and of the cokernel on smooth sections can only drop.
* `isOpen_setOf_isSectionClassicalElliptic_and_surjective` and
  `isOpen_setOf_isSectionClassicalElliptic_and_injective`: the elliptic operators that are
  surjective, or injective, on smooth sections form an open set.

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

/-! ### Kernel, cokernel and index on smooth sections -/

/-- **The index on smooth sections is locally constant along continuous families of elliptic
operators.** On a compact manifold, let `y ↦ P y` be a family of elliptic classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, continuous for the coefficient and
remainder seminorms of the local symbols. Then `dim ker (P y) - dim (Γ(F) ⧸ P y Γ(E))` is a locally
constant function of `y`. -/
theorem isLocallyConstant_index [CompactSpace M] {X : Type*} [TopologicalSpace X]
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hP : Continuous P) (hPe : ∀ y, IsSectionClassicalElliptic m (P y).val) :
    IsLocallyConstant fun y ↦ (P y).val.index := by
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  simpa only [(hPe _).index_sectionChartSobolevExtension_eq_index (P _).property hψ hρψ hφ hχφ 0]
    using isLocallyConstant_index_sectionChartSobolevExtension (hρ := hρ) (hχ := hχ)
      (b := Module.finBasis ℂ V) (b' := Module.finBasis ℂ W) hP hPe hψ hρψ hφ hχφ 0

/-- **Operators close to an elliptic operator have its index.** On a compact manifold, let
`P₀ : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. Every operator
of order `m` close to `P₀` in the coefficient and remainder seminorms of the local symbols has the
index of `P₀` on smooth sections. -/
theorem eventually_index_eq [CompactSpace M]
    {P₀ : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m} (hP₀ : IsSectionClassicalElliptic m P₀.val) :
    ∀ᶠ P in 𝓝 P₀, P.val.index = P₀.val.index := by
  have h := (isLocallyConstant_index (V := V) (E := E) (W := W) (F := F) (m := m)
    continuous_subtypeVal fun P : {P // IsSectionClassicalElliptic m P.val} ↦
      P.property).eventually_eq ⟨P₀, hP₀⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
  filter_upwards [h, isOpen_setOf_isSectionClassicalElliptic.mem_nhds hP₀] with P hP hPe
  exact hP ⟨P, hPe⟩ rfl

section Semicontinuity

variable [CompactSpace M] [NeZero n]
  {P₀ : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m}

/-- **The dimension of the cokernel can only drop near an elliptic operator.** On a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `P₀ : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`. Then `dim (Γ(F) ⧸ P Γ(E)) ≤ dim (Γ(F) ⧸ P₀ Γ(E))`
for every operator `P` of order `m` close to `P₀` in the coefficient and remainder seminorms
of the local symbols. -/
theorem eventually_finrank_quotient_range_le (hP₀ : IsSectionClassicalElliptic m P₀.val) :
    ∀ᶠ P in 𝓝 P₀,
      Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P.val) ≤
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P₀.val) := by
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  have hc := continuous_sectionChartSobolevExtension (V := V) (E := E) (W := W) (F := F) (m := m)
    (hρ := hρ) (b := Module.finBasis ℂ V) (he' := fun i ↦ IsManifold.chart_mem_maximalAtlas _)
    (φ := φ) (hχ := hχ) (b' := Module.finBasis ℂ W) (s := 0) (q := 0 - m) hψ hρψ le_rfl
  have hle := fun hF ↦ ContinuousLinearMap.IsFredholm.eventually_finrank_quotient_range_le hF
    (hc.continuousAt (x := P₀))
  -- The cokernel on smooth sections is that of the extension `H⁰(M; E) → H^{-m}(M; F)`.
  have hcoker {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m} (hPe : IsSectionClassicalElliptic m P.val) :=
    (hPe.sectionChartSobolevCokerEquiv (t := fun i ↦ trivializationAt V E (c i)) (hρ := hρ)
      (b := Module.finBasis ℂ V) (t' := fun j ↦ trivializationAt W F (c' j)) (hχ := hχ)
      (b' := Module.finBasis ℂ W) P.property hψ hρψ hφ hχφ 0).finrank_eq
  filter_upwards [hle (hP₀.isFredholm_sectionChartSobolevExtension P₀.property hψ hρψ hφ hχφ 0),
    isOpen_setOf_isSectionClassicalElliptic.mem_nhds hP₀] with P hP hPe
  rwa [hcoker hP₀, hcoker hPe]

/-- **The dimension of the kernel can only drop near an elliptic operator.** On a compact
manifold modelled on `ℝⁿ`, `n ≠ 0`, let `P₀ : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`. Then `dim ker P ≤ dim ker P₀` on smooth sections,
for every operator `P` of order `m` close to `P₀` in the coefficient and remainder seminorms
of the local symbols. -/
theorem eventually_finrank_ker_le (hP₀ : IsSectionClassicalElliptic m P₀.val) :
    ∀ᶠ P in 𝓝 P₀, Module.finrank ℂ (LinearMap.ker P.val) ≤
      Module.finrank ℂ (LinearMap.ker P₀.val) := by
  filter_upwards [eventually_finrank_quotient_range_le hP₀, eventually_index_eq hP₀] with P hP hi
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub] at hi
  omega

/-- **The surjective elliptic operators form an open set.** On a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the elliptic operators `P : Γ(E) → Γ(F)` of order `m` for which `P u = f` has a smooth
solution `u` for every smooth `f` are open in the classical pseudodifferential operators of order
`m`, for the topology of the coefficient and remainder seminorms of the local symbols. -/
theorem isOpen_setOf_isSectionClassicalElliptic_and_surjective :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | IsSectionClassicalElliptic m P.val ∧ Function.Surjective P.val} := by
  refine isOpen_iff_mem_nhds.2 fun P₀ ⟨hP₀, hs⟩ ↦ ?_
  filter_upwards [eventually_finrank_quotient_range_le hP₀,
    isOpen_setOf_isSectionClassicalElliptic.mem_nhds hP₀] with P hP hPe
  have := hPe.finiteDimensional_coker P.property
  have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hs)
  rw [Module.finrank_zero_of_subsingleton (M := _ ⧸ LinearMap.range P₀.val), Nat.le_zero,
    Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hP
  exact ⟨hPe, LinearMap.range_eq_top.1 hP⟩

/-- **The injective elliptic operators form an open set.** On a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the elliptic operators `P : Γ(E) → Γ(F)` of order `m` for which `P u = 0` has no nonzero
smooth solution are open in the classical pseudodifferential operators of order `m`, for the
topology of the coefficient and remainder seminorms of the local symbols. -/
theorem isOpen_setOf_isSectionClassicalElliptic_and_injective :
    IsOpen {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m | IsSectionClassicalElliptic m P.val ∧ Function.Injective P.val} := by
  refine isOpen_iff_mem_nhds.2 fun P₀ ⟨hP₀, hi⟩ ↦ ?_
  filter_upwards [eventually_finrank_ker_le hP₀,
    isOpen_setOf_isSectionClassicalElliptic.mem_nhds hP₀] with P hP hPe
  have := hPe.finiteDimensional_ker P.property
  rw [LinearMap.ker_eq_bot.2 hi, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero] at hP
  exact ⟨hPe, LinearMap.ker_eq_bot.1 hP⟩

end Semicontinuity

end TauCeti.sectionClassicalPseudodifferentialOperators
