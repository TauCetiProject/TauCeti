/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Fredholm
public import
  TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.SobolevScale
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.NormContinuity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction.Representation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.ClosurePrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Family

/-!
# The equivariant index on the norm closure of the classical pseudodifferential operators

Let a compact Lie group `G` act on a compact manifold `M` modelled on `ℝⁿ` and on complex vector
bundles `E` and `F` over `M`, and let `𝒫^m_s` be the closure in operator norm of the extensions
`H^s(M; E) → H^{s - m}(M; F)` of the classical pseudodifferential operators of order `m`. An
operator `T ∈ 𝒫^m_s` whose symbol is invertible at the nonzero covectors is Fredholm. If `T` also
commutes with `G`, it has an equivariant index `[ker T] - [coker T]` in the representation ring of
`G` (`TauCeti.sectionClassicalClosureEquivariantIndex`). The orders `m` and `s` are any real
numbers, and no invariant measure or metric on the Sobolev spaces is involved: `G` acts on them by
strongly continuous representations which need not be unitary.

This file shows that the equivariant index depends only on the homotopy class of the symbol, among
invariant continuous invertible symbols.

**Homotopy invariance.** If the straight line between the symbols of two equivariant operators
`T, T' ∈ 𝒫^m_s` consists of invertible symbols, then the operators `(1 - τ) T + τ T'` are
equivariant and Fredholm, so `T` and `T'` have the same equivariant index. Hence the equivariant
index is locally constant in families whose *symbols* are continuous, even if the operators are not.
For smooth isometric actions on `E` and `F`, every invariant continuous symbol is the symbol of an
equivariant operator, by averaging over `G`
(`TauCeti.exists_comp_eq_and_sectionClassicalClosurePrincipalSymbol_eq_iff`). So homotopies of
invariant invertible symbols lift to equivariant operators, and the equivariant index is invariant
under them.

**Approximation by classical operators.** An equivariant `T ∈ 𝒫^m_s` is a limit of equivariant
classical operators (`TauCeti.closure_sectionChartSobolevExtension_inter_intertwining`). If its
symbol is invertible, those close to `T` are elliptic and have the equivariant index of `T`. The
equivariant index of a classical operator does not depend on `s`, nor on the charts and frames
defining the Sobolev spaces, so equivariant operators with the same invertible symbol have the same
equivariant index, even between Sobolev spaces of different orders defined by different charts and
frames.

## Main definitions

* `TauCeti.sectionClassicalClosureEquivariantIndex`: the equivariant index of an equivariant
  operator in `𝒫^m_s` with invertible symbol.

## Main results

* `TauCeti.repRingFinrank_sectionClassicalClosureEquivariantIndex`: its virtual dimension is the
  Fredholm index.
* `TauCeti.sectionClassicalClosureEquivariantIndex_eq_sectionChartSobolevScaleEquivariantIndex`:
  for elliptic classical operators it is the equivariant index on the Sobolev scale.
* `TauCeti.sectionClassicalClosureEquivariantIndex_eq_of_forall_bijective_smul_add_smul`: operators
  whose symbols are joined by a straight line of invertible symbols have the same equivariant index.
* `TauCeti.isLocallyConstant_sectionClassicalClosureEquivariantIndex`: the equivariant index is
  locally constant in families with continuous invertible symbols.
* `TauCeti.sectionClassicalClosureEquivariantIndex_eq_of_homotopy`: homotopy invariance of the
  equivariant index in the invariant continuous symbol.
* `TauCeti.exists_norm_sub_lt_and_sectionClassicalClosureEquivariantIndex_eq`: approximation by
  equivariant elliptic classical operators with the same equivariant index.
* `TauCeti.sectionClassicalClosureEquivariantIndex_congr`: the equivariant index depends only on the
  symbol, not on `s` nor on the charts and frames.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.2) and (5.5)–(5.6), and §6, (6.2).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Distributions Topology ContRepresentation

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading)

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold J ∞ G]
  [Group G] [IsTopologicalGroup G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {m s q : ℝ} (hq : q = s - m)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hσs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
    fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 u z.2))
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  (hτs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
    fun z : G × M ↦ TotalSpace.mk' W z.2 (τ z.1 u z.2))

section Def

variable [WeaklyLocallyCompactSpace G]
  {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
    hq}
  (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
  (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)

/-- **The equivariant index on the norm closure.** Let a locally compact Lie group `G` act on the
smooth sections of `E` and `F` by linear maps `σ g` and `τ g` which cover diffeomorphisms of `M` and
depend smoothly on `g`. Let `T : H^s(M; E) → H^q(M; F)`, `q = s - m`, commute with the action of
`G`, and be a limit in the operator norm of classical pseudodifferential operators of order `m`. If
the symbol of `T` is bijective at every nonzero covector, then `T` is Fredholm, and this is its
equivariant index `[ker T] - [coker T]` in the representation ring of `G`. -/
def sectionClassicalClosureEquivariantIndex : contRepRing ℂ G :=
  ContIntertwiningMap.equivariantIndex ⟨T.val, hTG⟩
    (isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq hT)
    (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσs s)
    (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτs q)

/-- The equivariant index on the norm closure is the equivariant index of any intertwining map whose
underlying operator is `T`. -/
theorem sectionClassicalClosureEquivariantIndex_eq_equivariantIndex
    {S : sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s →ⁱL
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q}
    (hS : S.toContinuousLinearMap = T.val) :
    sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs hT hTG =
      S.equivariantIndex
        (hS ▸ isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq hT)
        (continuous_sectionChartSobolevRepresentation_apply he ψ t ρ hρ b hψ hρψ σ hσ hσs s)
        (continuous_sectionChartSobolevRepresentation_apply he' φ t' χ hχ b' hφ hχφ τ hτ hτs q) :=
  ContIntertwiningMap.equivariantIndex_congr
    (ContIntertwiningMap.toContinuousLinearMap_injective hS.symm) _ _ _ _

/-- **The equivariant index refines the index.** The virtual dimension of the equivariant index of
`T` is the Fredholm index of `T`. -/
@[simp]
theorem repRingFinrank_sectionClassicalClosureEquivariantIndex :
    repRingFinrank ℂ G (contRepRingToRepRing ℂ G
      (sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs hT hTG)) =
      T.val.index :=
  ContIntertwiningMap.repRingFinrank_equivariantIndex _ _ _ _

/-- **Classical operators.** If `T` is the extension of an equivariant elliptic classical
pseudodifferential operator `P` of order `m`, its equivariant index is that of `P` on the Sobolev
scale. -/
theorem sectionClassicalClosureEquivariantIndex_eq_sectionChartSobolevScaleEquivariantIndex
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ g u, P (σ g u) = τ g (P u))
    (hPT : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q = T.val) :
    sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs hT hTG =
      sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ hσs
        hτ hτs hP hPe hPG s := by
  rw [sectionChartSobolevScaleEquivariantIndex_eq_equivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hσ hσs hτ hτs hP hPe hPG hq]
  exact sectionClassicalClosureEquivariantIndex_eq_equivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs
    hT hTG ((toContinuousLinearMap_sectionChartSobolevIntertwiningMap ..).trans hPT)

end Def

variable [CompactSpace G]

/-- **A straight line of invertible symbols preserves the equivariant index.** Let a compact Lie
group `G` act as in `TauCeti.sectionClassicalClosureEquivariantIndex`, and let `T` and `T'` be
equivariant operators in the norm closure of the classical pseudodifferential operators of order
`m`. If `(1 - r) σ(T)(x, ξ) + r σ(T')(x, ξ)` is bijective for all `r ∈ [0, 1]` and all nonzero
covectors `ξ`, then `T` and `T'` have the same equivariant index. (That the symbols of `T` and `T'`
are bijective is the case `r = 0, 1`; it is assumed separately because the equivariant indices take
it as an argument.) -/
theorem sectionClassicalClosureEquivariantIndex_eq_of_forall_bijective_smul_add_smul
    {T T' : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
    (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    (hT' : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T').val x ξ))
    (hTG' : ∀ g, T'.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T'.val)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      (((1 - r : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ
        hρψ hφ hχφ m s hq T).val x ξ +
        (r : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
          hχφ m s hq T').val x ξ)) :
    sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs hT hTG =
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs hT' hTG' := by
  let S : sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s →ⁱL
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q := ⟨T.val, hTG⟩
  let S' : sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s →ⁱL
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q := ⟨T'.val, hTG'⟩
  refine ContIntertwiningMap.equivariantIndex_eq_of_segment (𝕜 := ℂ) (G := G)
    (E := sectionChartSobolevSpace he ψ t ρ hρ b s) (F := sectionChartSobolevSpace he' φ t' χ hχ b'
      q)
    (T := S) (T' := S') _ _ _ _ fun r hr ↦ ?_
  have hr' : (((1 - r : ℝ) : ℂ) • T + (r : ℂ) • T').val.IsFredholm :=
    isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq fun x ξ hξ ↦ by
      simpa only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
        Pi.smul_apply] using h r hr x ξ hξ
  rw [ContIntertwiningMap.toContinuousLinearMap_add, ContIntertwiningMap.toContinuousLinearMap_smul,
    ContIntertwiningMap.toContinuousLinearMap_smul]
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at hr'
  exact hr'

/-- **The equivariant index is locally constant in the symbol.** Let a compact Lie group `G` act as
in `TauCeti.sectionClassicalClosureEquivariantIndex`, and let `y ↦ T y` be a family of equivariant
operators in the norm closure of the classical pseudodifferential operators of order `m` whose
symbols are bijective at every nonzero covector and have readings in charts and trivializations that
are jointly continuous in `y`, the position and the nonzero frequency. Then the equivariant index of
`T y` is a locally constant function of `y`. The operators `T y` are not assumed to depend
continuously on `y`. -/
theorem isLocallyConstant_sectionClassicalClosureEquivariantIndex {X : Type*} [TopologicalSpace X]
    {T : X → sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq}
    (hTc : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'],
        ContinuousOn (fun p : X × CoordinateSpace n × CoordinateSpace n ↦
          chartFrameReading t₀ t₀' c (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t'
            χ hχ b' hψ hρψ hφ hχφ m s hq (T p.1)).val p.2)
          (univ ×ˢ chartFrameDomain t₀ t₀' c))
    (hT : ∀ y, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        (T y)).val x ξ))
    (hTG : ∀ y, ∀ g, (T y).val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L (T y).val) :
    IsLocallyConstant fun y ↦
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ hσs hτ hτs (hT y) (hTG y) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
  filter_upwards [eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
    (a := fun y ↦ sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
      hχφ m s hq (T y)) hTc (hT y₀)] with y hy
  exact (sectionClassicalClosureEquivariantIndex_eq_of_forall_bijective_smul_add_smul hψ hρψ hφ hχφ
    hq hσ hσs hτ hτs
    (hT y₀) (hTG y₀) (hT y) (hTG y) hy).symm

end Index

/-! ### Smooth isometric actions -/

section IsometricAction

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hσΦ : ∀ g u x, σ g u x = Φ g x (u (g⁻¹ • x))) (hτΨ : ∀ g v x, τ g v x = Ψ g x (v (g⁻¹ • x)))
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  {m s q : ℝ} (hq : q = s - m)

/-- **Homotopy invariance of the equivariant index in the continuous symbol.** Let a compact Lie
group `G` act smoothly on a compact manifold `M` of positive dimension, and by smooth isometric
actions `Φ` on `E` and `Ψ` on `F`. Let `y ↦ S y` be a family of continuous homogeneous symbols of
degree `m` over a preconnected space, invariant under `G` and bijective at every nonzero covector,
with readings in charts and trivializations that are jointly continuous in `y`, the position and the
nonzero frequency. If two equivariant operators `T₀` and `T₁` in the norm closure of the classical
pseudodifferential operators of order `m` have the symbols `S y₀` and `S y₁`, then they have the
same equivariant index. -/
theorem sectionClassicalClosureEquivariantIndex_eq_of_homotopy {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : X → continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (hSc : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'],
        ContinuousOn (fun p : X × CoordinateSpace n × CoordinateSpace n ↦
          chartFrameReading t₀ t₀' c (S p.1).val p.2) (univ ×ˢ chartFrameDomain t₀ t₀' c))
    (hSb : ∀ y x ξ, ξ ≠ 0 → Function.Bijective ((S y).val x ξ))
    (hSG : ∀ y g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)),
      Ψ g x ((S y).val (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
        (g • · : M → M) (g⁻¹ • x))) w) = (S y).val x ξ (Φ g x w))
    {T₀ T₁ : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq}
    {y₀ y₁ : X}
    (h₀ : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T₀ = S y₀)
    (h₁ : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T₁ = S y₁)
    (hTG₀ : ∀ g, T₀.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T₀.val)
    (hTG₁ : ∀ g, T₁.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T₁.val) :
    sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (T := T₀)
        (by simpa only [h₀] using hSb y₀) hTG₀ =
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (T := T₁)
        (by simpa only [h₁] using hSb y₁) hTG₁ := by
  -- Lift the homotopy to equivariant operators `T y` with symbols `S y`, by averaging. No
  -- continuity of the lift is needed.
  choose T hTG hT using fun y ↦ (exists_comp_eq_and_sectionClassicalClosurePrincipalSymbol_eq_iff
    (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ)
    (b' := b') hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq hΦ hΨ (S := S y)).2 (hSG y)
  have hTb (y : X) : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        (T y)).val x ξ) := by
    simpa only [hT] using hSb y
  -- Operators with the same symbol have the same equivariant index.
  have hind (y : X) {R : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ
      hχ b' hψ hρψ m s hq}
      (hR : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq R = S y)
      (hRG : ∀ g, R.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
        sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L R.val) :
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
          (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
          (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (T := R)
          (by simpa only [hR] using hSb y) hRG =
        sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
          (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
          (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (hTb y) (hTG y) := by
    refine sectionClassicalClosureEquivariantIndex_eq_of_forall_bijective_smul_add_smul _ _ _ _ _ _
      _ _ _ _ _ _ _ fun r _ x ξ hξ ↦ ?_
    rw [hR, hT, ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
    exact hSb y x ξ hξ
  rw [hind y₀ h₀ hTG₀, hind y₁ h₁ hTG₁]
  exact (isLocallyConstant_sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
    (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
    (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (by simpa only [hT] using hSc) hTb
    hTG).apply_eq_of_preconnectedSpace y₀ y₁

omit [IsTopologicalGroup G] in
include hΦ hΨ hσΦ hτΨ in
/-- An equivariant operator `T` with invertible symbol has equivariant classical operators `P` close
to it for which the straight line between the symbols consists of invertible symbols. -/
private theorem exists_equivariant_norm_sub_lt_and_forall_bijective_smul_add_smul
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
    (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m,
      (∀ g u, P (σ g u) = τ g (P u)) ∧
      ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - T.val‖ < ε ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
        (((1 - r : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b'
          hψ hρψ hφ hχφ m s hq T).val x ξ +
          (r : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) := by
  obtain ⟨U, hU, hUnear⟩ := (mem_nhds_subtype _ _ _).1
    (eventually_forall_bijective_smul_add_smul_of_continuousOn_chartFrameReading
      (fun c hc t₀ _ t₀' _ ↦ continuousOn_chartFrameReading_sectionClassicalClosurePrincipalSymbol
        hψ hρψ hφ hχφ m s hq hc t₀ t₀') hT)
  have hmem : T.val ∈ closure ((fun P ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      P s q) '' {P | P ∈ sectionClassicalPseudodifferentialOperators m ∧
        ∀ g u, P (σ g u) = τ g (P u)}) := by
    rw [← closure_sectionChartSobolevExtension_inter_intertwining hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ hσ hτ
      hq.le]
    refine ⟨closure_mono ?_ ((LinearMap.mem_rangeClosure_iff _).1 T.property), hTG⟩
    rintro _ ⟨P, rfl⟩
    exact ⟨P, P.property, (sectionChartSobolevExtensionLinearMap_apply ..).symm⟩
  obtain ⟨_, ⟨hPU, hPε⟩, P, ⟨hP, hPG⟩, rfl⟩ :=
    mem_closure_iff_nhds.1 hmem _ (inter_mem hU
      ((tendsto_norm_sub_self T.val).eventually_lt_const hε))
  have hmemP := sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure
    (he := he) (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
    hψ hρψ hq ⟨P, hP⟩
  refine ⟨P, hP, hPG, hPε, ?_⟩
  have h := mem_ofPred.1 (hUnear (a := ⟨_, hmemP⟩) hPU)
  rwa [coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hφ hχφ hq hmemP rfl] at h

omit [NeZero n] [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G] in
/-- If the straight line from the symbol of an equivariant operator `T` to the principal symbol of
an equivariant classical operator `P` consists of invertible symbols, then `P` is elliptic and `T`
has the equivariant index of `P`. -/
private theorem exists_eq_sectionChartSobolevScaleEquivariantIndex
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
    (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPG : ∀ g u, P (σ g u) = τ g (P u))
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      (((1 - r : ℝ) : ℂ) • (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ
        hρψ hφ hχφ m s hq T).val x ξ +
        (r : ℂ) • sectionClassicalPrincipalSymbol m P x ξ)) :
    ∃ hPe : IsSectionClassicalElliptic m P,
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hT hTG =
        sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hP hPe hPG s := by
  have hPb (x) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
      Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) := by
    simpa using h 1 (right_mem_Icc.2 zero_le_one) x ξ hξ
  have hPe : IsSectionClassicalElliptic m P :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 (hPb x)
  have hmem := sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure
    (he := he) (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
    hψ hρψ hq ⟨P, hP⟩
  have hsymb := coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hφ hχφ hq hmem rfl
  refine ⟨hPe, ?_⟩
  rw [sectionClassicalClosureEquivariantIndex_eq_of_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hq
    hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hT hTG
    (T' := ⟨_, hmem⟩) (by simpa only [hsymb] using hPb)
    (fun g ↦ sectionChartSobolevExtension_comp_sectionChartSobolevRepresentation he ψ t ρ hρ b hψ
      hρψ σ hσ he' φ t' χ hχ b' hφ hχφ τ hτ hP (hPG g) hq.le) (by simpa only [hsymb] using h)]
  exact sectionClassicalClosureEquivariantIndex_eq_sectionChartSobolevScaleEquivariantIndex _ _ _ _
    _ _ _ _ _ _ _ hP hPe hPG rfl

/-- **Approximation by equivariant elliptic operators of the same equivariant index.** Let a compact
Lie group `G` act as in `TauCeti.sectionClassicalClosureEquivariantIndex_eq_of_homotopy`. An
equivariant operator `T` in the norm closure of the classical pseudodifferential operators of order
`m`, with symbol bijective at every nonzero covector, is a norm limit of extensions of equivariant
elliptic classical pseudodifferential operators `P : Γ(E) → Γ(F)` of order `m` with the equivariant
index of `T`. -/
theorem exists_norm_sub_lt_and_sectionClassicalClosureEquivariantIndex_eq
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
    (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
      (hPe : IsSectionClassicalElliptic m P) (hPG : ∀ g u, P (σ g u) = τ g (P u)),
      ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - T.val‖ < ε ∧
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hT hTG =
        sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hσ
          (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
          (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hP hPe hPG s := by
  obtain ⟨P, hP, hPG, hPT, h⟩ :=
    exists_equivariant_norm_sub_lt_and_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ hσ
      hτ hq hT hTG hε
  obtain ⟨hPe, hi⟩ := exists_eq_sectionChartSobolevScaleEquivariantIndex hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ
    hσ hτ hq hT hTG hP hPG h
  exact ⟨P, hP, hPe, hPG, hPT, hi⟩

/-- **The equivariant index depends only on the continuous symbol.** Let a compact Lie group `G` act
as in `TauCeti.sectionClassicalClosureEquivariantIndex_eq_of_homotopy`. Let
`T : H^s(M; E) → H^{s - m}(M; F)` and `T₂ : H^u(M; E) → H^{u - m}(M; F)` be equivariant operators in
the norm closures of the classical pseudodifferential operators of order `m`, where the Sobolev
spaces of the two operators may be defined by different charts, cutoffs and frames. If `T` and `T₂`
have the same symbol, and it is bijective at every nonzero covector, then they have the same
equivariant index. -/
theorem sectionClassicalClosureEquivariantIndex_congr {ι₂ κ₂ ι₂' κ₂' : Type*} [Fintype ι₂]
    [Fintype κ₂] [Fintype ι₂'] [Fintype κ₂']
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : ι₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis κ₂ ℂ V}
    {e₂' : ι₂' → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ι₂' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis κ₂' ℂ W}
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1) {u r : ℝ} (hr : r = u - m)
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
      hq}
    {T₂ : sectionClassicalPseudodifferentialOperatorClosure he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂
      b₂' hψ₂ hρψ₂ m u hr}
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val x ξ))
    (hTG : ∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    (hTG₂ : ∀ g, T₂.val ∘L sectionChartSobolevRepresentation he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ σ hσ u g =
      sectionChartSobolevRepresentation he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ τ hτ r g ∘L T₂.val)
    (h : sectionClassicalClosurePrincipalSymbol he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hψ₂ hρψ₂
        hφ₂ hχφ₂ m u hr T₂ =
      sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T) :
    sectionClassicalClosureEquivariantIndex hψ₂ hρψ₂ hφ₂ hχφ₂ hr hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) (T := T₂) (by rwa [h]) hTG₂ =
      sectionClassicalClosureEquivariantIndex hψ hρψ hφ hχφ hq hσ
        (hΦ.contMDiff_totalSpaceMk_representation_apply hσΦ) hτ
        (hΨ.contMDiff_totalSpaceMk_representation_apply hτΨ) hT hTG := by
  -- One equivariant classical operator `P` whose symbol is close to the common symbol computes both
  -- equivariant indices.
  obtain ⟨P, hP, hPG, -, hPT⟩ :=
    exists_equivariant_norm_sub_lt_and_forall_bijective_smul_add_smul hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ hσ
      hτ hq hT hTG one_pos
  obtain ⟨hPe, hi⟩ := exists_eq_sectionChartSobolevScaleEquivariantIndex hψ hρψ hφ hχφ hΦ hΨ hσΦ hτΨ
    hσ hτ hq hT hTG hP hPG hPT
  obtain ⟨_, hi₂⟩ := exists_eq_sectionChartSobolevScaleEquivariantIndex hψ₂ hρψ₂ hφ₂ hχφ₂ hΦ hΨ hσΦ
    hτΨ hσ hτ hr (T := T₂) (by rwa [h]) hTG₂ hP hPG (by rwa [h])
  rw [hi, hi₂, sectionChartSobolevScaleEquivariantIndex_congr he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ, sectionChartSobolevScaleEquivariantIndex_eq he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    _ _ _ _ _ _ _ s u]

end IsometricAction

end TauCeti
