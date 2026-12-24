/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power

/-!
# Kernels and cokernels of the normalizations of an equivariant elliptic operator

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let a group `G` act on
`M`, preserving `μ`, and on `E` and `F` by fibrewise linear isometries, and let `P : Γ(E) → Γ(F)`
be an equivariant elliptic classical pseudodifferential operator of order `m ≥ 0`. Its realization
from `L²(E, μ)` to `L²(F, μ)`, with domain `H^m(M; E)`, commutes with the actions, so `G` acts on
its kernel, which consists of the smooth solutions of `P u = 0`
(`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_eq_map`), and on its
cokernel.

Before two elliptic operators are multiplied, their orders are normalized by composing them on the
right with powers of invariant strictly positive operators. These powers are invertible, so the
normalized operators have the kernel and the cokernel of `P`, as representations of `G`. This file
gives the identifications explicitly. Let `A` be the realization in `L²(E, μ)` of an equivariant
elliptic operator `Q` of order `d ≥ 0` that is self-adjoint, strictly positive and has compact
resolvent, such as `1 + ∇*∇` for an invariant metric connection `∇`, and let `P'` be a formal
adjoint of `P`. In each of the following cases the source map is an equivalence of `ker T` with
`ker P`, and the identity of `L²(F, μ)` induces an equivalence of `coker T` with `coker P`:

| normalization `T` | source | source map |
| --- | --- | --- |
| `P A^{-σ}`, `σ d = m` | `L²(E, μ)` | `f ↦ A^{-σ} f` |
| `P A^{-σ}`, `(σ + τ) d = m` | `H^{τ d}(M; E)` | `u ↦ A^{-σ} u` |
| `P (1 + P' P)^{-1/2}` | `L²(E, μ)` | `f ↦ (1 + P' P)^{-1/2} f` |
| `P (1 + P' P)^{-1/2} A^τ` | `H^{τ d}(M; E)` | `u ↦ (1 + P' P)^{-1/2} A^τ u` |

Here `H^{τ d}(M; E)` is the domain of `A^τ`, with the representation on its graph space. The
operators `T` are characterized by their values, so the results apply to the intertwining maps
constructed in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.EquivariantIndex`,
where the resulting equality of equivariant indices is proved.

## Main results

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `range_negPow_eq_domain_sectionChartSobolevRealization`: for `σ d = m`, the range of `A^{-σ}` is
  the domain `H^m(M; E)` of the realization of `P`.
* `exists_equiv_ker_coker_comp_negPow`, `exists_equiv_ker_coker_comp_negPow_graphFst`: the kernel
  and the cokernel of `P A^{-σ}`, on `L²(E, μ)` and on `H^{τ d}(M; E)`.
* `exists_equiv_ker_coker_comp_negPow_id_add_comp`,
  `exists_equiv_ker_coker_comp_negPow_id_add_comp_comp_posPow`: the kernel and the cokernel of
  `P (1 + P' P)^{-1/2}` and of `P (1 + P' P)^{-1/2} A^τ`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index and its invariance under change of order) and §9 (the
  normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory LinearPMap
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace ContRepresentation

/-- The kernel and the cokernel of `T = f ∘ b`, for a closed operator `f` commuting with the actions
and an injective intertwining map with values `b x` onto the domain of `f`. -/
private theorem LinearPMap.exists_equiv_ker_coker_of_comp {G X H K : Type*} [Monoid G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    {η : ContRepresentation ℂ G X} {θ : ContRepresentation ℂ G H} {ρ : ContRepresentation ℂ G K}
    {f : H →ₗ.[ℂ] K} (hf : f.IsEquivariant θ ρ) (hcl : f.IsClosed) (B : η →ⁱL θ) {b : X → H}
    (hB : ∀ x, B x = b x) (hinj : Function.Injective b)
    (hrange : B.toContinuousLinearMap.range = f.domain) {T : η →ⁱL ρ}
    (hT : ∀ x, ∃ hx : b x ∈ f.domain, T x = f ⟨b x, hx⟩) :
    ∃ (K : T.kerRepresentation.Equiv hf.kerRepresentation)
      (C : T.cokerRepresentation.Equiv (graphSndIntertwiningMap hf).cokerRepresentation),
      (∀ x, (K x : H) = b x) ∧
        ∀ w, C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  obtain rfl : B = b := funext hB
  exact ⟨kerRepresentationEquivOfComp hf hcl B hinj hrange hT,
    cokerRepresentationEquivOfRange hf (range_eq_range_toFun_of_comp B hrange hT),
    coe_kerRepresentationEquivOfComp_apply hf hcl B hinj hrange hT,
    cokerRepresentationEquivOfRange_apply_mk hf _⟩

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ} {hm : 0 ≤ m}
  {G : Type*} [Group G] [MulAction G M] {Φ : IsometricBundleAction ℂ V E G}
  {Ψ : IsometricBundleAction ℂ W F G} {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))

/-! ### Composition with the powers of an invariant strictly positive operator -/

section Power

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {d : ℝ} {hd : 0 ≤ d}
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
  (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Φ g y (Q u (g⁻¹ • y)))
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    Q hd).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd).ker = ⊥)

include hQ hQe hpos hker in
/-- **The range of `A^{-σ}` is the domain of an operator of order `σ d`.** On a compact manifold,
let `Q : Γ(E) → Γ(E)` be an elliptic operator of order `d ≥ 0` whose realization `A` in `L²(E, μ)`
is self-adjoint, strictly positive and has compact resolvent. For `σ ≥ 0` with `σ d = m`, the range
of `A^{-σ}` is the domain `H^m(M; E)` of the realization of every operator `P : Γ(E) → Γ(F)` with
order `m`. -/
theorem IsSectionClassicalElliptic.range_negPow_eq_domain_sectionChartSobolevRealization
    {σ : ℝ≥0} (hσ : σ * d = m) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ :
        LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain := by
  ext f
  rw [mem_domain_sectionChartSobolevRealization_iff,
    hQe.range_negPow_sectionChartSobolevRealization hA h hpos hQ hker σ, LinearMap.mem_range]
  exact Set.ext_iff.1 (range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ hσ
    (mul_nonneg σ.coe_nonneg hd) hm) f

include hQ hQe hQG hpos hker

/-- **The kernel and the cokernel of `P A^{-σ}` on `L²(E, μ)`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of order
`m ≥ 0`, and `Q : Γ(E) → Γ(E)` an equivariant elliptic operator of order `d ≥ 0` whose realization
`A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` with
`σ d = m`, and `T = P A^{-σ}` on `L²(E, μ)`. Then `f ↦ A^{-σ} f` is an equivalence of the
representation of `G` on `ker T` with that on the kernel of the realization of `P`, and the
identity of `L²(F, μ)` induces an equivalence of the cokernel representations. -/
theorem IsSectionClassicalElliptic.exists_equiv_ker_coker_comp_negPow
    {σ : ℝ≥0} (hσ : σ * d = m)
    {T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hT : ∀ f, ∃ hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ f ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain,
      T f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        ⟨_, hf⟩) :
    ∃ (K : T.kerRepresentation.Equiv
          (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
            hφ hχφ hm Φ Ψ hμG hP hΦ hPG).kerRepresentation)
      (C : T.cokerRepresentation.Equiv (graphSndIntertwiningMap
        (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ hm Φ Ψ hμG hP hΦ hPG)).cokerRepresentation),
      (∀ x, (K x : LpSection ℂ V E 2 μ) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ x) ∧
        ∀ w, C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  refine exists_equiv_ker_coker_of_comp hR hcl (negPowIntertwiningMap hA h hAπ σ)
    (negPowIntertwiningMap_apply hAπ σ) (negPow_injective hpos hker σ) ?_ hT
  rw [toContinuousLinearMap_negPowIntertwiningMap]
  exact hQe.range_negPow_eq_domain_sectionChartSobolevRealization hQ hA h hpos hker hσ

/-- **The kernel and the cokernel of `P A^{-σ}` on `H^{τ d}(M; E)`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of order
`m ≥ 0`, and `Q : Γ(E) → Γ(E)` an equivariant elliptic operator of order `d ≥ 0` whose realization
`A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent. Let `σ, τ ≥ 0` with
`(σ + τ) d = m`, and `T = P A^{-σ}` on the graph space of `A^τ`, the Sobolev space
`H^{τ d}(M; E)` with its representation. Then `(u, A^τ u) ↦ A^{-σ} u` is an equivalence of the
representation of `G` on `ker T` with that on the kernel of the realization of `P`, and the
identity of `L²(F, μ)` induces an equivalence of the cokernel representations. -/
theorem IsSectionClassicalElliptic.exists_equiv_ker_coker_comp_negPow_graphFst
    {σ τ : ℝ≥0} (hστ : (σ + τ : ℝ≥0) * d = m)
    {T : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd).posPow hA h τ).graphSpaceRepresentation (Φ.lpSectionRepresentation hμG 2)
          (Φ.lpSectionRepresentation hμG 2)
          (hQe.isEquivariant_posPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h τ)
            →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hT : ∀ z, ∃ hz : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ
        (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).posPow hA h τ).graphFst z) ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain,
      T z = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        ⟨_, hz⟩) :
    ∃ (K : T.kerRepresentation.Equiv
          (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
            hφ hχφ hm Φ Ψ hμG hP hΦ hPG).kerRepresentation)
      (C : T.cokerRepresentation.Equiv (graphSndIntertwiningMap
        (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ hm Φ Ψ hμG hP hΦ hPG)).cokerRepresentation),
      (∀ x, (K x : LpSection ℂ V E 2 μ) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ
            (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
              hd).posPow hA h τ).graphFst x)) ∧
        ∀ w, C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  have := (isSelfAdjoint_posPow (hA := hA) (h := h) hpos hker τ).isClosed.completeSpace_graphSpace
  refine exists_equiv_ker_coker_of_comp hR hcl
    ((negPowIntertwiningMap hA h hAπ σ).comp (graphFstIntertwiningMap (hAπ.posPow τ)))
    (fun z ↦ by simp) ((negPow_injective hpos hker σ).comp (graphFst_injective _)) ?_ hT
  -- The range of `A^{-σ}` on the domain of `A^τ`, the range of `A^{-τ}`, is that of
  -- `A^{-(σ + τ)}`.
  rw [← hQe.range_negPow_eq_domain_sectionChartSobolevRealization hQ hA h hpos hker hστ,
    negPow_add hpos, ContIntertwiningMap.toContinuousLinearMap_comp,
    toContinuousLinearMap_negPowIntertwiningMap, toContinuousLinearMap_graphFstIntertwiningMap]
  refine (LinearMap.range_comp _ _).trans (.trans ?_ (LinearMap.range_comp _ _).symm)
  exact congrArg _ ((range_graphFst _).trans (posPow_domain τ))

end Power

/-! ### The normalizations by `(1 + P' P)^{-1/2}` -/

section IdAddComp

variable {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

include hP hPe hΦ hPG in
/-- **`1 + P' P` commutes with the actions.** For an equivariant elliptic classical
pseudodifferential operator `P` of order `m ≥ 0`, with `2 m` a positive natural number, between
bundles with smooth Hermitian metrics, and a formal adjoint `P'` of `P`, the realization of
`1 + P' P` in `L²(E, μ)` is equivariant. -/
theorem IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization_id_add_comp
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).IsEquivariant (Φ.lpSectionRepresentation hμG 2)
        (Φ.lpSectionRepresentation hμG 2) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP'
    hk).isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (add_nonneg hm hm) Φ Φ hμG
      (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
        hE hF hP hPP' (hk.trans (Nat.cast_succ k).symm)) hΦ fun g u v hv y ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_add, Pi.add_apply, hv y,
    IsometricBundleAction.formalAdjoint_apply_eq Φ Ψ hμG hPP' hΦ hPG (hPG g u v hv) y,
    _root_.map_add]

/-- **The kernel and the cokernel of `P (1 + P' P)^{-1/2}`.** On a compact manifold, let `E`, `F`
be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an equivariant elliptic classical
pseudodifferential operator of order `m ≥ 0` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `T = P (1 + P' P)^{-1/2}` on `L²(E, μ)`. Then
`f ↦ (1 + P' P)^{-1/2} f` is an equivalence of the representation of `G` on `ker T` with that on
the kernel of the realization of `P`, and the identity of `L²(F, μ)` induces an equivalence of the
cokernel representations. -/
theorem IsSectionClassicalElliptic.exists_equiv_ker_coker_comp_negPow_id_add_comp
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1)
    {T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hT : ∀ f, ∃ hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹ f ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain,
      T f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        ⟨_, hf⟩) :
    ∃ (K : T.kerRepresentation.Equiv
          (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
            hφ hχφ hm Φ Ψ hμG hP hΦ hPG).kerRepresentation)
      (C : T.cokerRepresentation.Equiv (graphSndIntertwiningMap
        (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ hm Φ Ψ hμG hP hΦ hPG)).cokerRepresentation),
      (∀ x, (K x : LpSection ℂ V E 2 μ) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹ x) ∧
        ∀ w, C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hcl := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hSπ := hPe.isEquivariant_sectionChartSobolevRealization_id_add_comp (hμG := hμG) (t := t)
    (hμ := hμ) (he := he) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (hm := hm) hP hΦ hPG hE hF
    hPP' hk
  have hpos' := re_inner_nonneg_sectionChartSobolevRealization_id_add_comp (hμ := hμ) (he := he)
    (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (add_nonneg hm hm) hP hP' hPP'
  have hker' := ker_sectionChartSobolevRealization_id_add_comp (hμ := hμ) (he := he)
    (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (add_nonneg hm hm) hP hP' hPP'
  have hS := hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (hμ := hμ) (he := he)
    (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (add_nonneg hm hm) hE hF hP hPP' hk
  have hSc := hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (hμ := hμ)
    (he := he) (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (add_nonneg hm hm) hE hF hP
    hPP' hk
  have hS' := (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP'
    hk).range_negPow_eq_domain_sectionChartSobolevRealization (he' := he') (φ := φ) (t' := t')
      (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (P := P) (hm := hm) (σ := 2⁻¹)
      (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
        hE hF hP hPP' (hk.trans (Nat.cast_succ k).symm)) hS hSc hpos' hker' (by push_cast; ring)
  refine exists_equiv_ker_coker_of_comp hR hcl (negPowIntertwiningMap hS hSc hSπ 2⁻¹)
    (negPowIntertwiningMap_apply hSπ 2⁻¹) (negPow_injective hpos' hker' 2⁻¹) ?_ hT
  rw [toContinuousLinearMap_negPowIntertwiningMap]
  exact hS'

/-- **The kernel and the cokernel of `P (1 + P' P)^{-1/2} A^τ`.** On a compact manifold, let `E`,
`F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an equivariant elliptic classical
pseudodifferential operator of order `m ≥ 0` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `Q : Γ(E) → Γ(E)` be an equivariant elliptic
operator of order `d ≥ 0` whose realization `A` in `L²(E, μ)` is self-adjoint, strictly positive
and has compact resolvent. For real `τ ≥ 0`, let `T = P (1 + P' P)^{-1/2} A^τ` on the graph space
of `A^τ`, the Sobolev space `H^{τ d}(M; E)` with its representation. Then
`(u, A^τ u) ↦ (1 + P' P)^{-1/2} A^τ u` is an equivalence of the representation of `G` on `ker T`
with that on the kernel of the realization of `P`, and the identity of `L²(F, μ)` induces an
equivalence of the cokernel representations. For `Q = 1 + ∇*∇` and `τ = 1/2` this is the
normalization `P (1 + P' P)^{-1/2} (1 + ∇*∇)^{1/2}` of order one. -/
theorem IsSectionClassicalElliptic.exists_equiv_ker_coker_comp_negPow_id_add_comp_comp_posPow
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {d : ℝ} {hd : 0 ≤ d}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
    (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Φ g y (Q u (g⁻¹ • y)))
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd))
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd).HasCompactResolvent)
    (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      Q hd).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd).ker = ⊥)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) (τ : ℝ≥0)
    {T : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd).posPow hA h τ).graphSpaceRepresentation (Φ.lpSectionRepresentation hμG 2)
          (Φ.lpSectionRepresentation hμG 2)
          (hQe.isEquivariant_posPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h τ)
            →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hT : ∀ z, ∃ hz : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹
            (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
              hd).posPow hA h τ).graphSnd z) ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).domain,
      T z = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
        ⟨_, hz⟩) :
    ∃ (K : T.kerRepresentation.Equiv
          (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
            hφ hχφ hm Φ Ψ hμG hP hΦ hPG).kerRepresentation)
      (C : T.cokerRepresentation.Equiv (graphSndIntertwiningMap
        (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
          hφ hχφ hm Φ Ψ hμG hP hΦ hPG)).cokerRepresentation),
      (∀ x, (K x : LpSection ℂ V E 2 μ) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹
            (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
              hd).posPow hA h τ).graphSnd x)) ∧
        ∀ w, C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  -- `A^τ` is an equivalence of its graph space with `L²(E, μ)`, so this is the previous theorem
  -- for `T A^{-τ}`.
  let e := posPowGraphSndEquiv (hA := hA) (h := h) hAπ hpos hker τ
  have he_apply (z) : e z = graphSnd _ z := by simp [e]
  let T₀ := T.comp e.symm.toContIntertwiningMap
  obtain ⟨K, C, hK, hC⟩ := hPe.exists_equiv_ker_coker_comp_negPow_id_add_comp hP hΦ hPG hE hF hPP'
    hk (T := T₀) fun f ↦ by
      obtain ⟨hz, hTz⟩ := hT (e.symm f)
      simp only [← he_apply, ContRepresentation.Equiv.apply_symm_apply] at hz hTz
      exact ⟨hz, by simpa [T₀] using hTz⟩
  have hrange : T.toContinuousLinearMap.range.map
      (ContRepresentation.Equiv.refl (Ψ.lpSectionRepresentation hμG 2)).toLinearMap =
        T₀.toContinuousLinearMap.range := by
    refine (Submodule.map_id _).trans (Submodule.ext fun w ↦ ⟨?_, ?_⟩)
    · rintro ⟨z, rfl⟩
      exact ⟨e z, by simp [T₀, ContRepresentation.Equiv.toContinuousLinearEquiv_apply]⟩
    · rintro ⟨f, rfl⟩
      exact ⟨e.symm f, by simp [T₀, ContRepresentation.Equiv.toContinuousLinearEquiv_apply]⟩
  refine ⟨(T.kerRepresentationCongr e fun v ↦ by simp [T₀]).trans K,
    (T.cokerRepresentationCongr (.refl _) hrange).trans C, fun x ↦ ?_, fun w ↦ ?_⟩
  · rw [ContRepresentation.Equiv.trans_apply, hK,
      ContIntertwiningMap.coe_kerRepresentationCongr_apply, he_apply]
  · rw [ContRepresentation.Equiv.trans_apply, ContIntertwiningMap.cokerRepresentationCongr_apply_mk]
    exact hC w

end IdAddComp

end TauCeti
