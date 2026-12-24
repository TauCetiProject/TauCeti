/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.RepresentationTheory.Continuous.Basic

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
`ker P`, and the identity of `L²(F, μ)` induces an equivalence of `coker T` with `coker P`; in the
last two cases the Hermitian metrics of `E` and `F` are assumed smooth and `2 m` a positive natural
number:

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

* `exists_equiv_ker_coker_comp_negPow`, `exists_equiv_ker_coker_comp_negPow_graphFst`: the kernel
  and the cokernel of `P A^{-σ}`, on `L²(E, μ)` and on `H^{τ d}(M; E)`.
* `exists_equiv_ker_coker_comp_negPow_id_add_comp`,
  `exists_equiv_ker_coker_comp_negPow_id_add_comp_comp_posPow`: the kernel and the cokernel of
  `P (1 + P' P)^{-1/2}` and of `P (1 + P' P)^{-1/2} A^τ`, for bundles with smooth Hermitian metrics
  and `2 m` a positive natural number.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index and its invariance under change of order) and §9 (the
  normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory LinearPMap
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace ContRepresentation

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
  let B := negPowIntertwiningMap hA h hAπ σ
  have hB (f) : B f = (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      Q hd).negPow hA h σ f := negPowIntertwiningMap_apply hAπ σ f
  have hinj : Function.Injective B := fun x y hxy ↦
    negPow_injective hpos hker σ (by simpa only [hB] using hxy)
  have hrange : B.toContinuousLinearMap.range = (sectionChartSobolevRealization hμ he ψ t
      ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm).domain := by
    rw [toContinuousLinearMap_negPowIntertwiningMap]
    exact hQe.range_negPow_eq_domain_sectionChartSobolevRealization hA h hpos hQ hker hσ
  simp only [← hB] at hT ⊢
  exact ⟨kerRepresentationEquivOfComp hR hcl B hinj hrange hT,
    (ContIntertwiningMap.cokerRepresentationCongr (.refl _) <| by
      rw [ContRepresentation.Equiv.map_toLinearEquiv_refl,
        toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]
      exact range_eq_range_toFun_of_comp hrange hT),
    coe_kerRepresentationEquivOfComp_apply hR hcl B hinj hrange hT,
    ContIntertwiningMap.cokerRepresentationCongr_apply_mk _ _⟩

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
  let B := (negPowIntertwiningMap hA h hAπ σ).comp (graphFstIntertwiningMap
    (hAπ.posPow (hA := hA) (h := h) τ))
  have hB (z) : B z = (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      Q hd).negPow hA h σ (graphFst _ z) := by simp [B]
  have hinj : Function.Injective B := fun x y hxy ↦
    graphFst_injective _ (negPow_injective hpos hker σ (by simpa only [hB] using hxy))
  have hrange : B.toContinuousLinearMap.range = (sectionChartSobolevRealization hμ he ψ t
      ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm).domain := by
    -- The range of `A^{-σ}` on the domain of `A^τ`, the range of `A^{-τ}`, is that of
    -- `A^{-(σ + τ)}`.
    rw [← hQe.range_negPow_eq_domain_sectionChartSobolevRealization hA h hpos hQ hker hστ,
      negPow_add hpos, ContIntertwiningMap.toContinuousLinearMap_comp,
      toContinuousLinearMap_negPowIntertwiningMap, toContinuousLinearMap_graphFstIntertwiningMap,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, LinearMap.range_comp,
      range_graphFst, posPow_domain]
  simp only [← hB] at hT ⊢
  exact ⟨kerRepresentationEquivOfComp hR hcl B hinj hrange hT,
    (ContIntertwiningMap.cokerRepresentationCongr (.refl _) <| by
      rw [ContRepresentation.Equiv.map_toLinearEquiv_refl,
        toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]
      exact range_eq_range_toFun_of_comp hrange hT),
    coe_kerRepresentationEquivOfComp_apply hR hcl B hinj hrange hT,
    ContIntertwiningMap.cokerRepresentationCongr_apply_mk _ _⟩

end Power

/-! ### The normalizations by `(1 + P' P)^{-1/2}` -/

section IdAddComp

variable {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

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
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  -- This is the case `Q = 1 + P' P`, `d = 2 m`, `σ = 1/2` of
  -- `exists_equiv_ker_coker_comp_negPow`. `1 + P' P` commutes with the actions, since `P` does and
  -- hence so does its formal adjoint `P'`.
  exact hPe.exists_equiv_ker_coker_comp_negPow hP hΦ hPG
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk)
    (Φ.id_add_comp_apply_eq_of_forall_integral_inner_eq Ψ hμG hΦ hPG hPP') _ _
    (re_inner_nonneg_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hP hP' hPP')
    (ker_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hP hP' hPP')
    (by push_cast; ring) hT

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
    rw [ContRepresentation.Equiv.map_toLinearEquiv_refl,
      ContIntertwiningMap.toContinuousLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
    exact (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 e.symm.surjective)).symm
  refine ⟨(T.kerRepresentationCongr e fun v ↦ by simp [T₀]).trans K,
    (T.cokerRepresentationCongr (.refl _) hrange).trans C, fun x ↦ ?_, fun w ↦ ?_⟩
  · rw [ContRepresentation.Equiv.trans_apply, hK,
      ContIntertwiningMap.coe_kerRepresentationCongr_apply, he_apply]
  · rw [ContRepresentation.Equiv.trans_apply, ContIntertwiningMap.cokerRepresentationCongr_apply_mk]
    exact hC w

end IdAddComp

end TauCeti
