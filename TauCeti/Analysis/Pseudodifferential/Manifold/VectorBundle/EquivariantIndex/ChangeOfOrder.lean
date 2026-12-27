/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.MeasureTheory.Function.LpSection.Action.ContMDiff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.SmoothSections
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OrderReduction.Equivariant

/-!
# Changing the order of an equivariant elliptic operator

Let a compact Lie group `G` act smoothly on a compact manifold `M`, preserving a finite measure `μ`
with a smooth positive density, and smoothly by fibrewise linear isometries on Hermitian bundles
`E` and `F` over `M`. Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential
operator of order `m ≥ 0`. This file shows that `P` can be brought to any other order `k ≥ 0` within
the equivariant elliptic operators, without changing its equivariant index and changing its
principal symbol only by a positive factor: there is an equivariant elliptic classical operator
`N : Γ(E) → Γ(F)` of order `k` with

`σ_k(N)(x, ξ) = w(x, ξ) σ_m(P)(x, ξ)`, `w(x, ξ) > 0`, at nonzero covectors, and `ind_G N = ind_G P`.

No invariant metric, connection or auxiliary operator is part of the data. For `k = 1` this is the
reduction to order one of the factors of an external product of elliptic operators.

## The argument

There is an equivariant elliptic classical operator `B : Γ(E) → Γ(E)` of order `k - m` that is
bijective on smooth sections and whose principal symbol at nonzero covectors is multiplication by a
positive number
(`TauCeti.exists_bijective_sectionClassicalPrincipalSymbol_eq_smul_id_and_apply_eq`). Take
`N = P ∘ B`. The equivariant isomorphism `B` of `Γ(E)` and the identity of `Γ(F)` carry `N` to `P`,
and the equivariant index depends only on the operator on smooth sections, up to such isomorphisms
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_linearEquiv`). The order `k - m` of `B` may be
negative.

## Main results

* `IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq`:
  the operator `N` of order `k`, with `σ_k(N) = w σ_m(P)` and `ind_G N = ind_G P`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index, invariant metrics and change of order) and §9 (the
  normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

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
  {m k : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

namespace IsSectionClassicalElliptic

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G] [T2Space G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

/-- **An equivariant elliptic operator can be brought to any order `k ≥ 0` without changing its
equivariant index.** Let a compact Lie group `G` act smoothly on a compact manifold `M`, preserving
a finite measure `μ` with a smooth positive density, and smoothly by fibrewise linear isometries on
Hermitian bundles `E` and `F` over `M`, and let the metric of `E` be smooth. Let `P : Γ(E) → Γ(F)`
be an equivariant elliptic classical pseudodifferential operator of real order `m ≥ 0`. For every
real `k ≥ 0` there is an equivariant elliptic classical pseudodifferential operator
`N : Γ(E) → Γ(F)` of order `k` with the equivariant index of `P`, whose principal symbol is that of
`P` multiplied by a positive function `w` of the nonzero covectors. -/
theorem exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y))) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators k)
      (hNe : IsSectionClassicalElliptic k N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧ ∀ x ξ, ξ ≠ 0 →
          sectionClassicalPrincipalSymbol k N x ξ =
            (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ
          hμG hN hNe hΦ.exists_contMDiffSection_apply_eq hNG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ.exists_contMDiffSection_apply_eq hPG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  -- `N = P ∘ B` for an invertible equivariant operator `B` of order `k - m`.
  obtain ⟨B, hB, hBe, hBb, ⟨w, hw, hBσ⟩, hBG⟩ :=
    exists_bijective_sectionClassicalPrincipalSymbol_eq_smul_id_and_apply_eq hΦ hE (k - m)
  have hN := comp_mem_sectionClassicalPseudodifferentialOperators hP hB
  have hNe := hPe.comp hP hB hBe
  have hσ := sectionClassicalPrincipalSymbol_comp hP hB
  rw [add_sub_cancel] at hN hNe hσ
  have hNG (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) := hPG g (B u) (B v) (hBG g u v huv)
  refine ⟨P ∘ₗ B, hN, hNe, hNG, ⟨w, hw, fun x ξ hξ ↦ ?_⟩, ?_⟩
  · rw [hσ, hBσ x ξ hξ, LinearMap.comp_smul, LinearMap.comp_id]
  · exact sectionChartSobolevEquivariantIndex_eq_of_linearEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hk Φ Ψ hμG hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hN hNe
      hΦ.exists_contMDiffSection_apply_eq hΨ.exists_contMDiffSection_apply_eq hNG _ _ hP hPe
      hΦ.exists_contMDiffSection_apply_eq hPG _ _ (.ofBijective B hBb) (.refl ℂ _) (fun _ ↦ rfl)
      hBG fun _ _ _ h ↦ h

end IsSectionClassicalElliptic

end TauCeti
