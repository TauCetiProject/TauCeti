/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GraphSpace

/-!
# Normalizing the order of an equivariant elliptic operator keeps its equivariant index

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let a topological group
`G` act on `M`, preserving `μ`, and on `E` and `F` by fibrewise linear isometries `Φ` and `Ψ`, with
strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. Let `P : Γ(E) → Γ(F)` be an
equivariant elliptic classical pseudodifferential operator of order `m ≥ 0`, with equivariant
index `ind_G P = [ker P] - [coker P]` (`TauCeti.sectionChartSobolevEquivariantIndex`).

Let `Q : Γ(E) → Γ(E)` be an equivariant elliptic operator of order `d ≥ 0` whose realization `A`
in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, such as the positive
connection Laplacian `1 + ∇*∇` of a metric connection invariant under the action. For `σ ≥ 0` with
`σ d = m`, the spectral power `A^{-σ}` maps `L²(E, μ)` isomorphically onto `H^m(M; E)`, the domain
of the realization of `P`, and commutes with the action
(`TauCeti.IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization`). So
`P A^{-σ}` is a bounded intertwining map `L²(E, μ) → L²(F, μ)`, and

`ind_G (P A^{-σ}) = ind_G P`

(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_eq`): `A^{-σ}` identifies
the kernel of `P A^{-σ}` with that of `P` as representations of `G`, and the two operators have the
same range. This is the equivariant form of the invariance of the index under the change of order
by spectral powers
(`TauCeti.IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_comp_negPow_eq`),
and it applies to the normalization `P (1 + P' P)^{-1/2}` by a formal adjoint `P'`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_eq`). These
are the normalizations of Atiyah and Singer that prepare the factors of an external product of
equivariant elliptic operators, here in the form that lowers the order to `0`; this file does not
show that the composites are classical pseudodifferential operators.

The argument is an instance of a general fact about closed operators: precomposing a closed
equivariant operator with an equivariant isomorphism onto its domain keeps its equivariant index
(`LinearPMap.exists_equivariantIndex_eq_of_range_eq_domain`).

## Main results

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `exists_equivariantIndex_comp_negPow_eq`: for an invariant strictly positive elliptic `Q` of
  order `d` with realization `A`, and `σ d = m`, `P A^{-σ}` has the equivariant index of `P`.
* `exists_equivariantIndex_comp_negPow_id_add_comp_eq`: `P (1 + P' P)^{-1/2}` has the equivariant
  index of `P`, for a formal adjoint `P'` of `P`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of an equivariant elliptic operator, and its invariance under change of
  order) and §9 (the normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory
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
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {d : ℝ} {hd : 0 ≤ d}
  {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] {Φ : IsometricBundleAction ℂ V E G}
  {Ψ : IsometricBundleAction ℂ W F G} {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

/-- **Normalizing the order by `A^{-σ}` keeps the equivariant index.** On a compact manifold, let a
topological group `G` act preserving `μ`, and on Hermitian bundles `E` and `F` by fibrewise linear
isometries with strongly continuous representations on `L²`. Let `P : Γ(E) → Γ(F)` be an
equivariant elliptic classical pseudodifferential operator of order `m ≥ 0`, and `Q : Γ(E) → Γ(E)`
an equivariant elliptic operator of order `d ≥ 0` whose realization `A` in `L²(E, μ)` is
self-adjoint, strictly positive and has compact resolvent. For `σ ≥ 0` with `σ d = m`, the operator
`P A^{-σ}` is a bounded intertwining map `T : L²(E, μ) → L²(F, μ)`, that is, `A^{-σ} f` lies in the
domain `H^m(M; E)` of the realization of `P`, which sends it to `T f`. It is Fredholm with the
equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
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
      hd).ker = ⊥) (σ : ℝ≥0) (hσ : σ * d = m) :
    ∃ T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ f, ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ f, T f) ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).graph) ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm,
        T.equivariantIndex hT hcE hcF =
          sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
            Ψ hμG hP hPe hΦ hPG hcE hcF := by
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hF : (LinearPMap.graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm := by
    rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
    exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
      χ hχ b' hφ hχφ hm hP
  -- `A^{-σ}` commutes with the action, and maps `L²(E, μ)` onto `H^{σ d}(M; E) = H^m(M; E)`.
  let B : Φ.lpSectionRepresentation hμG 2 →ⁱL Φ.lpSectionRepresentation hμG 2 :=
    ⟨(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd).negPow hA
      h σ, fun g ↦
        (hQe.commute_negPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h hker σ g).eq⟩
  have hB : B.toContinuousLinearMap.range =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
        hm).domain := by
    rw [sectionChartSobolevRealization_def, LinearMap.domain_domainOperator]
    subst hσ
    exact hQe.range_negPow_sectionChartSobolevRealization hA h hpos hQ hker σ
  obtain ⟨T, hT, hFT, hidx⟩ := LinearPMap.exists_equivariantIndex_eq_of_range_eq_domain
    (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
      hm hP) hR B (LinearPMap.negPow_injective hpos hker σ) hB hF hcE hcE hcF
  refine ⟨T, hT, hFT, ?_⟩
  rw [hidx, sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
    hm Φ Ψ hμG hP hPe hΦ hPG hcE hcF hR hF]

/-- **The normalization `P (1 + P' P)^{-1/2}` keeps the equivariant index.** On a compact manifold,
let a topological group `G` act preserving `μ`, and on bundles `E` and `F` with smooth Hermitian
metrics by fibrewise linear isometries with strongly continuous representations on `L²`, the
action on `E` mapping smooth sections to smooth sections. Let `P : Γ(E) → Γ(F)` be an equivariant
elliptic classical pseudodifferential operator of order `m` with `2 m` a positive natural number,
and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`; it is equivariant as well
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`). Let `A` be the realization of
`1 + P' P` in `L²(E, μ)`. Then `P A^{-1/2}` is a bounded intertwining map
`T : L²(E, μ) → L²(F, μ)`, that is, `A^{-1/2} f` lies in the domain `H^m(M; E)` of the realization
of `P`, which sends it to `T f`. It is Fredholm with the equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_eq
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {k : ℕ} (hmm : 0 ≤ m + m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hk : m + m = k + 1)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    ∃ T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ f, ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) hmm).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP'
              hk) 2⁻¹ f, T f) ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).graph) ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm,
        T.equivariantIndex hT hcE hcF =
          sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
            Ψ hμG hP hPe hΦ hPG hcE hcF := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  refine hPe.exists_equivariantIndex_comp_negPow_eq hP hΦ hPG hcE hcF
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk) (fun g u v huv y ↦ ?_) _ _
    (fun u ↦ (sq_nonneg _).trans
      (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP' u))
    (ker_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP') 2⁻¹ (by push_cast; ring)
  -- `1 + P' P` commutes with the action, since `P` does and hence so does its formal adjoint `P'`.
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_add, Pi.add_apply,
    IsometricBundleAction.formalAdjoint_apply_eq Φ Ψ hμG hPP' hΦ hPG (hPG g u v huv), huv,
    map_add]

end TauCeti
