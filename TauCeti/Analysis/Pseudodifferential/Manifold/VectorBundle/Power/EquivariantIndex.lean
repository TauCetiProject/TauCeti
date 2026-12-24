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
# Changing the order of an equivariant elliptic operator keeps its equivariant index

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles with Hermitian fibres. Let a topological group
`G` act on `M`, preserving `μ`, and on `E` and `F` by fibrewise linear isometries, with strongly
continuous representations on `L²(E, μ)` and `L²(F, μ)`. Let `P : Γ(E) → Γ(F)` be an equivariant
elliptic classical pseudodifferential operator of order `m ≥ 0`, with equivariant index
`ind_G P = [ker P] - [coker P]` (`TauCeti.sectionChartSobolevEquivariantIndex`).

Let `Q : Γ(E) → Γ(E)` be an equivariant elliptic operator of order `d ≥ 0` whose realization `A`
in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, such as `1 + ∇*∇` for a
`G`-invariant metric connection `∇`. Its powers are equivariant, and the domain of `A^τ` is the
Sobolev space `H^{τ d}(M; E)`, which therefore carries the representation of `G` on the graph space
of `A^τ`. For `σ, τ ≥ 0` with `(σ + τ) d = m`, the composite `P A^{-σ}` is a bounded operator
`H^{τ d}(M; E) → L²(F, μ)` commuting with the actions. This file shows that it is Fredholm with
the equivariant index of `P`, and has the range of `P`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_graphFst_eq`):
the right factor `A^{-σ}` is an equivalence of representations from the graph space of `A^τ` onto
that of the realization of `P`, so it identifies the kernels and the cokernels equivariantly. The
case `τ = 0` is the bounded operator `P A^{-m/d}` on `L²(E, μ)`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_eq`).

For `d = 2`, the order-one normalization of `P`, of order `m ≥ 1`, is the case `τ = 1/2`,
`σ = (m - 1)/2`: the operator `P A^{-(m-1)/2} : H¹(M; E) → L²(F, μ)` has the equivariant index of
`P`. For a formal adjoint `P'` of `P`, which is equivariant
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`), the case `Q = 1 + P' P`, `d = 2 m`,
`σ = 1/2`, `τ = 0` is the normalization `P (1 + P' P)^{-1/2}`, a bounded operator
`L²(E, μ) → L²(F, μ)` with the equivariant index of `P`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_eq`).

The second normalization composes `P (1 + P' P)^{-1/2}` further on the right with the positive
power `A^τ` of an operator `Q` as in the second paragraph, typically `L^{1/2}` for `L = 1 + ∇*∇`.
Since `A^τ` is an equivalence of representations from its graph space onto `L²(E, μ)`, the bounded
operator `P (1 + P' P)^{-1/2} A^τ : H^{τ d}(M; E) → L²(F, μ)` again has the range and the
equivariant index of `P`
(`exists_equivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq` in the namespace
`TauCeti.IsSectionClassicalElliptic`).

These are the equivariant forms of the index statements of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Index`. They do not show that the
composites are classical pseudodifferential operators. For the second normalization
`P (1 + P' P)^{-1/2} A^τ` this, and its principal symbol, are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization`
(`exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow` in
the namespace `TauCeti.IsSectionClassicalElliptic`). That the classical operators so obtained are
equivariant and elliptic, with the equivariant index of `P`, is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization.EquivariantIndex`.

## Main results

* `TauCeti.IsometricBundleAction.id_add_comp_apply_eq_of_forall_integral_inner_eq`: if `P` is
  equivariant, so is `1 + P' P`.

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `range_and_equivariantIndex_comp_equiv_eq`: composing an intertwining map with the range and the
  equivariant index of `P` with an equivalence of representations keeps both.
* `exists_equivariantIndex_comp_negPow_eq`: for `σ d = m`, the bounded operator `P A^{-σ}` on
  `L²(E, μ)` is Fredholm with the range and the equivariant index of `P`.
* `exists_equivariantIndex_comp_negPow_graphFst_eq`: for `(σ + τ) d = m`, the bounded operator
  `P A^{-σ} : H^{τ d}(M; E) → L²(F, μ)` is Fredholm with the range and the equivariant index of
  `P`.
* `exists_equivariantIndex_comp_negPow_id_add_comp_eq`: the bounded operator `P (1 + P' P)^{-1/2}`
  on `L²(E, μ)` is Fredholm with the range and the equivariant index of `P`.
* `exists_equivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq`: the bounded operator
  `P (1 + P' P)^{-1/2} A^τ : H^{τ d}(M; E) → L²(F, μ)` is Fredholm with the range and the
  equivariant index of `P`.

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
  {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] {Φ : IsometricBundleAction ℂ V E G}
  {Ψ : IsometricBundleAction ℂ W F G} {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)

/-! ### Composition with an equivalence of representations -/

/-- **Composing with an equivalence keeps the range and the equivariant index.** Let
`P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of order
`m ≥ 0` on a compact manifold, and `T : L²(E, μ) → L²(F, μ)` an intertwining map with the range of
`P` that is Fredholm with the equivariant index of `P`. For every equivalence `e` from a strongly
continuous representation onto `L²(E, μ)`, the composite `T e` again has the range of `P` and is
Fredholm with the equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.range_and_equivariantIndex_comp_equiv_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {η : ContRepresentation ℂ G X}
    (hη : ∀ v, Continuous fun g ↦ η g v) (e : η.Equiv (Φ.lpSectionRepresentation hμG 2))
    {T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hrange : T.toContinuousLinearMap.range = LinearMap.range
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm).toFun)
    (hF : T.toContinuousLinearMap.IsFredholm)
    (hindex : T.equivariantIndex hF hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hP hPe hΦ hPG hcE hcF) :
    (T.comp e.toContIntertwiningMap).toContinuousLinearMap.range = LinearMap.range
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).toFun ∧
      ∃ hT : (T.comp e.toContIntertwiningMap).toContinuousLinearMap.IsFredholm,
        (T.comp e.toContIntertwiningMap).equivariantIndex hT hη hcF =
          sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
            Ψ hμG hP hPe hΦ hPG hcE hcF :=
  ⟨(LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 e.surjective)).trans hrange,
    hF.comp_equiv e.toContinuousLinearEquiv,
    (T.equivariantIndex_comp_equiv e hF hη hcE hcF).trans hindex⟩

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

include hP hPe hΦ hPG hQ hQe hQG hpos hker

/-- **Lowering the order by an invariant power keeps the equivariant index.** On a compact
manifold, let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of
order `m ≥ 0`, and `Q : Γ(E) → Γ(E)` an equivariant elliptic operator of order `d ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent. For
`σ ≥ 0` with `σ d = m`, the bounded operator `T = P A^{-σ}` on `L²(E, μ)`, which sends `f` to
the realization of `P` at `A^{-σ} f ∈ H^m(M; E)`, commutes with the actions, has the range of `P`,
and is Fredholm with the equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_eq
    {σ : ℝ≥0} (hσ : σ * d = m) :
    ∃ T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ f, ∃ hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
            hχ b' hφ hχφ P hm).domain,
        T f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨_, hf⟩) ∧
      T.toContinuousLinearMap.range = LinearMap.range
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).toFun ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm, T.equivariantIndex hT hcE hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  set R := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  -- The domain of the realization of `P`, `H^m(M; E)`, is that of `A^σ`, `H^{σ d}(M; E)`.
  have hdom : R.domain = (A.posPow hA h σ).domain := by
    ext f
    rw [mem_domain_sectionChartSobolevRealization_iff,
      hQe.domain_posPow_sectionChartSobolevRealization hA h hpos hQ hker σ, LinearMap.mem_range]
    exact Set.ext_iff.1 (range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ hσ.symm
      hm (mul_nonneg σ.coe_nonneg hd)) f
  set eq := negPowGraphSpaceEquiv hAπ hpos hker (hPe.isClosed_sectionChartSobolevRealization hμ he
    ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hP) hR hdom
  have hF : (graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm := by
    rw [toContinuousLinearMap_graphSndIntertwiningMap]
    exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
      χ hχ b' hφ hχφ hm hP
  refine ⟨(graphSndIntertwiningMap hR).comp eq.toContIntertwiningMap, fun f ↦
    ⟨hdom ▸ negPow_mem_posPow_domain σ f, ?_⟩, ?_, hF.comp_equiv eq.toContinuousLinearEquiv, ?_⟩
  · -- `T f` is `R` at the first coordinate `A^{-σ} f` of `eq f`.
    rw [ContIntertwiningMap.comp_apply, ContRepresentation.Equiv.coe_toContIntertwiningMap,
      graphSndIntertwiningMap_apply, ← graphSnd_apply, graphSnd_negPowGraphSpaceEquiv_apply]
  · refine (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 eq.surjective)).trans ?_
    rw [toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd]
  · exact ((graphSndIntertwiningMap hR).equivariantIndex_comp_equiv eq hF hcE
      (continuous_graphSpaceRepresentation_apply hR hcE hcF) hcF).trans
      (sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
        Ψ hμG hP hPe hΦ hPG hcE hcF hR hF).symm

/-- **Changing the order by invariant powers keeps the equivariant index.** On a compact
manifold, let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of
order `m ≥ 0`, and `Q : Γ(E) → Γ(E)` an equivariant elliptic operator of order `d ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent. For
`σ, τ ≥ 0` with `(σ + τ) d = m`, the bounded operator `T = P A^{-σ}` from the graph space of `A^τ`,
the Sobolev space `H^{τ d}(M; E)` with its representation, to `L²(F, μ)`, which sends `(u, A^τ u)`
to the realization of `P` at `A^{-σ} u ∈ H^m(M; E)`, commutes with the actions, has the range of
`P`, and is Fredholm with the equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_graphFst_eq
    {σ τ : ℝ≥0} (hστ : (σ + τ : ℝ≥0) * d = m) :
    ∃ T : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd).posPow hA h τ).graphSpaceRepresentation (Φ.lpSectionRepresentation hμG 2)
          (Φ.lpSectionRepresentation hμG 2)
          (hQe.isEquivariant_posPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h τ)
            →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ z, ∃ hz : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hd).negPow hA h σ (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
            hψ hρψ Q hd).posPow hA h τ).graphFst z) ∈
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
            hm).domain,
        T z = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨_, hz⟩) ∧
      T.toContinuousLinearMap.range = LinearMap.range
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).toFun ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm, T.equivariantIndex hT
          (continuous_graphSpaceRepresentation_apply _ hcE hcE) hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  -- `T` is the operator `P A^{-(σ + τ)}` on `L²(E, μ)` composed with `A^τ` on its graph space.
  obtain ⟨T, hT, hrange, hF, hindex⟩ :=
    hPe.exists_equivariantIndex_comp_negPow_eq (he' := he') (φ := φ) (t' := t') (χ := χ)
      (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hm) hP hΦ hPG hcE hcF hQ hQe hQG hA h
      hpos hker hστ
  set eq := posPowGraphSndEquiv hAπ hpos hker τ
  refine ⟨T.comp eq.toContIntertwiningMap, fun z ↦ ?_,
    hPe.range_and_equivariantIndex_comp_equiv_eq hP hΦ hPG hcE hcF _ eq hrange hF hindex⟩
  · -- `A^{-(σ + τ)} (A^τ u) = A^{-σ} u` for `z = (u, A^τ u)`.
    have hneg : A.negPow hA h (σ + τ) (eq z) = A.negPow hA h σ ((A.posPow hA h τ).graphFst z) := by
      rw [negPow_add hpos, mul_apply_eq_comp, posPowGraphSndEquiv_apply,
        graphSnd_apply_eq_apply_graphFst, negPow_posPow hpos hker]
    obtain ⟨hz, hTz⟩ := hT (eq z)
    refine ⟨hneg ▸ hz, ?_⟩
    rw [ContIntertwiningMap.comp_apply, ContRepresentation.Equiv.coe_toContIntertwiningMap, hTz]
    exact congrArg _ (Subtype.ext hneg)

end Power

/-! ### The normalization `P (1 + P' P)^{-1/2}` -/

section OneAddComp

variable {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [TopologicalSpace G] in
/-- **`1 + P' P` is equivariant.** Let a group `G` act on a compact manifold, preserving the measure
`μ`, which is positive on nonempty open sets, and on Hermitian bundles `E` and `F` by fibrewise
linear isometries, mapping smooth sections of `E` to smooth sections. If `P : Γ(E) → Γ(F)` commutes
with the actions and `P'` is a formal adjoint of `P`, then `1 + P' P` commutes with the action on
`Γ(E)`, since `P'` commutes with the actions as well
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`). -/
theorem IsometricBundleAction.id_add_comp_apply_eq_of_forall_integral_inner_eq
    [μ.IsOpenPosMeasure] (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v y =
      Φ g y ((LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u (g⁻¹ • y)) := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_add, Pi.add_apply, hv y,
    IsometricBundleAction.formalAdjoint_apply_eq Φ Ψ hμG hPP' hΦ hPG (hPG g u v hv) y,
    _root_.map_add]

include hP hPe hΦ hPG

/-- **The normalization `P (1 + P' P)^{-1/2}` keeps the equivariant index.** On a compact
manifold, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an equivariant
elliptic classical pseudodifferential operator of order `m ≥ 0` with `2 m` a positive natural
number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`; it is equivariant as well
(`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`). Let `A` be the realization of
`1 + P' P` in `L²(E, μ)`. The bounded operator `T = P A^{-1/2}` on `L²(E, μ)`, which sends `f` to
the realization of `P` at `A^{-1/2} f ∈ H^m(M; E)`, commutes with the actions, has the range of
`P`, and is Fredholm with the equivariant index of `P`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    ∃ T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ f, ∃ hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹ f ∈
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
            hm).domain,
        T f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨_, hf⟩) ∧
      T.toContinuousLinearMap.range = LinearMap.range
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).toFun ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm, T.equivariantIndex hT hcE hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  exact hPe.exists_equivariantIndex_comp_negPow_eq hP hΦ hPG hcE hcF
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk)
    (Φ.id_add_comp_apply_eq_of_forall_integral_inner_eq Ψ hμG hΦ hPG hPP') _ _
    (re_inner_nonneg_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hP hP' hPP')
    (ker_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hP hP' hPP')
    (by push_cast; ring)

end OneAddComp

/-! ### The second normalization `P (1 + P' P)^{-1/2} A^τ` -/

section SecondNormalization

variable {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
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
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd).ker = ⊥)

include hP hPe hΦ hPG hQ hQe hQG hpos hker

/-- **The second normalization `P (1 + P' P)^{-1/2} A^τ` keeps the equivariant index.** On a
compact manifold, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an
equivariant elliptic classical pseudodifferential operator of order `m ≥ 0` with `2 m` a positive
natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `Q : Γ(E) → Γ(E)` be an
equivariant elliptic operator of order `d ≥ 0` whose realization `A` in `L²(E, μ)` is self-adjoint,
strictly positive and has compact resolvent, such as `1 + ∇*∇` for a `G`-invariant metric
connection `∇`. For real `τ ≥ 0`, the bounded operator `T = P (1 + P' P)^{-1/2} A^τ` from the graph
space of `A^τ`, the Sobolev space `H^{τ d}(M; E)` with its representation, to `L²(F, μ)`, which
sends `(u, A^τ u)` to the realization of `P` at `(1 + P' P)^{-1/2} A^τ u ∈ H^m(M; E)`, commutes
with the actions, has the range of `P`, and is Fredholm with the equivariant index of `P`. For
`Q = 1 + ∇*∇` and `τ = 1/2` this is the normalization `P (1 + P' P)^{-1/2} L^{1/2}`, from
`H¹(M; E)` to `L²(F, μ)`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) (τ : ℝ≥0) :
    ∃ T : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd).posPow hA h τ).graphSpaceRepresentation (Φ.lpSectionRepresentation hμG 2)
          (Φ.lpSectionRepresentation hμG 2)
          (hQe.isEquivariant_posPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h τ)
            →ⁱL Ψ.lpSectionRepresentation hμG 2,
      (∀ z, ∃ hz : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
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
          ⟨_, hz⟩) ∧
      T.toContinuousLinearMap.range = LinearMap.range
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).toFun ∧
      ∃ hT : T.toContinuousLinearMap.IsFredholm, T.equivariantIndex hT
          (continuous_graphSpaceRepresentation_apply _ hcE hcE) hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  -- `T` is the operator `P (1 + P' P)^{-1/2}` on `L²(E, μ)` composed with `A^τ` on its graph
  -- space, which is an equivalence of representations onto `L²(E, μ)`.
  obtain ⟨T, hT, hrange, hF, hindex⟩ :=
    hPe.exists_equivariantIndex_comp_negPow_id_add_comp_eq (he' := he') (φ := φ) (t' := t')
      (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hm) (t := t) (hρ := hρ) (b := b)
      (hψ := hψ) (hρψ := hρψ) (hμ := hμ) hP hΦ hPG hcE hcF hE hF hPP' hk
  have hAπ := hQe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hd Φ Φ hμG hQ hΦ hQG
  set eq := posPowGraphSndEquiv hAπ hpos hker τ
  refine ⟨T.comp eq.toContIntertwiningMap, fun z ↦ ?_,
    hPe.range_and_equivariantIndex_comp_equiv_eq hP hΦ hPG hcE hcF _ eq hrange hF hindex⟩
  · obtain ⟨hz, hTz⟩ := hT (eq z)
    have hez : eq z = ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        Q hd).posPow hA h τ).graphSnd z := posPowGraphSndEquiv_apply hAπ hpos hker τ z
    refine ⟨hez ▸ hz, ?_⟩
    rw [ContIntertwiningMap.comp_apply, ContRepresentation.Equiv.coe_toContIntertwiningMap, hTz]
    exact congrArg _ (Subtype.ext (by simp only [hez]))

end SecondNormalization

end TauCeti
