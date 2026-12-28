/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.L2
public import TauCeti.Geometry.Manifold.VectorBundle.Section.HaarAverage
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.Average

/-!
# The equivariant index of Haar averages of norm approximations

Let a compact Lie group `G` act on a compact manifold `M`, preserving a measure `μ` with a smooth
positive density, and on Hermitian bundles `E` and `F` over `M` by fibrewise linear isometries, with
its unitary representations on `L²(E, μ)` and `L²(F, μ)`. Let `A : H^m(M; E) → L²(F, μ)` be a
bounded operator, `m ≥ 0`, such that the partial operator `[x] ↦ A x` in `L²`, with domain the
image of `H^m(M; E)`, is closed, commutes with the actions of `G`, and is Fredholm on its graph
space. It need not be a pseudodifferential operator; it has an equivariant index
`[ker] - [coker]` (`ContIntertwiningMap.equivariantIndex`).

This file shows that the classical operators close to `A` in the norm of operators
`H^m(M; E) → L²(F, μ)` have, once made equivariant by Haar averaging, the equivariant index of `A`
(`TauCeti.exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt`): there is
a `δ > 0` such that if a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, not
necessarily equivariant, has extension within `δ` of `A`, then every elliptic classical operator
`Q` which is the Haar average of `P`, and so equivariant, has
`ind_G Q = ind_G A` (`TauCeti.sectionChartSobolevEquivariantIndex`).

The point is that the averaging takes place on one fixed Hilbert space for all such `P`: the graph
space of `A`, on which the action of `G` is unitary. The realizations of every `P` and every `Q`
have the domain `H^m(M; E)`, isomorphic to that graph space by the closed graph theorem. Read on it,
the Haar average of the extension of `P` is the extension of `Q`
(`TauCeti.IsometricBundleAction.averageOperator_sectionChartSobolevExtension_comp_eq`): the two
agree on the dense subspace of smooth sections, where the average is the pointwise average of the
moved sections (`averageOperator_apply_eq_toLp_of_forall_apply_eq_integral` in
`TauCeti.IsometricBundleAction`). Averaging over unitary representations does not move an operator
further from the intertwiner `A`, and the equivariant index is locally constant
(`exists_pos_equivariantIndex_graphSndIntertwiningMap_eq_of_averageOperator_eq` in
`ContinuousLinearMap`).

This is how the equivariant index of a closed equivariant operator that is not pseudodifferential,
such as the operator `D_P ⊗ 1 + Γ ⊗ D_Q` built from two elliptic operators on a product of
manifolds, is computed from classical approximations of it in the norm of operators `H^m → L²`,
which need not commute with the action.

## Main results

* `TauCeti.IsometricBundleAction.averageOperator_sectionChartSobolevExtension_comp_eq`: the Haar
  average of the extension of `P`, read on the graph space of `A`, is the extension of the Haar
  average `Q` of `P`.
* `TauCeti.exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt`: Haar
  averages of classical operators close to `A` have the equivariant index of `A`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6) (averaging over a compact group), and §9, pp. 526–530 (the external product of
  elliptic operators, whose equivariant index is computed through such approximations).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph LinearPMap
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {m : ℝ} (hm : 0 ≤ m)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IG ∞ G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MulAction G M] (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

namespace IsometricBundleAction

/-- **The Haar average of the extension of `P` is the extension of the Haar average of `P`.** Let
`A : H^m(M; E) → L²(F, μ)` be such that the partial operator `[x] ↦ A x` in `L²`, with domain the
image of `H^m(M; E)`, is closed and commutes with the actions of a compact Lie group `G`. Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`, not necessarily
equivariant, and `Q` a classical operator of order `m` which is its Haar average,

`φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)`

for the normalized Haar measure `ν`, every smooth section `s` and every continuous linear functional
`φ` on `F x`, where `σ g` moves smooth sections of `E` by `g⁻¹`. Read on the graph space of `A`
through the isomorphism `x ↦ ([x], A x)` of `H^m(M; E)` onto it
(`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`), the Haar average of the extension
`H^m(M; E) → H⁰(M; F) = L²(F, μ)` of `P` (`ContRepresentation.averageOperator`) is the extension
of `Q`. -/
theorem averageOperator_sectionChartSobolevExtension_comp_eq
    {A : sectionChartSobolevSpace he ψ t ρ hρ b m →L[ℂ] LpSection ℂ W F 2 μ}
    (hAcl :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
        A.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
          hm)).IsClosed)
    (hAf :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
        A.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
          hm)).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ s, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 s z.2))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQP : ∀ s x (φ : F x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂haarProb G) :
    ContRepresentation.averageOperator
        (LinearPMap.graphSpaceRepresentation _ _ _ hAf)
        (continuous_graphSpaceRepresentation_apply hAf hcE
          (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
            ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous)))
        (Ψ.lpSectionRepresentation hμG 2)
        (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
          ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous))
        (((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0) ∘L
          ((ContinuousLinearMap.domainOperatorGraphSpaceEquiv hAcl).symm :
            _ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b m)) =
      ((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q m 0) ∘L
        ((ContinuousLinearMap.domainOperatorGraphSpaceEquiv hAcl).symm :
          _ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b m) := by
  have := hAcl.completeSpace_graphSpace
  set ε := ContinuousLinearMap.domainOperatorGraphSpaceEquiv hAcl
  set u := fun s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦
    ε (toSectionChartSobolevSpace he ψ t ρ hρ b m s)
  -- On the image `u s` of a smooth section, the extension of an operator of order `m` is the class
  -- of its value.
  have hext {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
      (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (s) :
      (((sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R m 0) ∘L
          (ε.symm : _ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b m)) (u s) =
        ContMDiffSection.toLp 2 μ (R s) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, u,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hR hψ hρψ (sub_self m).ge,
      sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
  -- Moving `u s` by `g⁻¹` in the graph space gives `u (σ g s)`: both have first coordinate the
  -- class of `σ g s`, and a vector of the graph space is determined by its first coordinate.
  have hu (g : G) (s) : LinearPMap.graphSpaceRepresentation _ _ _ hAf g⁻¹ (u s) = u (σ g s) := by
    refine graphFst_injective _ ?_
    rw [graphFst_graphSpaceRepresentation_apply]
    simp only [graphFst_apply, u, ε, ContinuousLinearMap.coe_domainOperatorGraphSpaceEquiv_apply,
      WithLp.toLp_fst, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
    exact Φ.lpSectionRepresentation_apply_toLp hμG (hσΦ g s)
  -- Both sides are continuous and agree on the dense set of the vectors `u s`.
  have hdense : DenseRange u :=
    ε.surjective.denseRange.comp (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b m)
      ε.continuous
  refine ContinuousLinearMap.ext fun z ↦ congrFun (hdense.equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun s ↦ ?_)) z
  simp only [Function.comp_apply]
  rw [hext hQ s]
  exact Ψ.averageOperator_apply_eq_toLp_of_forall_apply_eq_integral hμG hP hcont _ _ _ (hext hP)
    hσ hu hQP s

end IsometricBundleAction

/-- **Haar averages of norm approximations have the equivariant index of the operator they
approximate.** Let a compact Lie group `G` act on a compact manifold, preserving `μ`, and on the
Hermitian bundles `E` and `F` by fibrewise linear isometries, with strongly continuous
representations on `L²(E, μ)` and `L²(F, μ)`. Let `A : H^m(M; E) → L²(F, μ)`, `m ≥ 0`, be such
that the partial operator `[x] ↦ A x` in `L²`, with domain the image of `H^m(M; E)`, is closed,
commutes with the actions, and is Fredholm on its graph space. Then there is a `δ > 0` with the
following property. Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`,
not necessarily equivariant, whose extension `H^m(M; E) → H⁰(M; F) = L²(F, μ)` is within `δ` of
`A` in operator norm, and let `Q` be an elliptic classical operator of order `m` which is the Haar
average of `P`,

`φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)`

for the normalized Haar measure `ν`, where `σ g` moves smooth sections of `E` by `g⁻¹`, such as the
average given by
`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq`
(in `TauCeti`). Such a `Q` commutes with the actions
(`TauCeti.IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral`), and its
equivariant index (`TauCeti.sectionChartSobolevEquivariantIndex`) is the equivariant index of
`A`. -/
theorem exists_pos_sectionChartSobolevEquivariantIndex_eq_of_norm_sub_lt
    {A : sectionChartSobolevSpace he ψ t ρ hρ b m →L[ℂ] LpSection ℂ W F 2 μ}
    (hAcl :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
        A.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
          hm)).IsClosed)
    (hAf :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm).toLinearMap.domainOperator
        A.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
          hm)).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
    (hAF : (graphSndIntertwiningMap hAf).toContinuousLinearMap.IsFredholm)
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ s, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 s z.2))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y))) :
    ∃ δ > 0, ∀ P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      P ∈ sectionClassicalPseudodifferentialOperators m →
      ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ] LpSection ℂ W F 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m 0 - A‖ < δ →
      ∀ (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
        (hQe : IsSectionClassicalElliptic m Q)
        (hQP : ∀ s x (φ : F x →L[ℂ] ℂ),
          φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂haarProb G),
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
            hμG hQ hQe (fun g u ↦ ⟨σ g⁻¹ u, fun y ↦ by rw [hσΦ, inv_inv g]⟩)
            (fun g _ _ hv y ↦
              IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral hσΦ hQP g
                hv y) hcE
            (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
              ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous)) =
          (graphSndIntertwiningMap hAf).equivariantIndex hAF
            (continuous_graphSpaceRepresentation_apply hAf hcE
              (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
                ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous)))
            (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
              ENNReal.ofNat_ne_top (fun u ↦ hcont u u.contMDiff.continuous)) := by
  have hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f :=
    Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG ENNReal.ofNat_ne_top
      (fun u ↦ hcont u u.contMDiff.continuous)
  have hΦ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)) :=
    ⟨σ g⁻¹ u, fun y ↦ by rw [hσΦ, inv_inv g]⟩
  obtain ⟨δ, hδ, h⟩ :=
    ContinuousLinearMap.exists_pos_equivariantIndex_graphSndIntertwiningMap_eq_of_averageOperator_eq
      hcE hcF (Φ.isUnitary_lpSectionRepresentation hμG) (Ψ.isUnitary_lpSectionRepresentation hμG)
      hAcl hAf hAF
  refine ⟨δ, hδ, fun P Q hP hPA hQ hQe hQP ↦ ?_⟩
  -- `Q` is equivariant, as the Haar average of `P`.
  have hQG (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : Q v y = Ψ g y (Q u (g⁻¹ • y)) :=
    IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral hσΦ hQP g hv y
  -- The equivariant index of `Q` is that of its realization, a partial operator with the same
  -- domain as `A`.
  obtain ⟨_, _, _, hQidx⟩ :=
    isClosed_and_exists_sectionChartSobolevEquivariantIndex_eq_equivariantIndex hμ he ψ t ρ
      hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hQ hQe hΦ hQG hcE hcF
  obtain ⟨_, _, _, hidx⟩ := h _ _ hPA
    (Φ.averageOperator_sectionChartSobolevExtension_comp_eq hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm Ψ hμG hAcl hAf hcE hcont hσ hσΦ hP hQ hQP)
  rw [hQidx]
  exact hidx

end TauCeti
