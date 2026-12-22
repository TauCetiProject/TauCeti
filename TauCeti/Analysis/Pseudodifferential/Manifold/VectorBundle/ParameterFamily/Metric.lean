/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Conj
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Unitary
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InducedMetric.Lp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Multiplication

/-!
# Powers of continuous families of elliptic operators for varying Hermitian metrics

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products `h` with continuous norms. Read the Sobolev spaces
`H^s(M; E)` through fixed chart and frame data whose chart cutoffs add up to `1`.

Let `y ↦ Φ y` be a family of bundle automorphisms of `E`, continuous on the total space together
with their inverses, acting on smooth sections as invertible operators `G y : Γ(E) ≃ Γ(E)`,
`(G y u) x = Φ y x (u x)`. They define the family of Hermitian metrics `h_y = h(Φ y ·, Φ y ·)`,
installed on the copy `TauCeti.WithInducedMetric (Φ y)` of `E`, whose fibre norm is supplied as an
instance (`TauCeti.WithInducedMetric.continuousFiberNorm` provides it from the continuity of `Φ y`).
Let `y ↦ P y` be a family of elliptic classical pseudodifferential operators `Γ(E) → Γ(E)` of order
`m > 0`, and suppose that the realization `A y` of `P y` in `L²(E, h_y, μ)`, with domain `H^m` of
the copy read through any trivializations of the copy with the same chart and frame cutoffs
(`TauCeti.sectionChartSobolevRealization`), for instance the trivializations of `E` transported to
the copy (`Bundle.Trivialization.withInducedMetric`), is self-adjoint with compact resolvent and
strictly positive. This is the situation of a family of operators each formally self-adjoint for
its own Hermitian metric. For every real `s ≥ 0` and `r`, the spectral power `A_y^{-s}`
(`LinearPMap.negPow`) extends from smooth sections to a map `H^r(M; E) → H^{r + s m}(M; E)`.

The spaces `L²(E, h_y, μ)` vary with `y`, but the Sobolev spaces `H^r(M; E)` do not, so these
extensions can be compared across `y`. This file shows that they depend continuously on `y` in the
operator norm, as soon as the extensions of the `P y` and of the `G y` do
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_withInducedMetric` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The extensions of the `G y` are continuous when `Φ` is
jointly smooth in the parameter, taken in a real normed space, and the point of `M`
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_withInducedMetric_of_contMDiff`,
same namespace). The fixed-metric case is
`TauCeti.IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
and families of densities are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Density`.

The identification of the smooth sections of `E` with those of the copy, and its inverse, have
order `0` (`contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero` and
`contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero` in the namespace
`TauCeti.WithInducedMetric`), so reading `P y` on the sections of the copy keeps it classical of
order `m` (`conj_contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators`, same
namespace), as needed to realize it in `L²(E, h_y, μ)`.

## The argument

The map `u ↦ Φ y u` is a unitary `L²(E, h_y, μ) ≃ L²(E, h, μ)`
(`TauCeti.LpSection.withInducedMetricEquiv`), acting on smooth sections as `G y`
(`TauCeti.LpSection.withInducedMetricEquiv_toLp`). It conjugates `A y` to the realization `B y` in
`L²(E, h, μ)` of `Q y = G y P y (G y)⁻¹`
(`TauCeti.sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq`), so `B y` is again
self-adjoint with compact resolvent and strictly positive, and it carries `A_y^{-s}` to `B_y^{-s}`
(`TauCeti.comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq`). Hence an extension of
`A_y^{-s}` extends the conjugated power `(G y)⁻¹ B_y^{-s} G y`, for the fixed metric `h`, and
these are continuous in `y` by
`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj` in the namespace
`TauCeti.IsSectionClassicalElliptic`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

open WithInducedMetric

/-! ### The identification with the copy carrying an induced metric -/

namespace WithInducedMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E E' : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {Φ : ∀ x, E x ≃L[ℂ] E' x}

variable (Φ) in
/-- The identification of the smooth sections of `E` with those of the copy carrying the metric
induced by `Φ` has order `0`. -/
theorem contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero :
    (contMDiffSectionEquiv (V := V) 𝓘(ℝ, CoordinateSpace n) Φ ∞ :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯) ∈
      sectionClassicalPseudodifferentialOperators 0 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (k := 0) (contMDiffSectionEquiv_mem_differentialOperators Φ)

variable (Φ) in
/-- The identification of the smooth sections of the copy carrying the metric induced by `Φ` with
those of `E` has order `0`. -/
theorem contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero :
    ((contMDiffSectionEquiv (V := V) 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (k := 0) (contMDiffSectionEquiv_symm_mem_differentialOperators Φ)

/-- The identification of the smooth sections of `E` with those of the copy carrying the metric
induced by `Φ` conjugates classical operators of order `m` to classical operators of order `m`. -/
theorem conj_contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators
    [FiniteDimensional ℂ V] {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).conj P ∈
      sectionClassicalPseudodifferentialOperators m :=
  conj_mem_sectionClassicalPseudodifferentialOperators hP _
    (contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero Φ)
    (contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero Φ)

end WithInducedMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {m : ℝ}

/-! ### Operators acting by bundle automorphisms -/

section BundleMap

variable {Φ : ∀ x, E x ≃L[ℂ] E x}
  {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
/-- If `G` has order `0`, then so has `G` read on the sections of the copy carrying the metric
induced by `Φ`. -/
private theorem symm_trans_mem_sectionClassicalPseudodifferentialOperators_zero
    (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators 0) :
    (((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0) := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators hG
    (contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero Φ)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
/-- If the inverse of `G` has order `0`, then so has the inverse of `G` read on the sections of
the copy carrying the metric induced by `Φ`. -/
private theorem symm_trans_symm_mem_sectionClassicalPseudodifferentialOperators_zero
    (hG' : (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0) :
    ((((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G).symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯) ∈
      sectionClassicalPseudodifferentialOperators 0) := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators
    (contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero Φ) hG'

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **The unitary of an induced metric on smooth sections.** If `G` acts on smooth sections by the
bundle automorphisms `Φ`, the unitary `L²(E, h(Φ ·, Φ ·), μ) ≃ L²(E, h, μ)` induced by `Φ` acts on
smooth sections as `G`, read on the sections of the copy carrying the metric induced by `Φ`. -/
private theorem withInducedMetricEquiv_toLp_eq_toLp_symm_trans
    [ContinuousFiberNorm V (WithInducedMetric Φ)]
    (hΦ : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V z.proj (Φ z.proj z.snd))
    (hΦ' : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V z.proj ((Φ z.proj).symm z.snd))
    (hGΦ : ∀ u x, G u x = Φ x (u x)) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯) :
    LpSection.withInducedMetricEquiv 2 μ hΦ hΦ' (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G
        u) := by
  have := LpSection.withInducedMetricEquiv_toLp 2 μ hΦ hΦ'
    ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm u)
    ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G u) fun x ↦ hGΦ _ x
  rwa [LinearEquiv.apply_symm_apply] at this

end BundleMap

/-! ### Continuity for a family of metrics -/

section Family

variable (hm : 0 < m) {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Φ : X → ∀ x, E x ≃L[ℂ] E x} [∀ y, ContinuousFiberNorm V (WithInducedMetric (Φ y))]
  (hΦ : ∀ y, Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V z.proj (Φ y z.proj z.snd))
  (hΦ' : ∀ y, Continuous fun z : TotalSpace V E ↦
    TotalSpace.mk' V z.proj ((Φ y z.proj).symm z.snd))
  {t' : ∀ y, ι → Trivialization V (π V (WithInducedMetric (Φ y)))}
  [∀ y i, MemTrivializationAtlas (t' y i)] {hρ' : ∀ y i, tsupport (ρ i) ⊆ (t' y i).baseSet}
  {G : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hGΦ : ∀ y u x, G y u x = Φ y x (u x))
  (hA : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ
    (t' y) ρ (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le))
  (h : ∀ y, (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ (hρ' y)
    b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le).HasCompactResolvent)
  (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
      (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
      hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
      (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y)) hm.le u,
      (u : LpSection ℂ V (WithInducedMetric (Φ y)) 2 μ)⟫_ℂ)
  (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
    (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

namespace IsSectionClassicalElliptic

include hΦ hΦ' hGΦ hA h hpos hker hP hPe in
/-- **Continuity of the powers on the Sobolev scale for a family of Hermitian metrics.** On a
compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0`, and `y ↦ Φ y` a family of bundle automorphisms of `E`, continuous
on the total space together with their inverses, acting on smooth sections as `G y`. Suppose that
the realization `A y` of `P y` in `L²(E, h(Φ y ·, Φ y ·), μ)`, for the metric induced by `Φ y` from
the Hermitian metric `h` of `E` (`TauCeti.WithInducedMetric`), is self-adjoint with compact
resolvent and strictly positive. Suppose that for every real `r` the extensions
`H^r(M; E) → H^{r - m}(M; E)` of the `P y`, and the extensions `H^r(M; E) → H^r(M; E)` of the
`G y`, depend continuously on `y` in the operator norm. Let `s ≥ 0` and `r` be real, and let
`L y : H^r(M; E) → H^{r + s m}(M; E)` extend the spectral power `A_y^{-s}` from smooth sections:
if `u` and `v` are smooth and `A_y^{-s} u = v`, then `L y u = v`. Then `L y` depends continuously
on `y` in the operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_withInducedMetric
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hcG : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r)
    (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞ v) =
          (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ (hρ' y) b
            hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
            hm.le).negPow (hA y) (h y) s
            (ContMDiffSection.toLp 2 μ (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞ u)) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L := by
  -- `Φ y` is a unitary `U y : L²(E, h_y) ≃ L²(E, h)`, acting on smooth sections as `G' y`, the
  -- operator `G y` read on the sections of the copy.
  set S := fun y ↦ contMDiffSectionEquiv (V := V) 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞
  set U := fun y ↦ LpSection.withInducedMetricEquiv (V' := V) (E' := E) 2 μ (hΦ y) (hΦ' y)
  set G' := fun y ↦ (S y).symm.trans (G y)
  have hG (y : X) := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯))
    (Φ := fun x ↦ (Φ y x : E x →ₗ[ℂ] E x)) (hGΦ y)
  have hG' (y : X) := symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (Φ := fun x ↦ (Φ y x : E x →ₗ[ℂ] E x)) (hGΦ y)
  have hU (y : X) := withInducedMetricEquiv_toLp_eq_toLp_symm_trans (μ := μ) (hΦ y) (hΦ' y) (hGΦ y)
  have hG'' (y : X) :=
    symm_trans_mem_sectionClassicalPseudodifferentialOperators_zero (Φ := Φ y) (hG y)
  have hG''' (y : X) :=
    symm_trans_symm_mem_sectionClassicalPseudodifferentialOperators_zero (Φ := Φ y) (hG' y)
  -- The operators `P' y` on the copy and their conjugates `Q y = G y P y (G y)⁻¹` on `E`.
  have hP' (y : X) := conj_contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators
    (Φ := Φ y) (hP y)
  have hQ (y : X) := conj_mem_sectionClassicalPseudodifferentialOperators (hP y) (G y) (hG y)
    (hG' y)
  have hPQ (y : X) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric (Φ y)⟯) :
      (G y).conj (P y) (G' y u) = G' y ((S y).conj (P y) u) := by
    simp only [G', LinearEquiv.conj_apply_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  -- The realizations `B y` of the `Q y` in `L²(E, h)` inherit the hypotheses on the `A y`.
  have hB (y : X) := isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq (U y) (G' y)
    (hG'' y) (hG''' y) (hU y) (hP' y) (hQ y) (hPQ y) (hA y)
    (hμ₂ := hμ) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (hφ := hψ) (hχφ := hρψ)
  have h' (y : X) := hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq
    (U y).toContinuousLinearEquiv (G' y) (hG'' y) (hG''' y) (hU y) (hP' y) (hQ y) (hPQ y) (h y)
    (hμ₂ := hμ) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (hφ := hψ) (hχφ := hρψ)
  have hpos' (y : X) := re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq (U y)
    (G' y) (hG'' y) (hG''' y) (hU y) (hP' y) (hQ y) (hPQ y) (hpos y)
    (hμ₂ := hμ) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (hφ := hψ) (hχφ := hρψ)
  have hker' (y : X) := ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq
    (U y).toContinuousLinearEquiv (G' y) (hG'' y) (hG''' y) (hU y) (hP' y) (hQ y) (hPQ y) (hker y)
    (hμ₂ := hμ) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (hφ := hψ) (hχφ := hρψ)
  -- An extension of `A_y^{-s}` extends `(G y)⁻¹ B_y^{-s} G y`, as `U y` carries the one power to
  -- the other.
  refine continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj hm hG hG' hB h'
    hpos' hker' hP hPe hc hcG s r L fun y u v huv ↦ hL y u v ((U y).injective ?_)
  have hcomm := congr($(comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq (U y) (G' y)
    (hG'' y) (hG''' y) (hU y) (hP' y) (hQ y) (hPQ y) (hA := hA y) (h := h y) (hB := hB y)
    (h' := h' y) s) (ContMDiffSection.toLp 2 μ (S y u)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [hcomm, hU, hU]
  simpa only [G', S, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using huv

end IsSectionClassicalElliptic

end Family

/-! ### Jointly smooth families of metrics -/

section Smooth

variable (hm : 0 < m) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Φ : X → ∀ x, E x ≃L[ℂ] E x} [∀ y, ContinuousFiberNorm V (WithInducedMetric (Φ y))]
  (hΦ : ∀ y, Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V z.proj (Φ y z.proj z.snd))
  (hΦ' : ∀ y, Continuous fun z : TotalSpace V E ↦
    TotalSpace.mk' V z.proj ((Φ y z.proj).symm z.snd))
  {t' : ∀ y, ι → Trivialization V (π V (WithInducedMetric (Φ y)))}
  [∀ y i, MemTrivializationAtlas (t' y i)] {hρ' : ∀ y i, tsupport (ρ i) ⊆ (t' y i).baseSet}
  {G : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hGΦ : ∀ y u x, G y u x = Φ y x (u x))
  (hA : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ
    (t' y) ρ (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le))
  (h : ∀ y, (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ (hρ' y)
    b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le).HasCompactResolvent)
  (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
      (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
      hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
      (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y)) hm.le u,
      (u : LpSection ℂ V (WithInducedMetric (Φ y)) 2 μ)⟫_ℂ)
  (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ
    (hρ' y) b hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
    hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

namespace IsSectionClassicalElliptic

include hΦ hΦ' hGΦ hA h hpos hker hP hPe in
/-- **Continuity of the powers on the Sobolev scale for a smooth family of Hermitian metrics.** On
a compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0`, indexed by a real normed space, and `y ↦ Φ y` a family of bundle
automorphisms of `E`, continuous on the total space together with their inverses, acting on
smooth sections as `G y`, and jointly smooth: for every smooth section `u`, the sections `Φ y u`
are jointly smooth in `y` and the point of `M`. Suppose that the realization `A y` of `P y` in
`L²(E, h(Φ y ·, Φ y ·), μ)`, for the metric induced by `Φ y` from the Hermitian metric `h` of `E`
(`TauCeti.WithInducedMetric`), is self-adjoint with compact resolvent and strictly positive.
Suppose that for every real `r` the extensions `H^r(M; E) → H^{r - m}(M; E)` of the `P y` depend
continuously on `y` in the operator norm. Let `s ≥ 0` and `r` be real, and let
`L y : H^r(M; E) → H^{r + s m}(M; E)` extend the spectral power `A_y^{-s}` from smooth sections:
if `u` and `v` are smooth and `A_y^{-s} u = v`, then `L y u = v`. Then `L y` depends continuously
on `y` in the operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_withInducedMetric_of_contMDiff
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hΦs : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
        fun q : X × M ↦ TotalSpace.mk' V q.2 (Φ q.1 q.2 (u q.2)))
    (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞ v) =
          (sectionChartSobolevRealization hμ he ψ (t' y) ρ (hρ' y) b hψ hρψ he ψ (t' y) ρ (hρ' y) b
            hψ hρψ ((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞).conj (P y))
            hm.le).negPow (hA y) (h y) s
            (ContMDiffSection.toLp 2 μ (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) (Φ y) ∞ u)) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L :=
  continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_withInducedMetric hm hΦ hΦ' hGΦ hA h
    hpos hker hP hPe hc
    (fun _ ↦ continuous_sectionChartSobolevExtension_of_map_smul
      (G := fun y ↦ (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯))
      (fun y ↦ ContMDiffSection.map_smul_of_apply_eq (Φ := fun x ↦ (Φ y x : E x →ₗ[ℂ] E x))
        (hGΦ y))
      (fun u ↦ by simpa only [LinearEquiv.coe_toLinearMap, hGΦ] using hΦs u) hψ hρψ le_rfl)
    s r L hL

end IsSectionClassicalElliptic

end Smooth

end TauCeti
