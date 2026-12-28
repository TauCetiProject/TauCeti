/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Density
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Multiplication

/-!
# Powers of continuous families of elliptic operators for varying densities

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms. Read the Sobolev spaces `H^s(M; E)`
through fixed chart and frame data whose chart cutoffs add up to `1`.

Let `y ↦ P y : Γ(E) → Γ(E)` be a family of elliptic classical pseudodifferential operators of
order `m > 0`, indexed by a topological space, and let `ν y = |g y|² μ` be a family of densities
given by units `g y` of the ring of complex smooth functions. Suppose that the realization `A y`
of `P y` in `L²(E, ν y)`, with domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is
self-adjoint with compact resolvent and strictly positive. This is the situation of a family of
operators each formally self-adjoint for its own density. For every real `s ≥ 0` and `r`, the
spectral power `A_y^{-s}` (`LinearPMap.negPow`) extends from smooth sections to an isomorphism
`H^r(M; E) ≃ H^{r + s m}(M; E)`.

The spaces `L²(E, ν y)` vary with `y`, but the Sobolev spaces `H^r(M; E)` do not, so the extensions
of the powers to the Sobolev scale can be compared across `y`. This file shows that they depend
continuously on `y` in the operator norm, as soon as the extensions of the `P y` and of the
multiplications by `g y` and `(g y)⁻¹` do
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_eq_withDensity` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The multiplications are continuous when `g` is jointly
smooth in the parameter, taken in a real normed space, and the point of `M`
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_contMDiff`, same namespace).
When `ν y = w y μ` for positive functions `w y` jointly smooth in the parameter and the point, such
as the Riemannian volumes of a smooth family of metrics, the existence of the isomorphisms and the
continuity of the isomorphisms and of their inverses, which extend `A_y^s`, are combined in
`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_eq_withDensity`.
The fixed-density case `g = 1` is
`TauCeti.IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`.

## The argument

Multiplication by `g y` is a unitary `L²(E, ν y) ≃ L²(E, μ)` conjugating `A y` to the realization
`B y` in `L²(E, μ)` of the conjugate operator `Q y = g y P y (g y)⁻¹`
(`TauCeti.sectionChartSobolevRealization_conj_smulWithDensityEquiv`). So `B y` is again
self-adjoint with compact resolvent and strictly positive, and `Q y` is elliptic with the principal
symbol of `P y` (`TauCeti.isSectionClassicalElliptic_smul_comp_smul_inv_iff`). The extension of
`Q y` to `H^r(M; E) → H^{r - m}(M; E)` is the composite of the extensions of the multiplications
and of `P y` (`TauCeti.sectionChartSobolevExtension_smul_comp_smul_id`), hence continuous in `y`,
and the reference density `μ` is fixed, so the extensions `L' y` of the powers `B_y^{-s}` are
continuous in `y`. Finally the extension of `A_y^{-s}` is
`(g y)⁻¹ L' y (g y)`
(`comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in
`TauCeti`), a composite of three families continuous in `y`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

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

/-! ### Continuity for a family of densities -/

section Family

variable (hμ) (hm : 0 < m) {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ν : X → Measure M} [∀ y, IsFiniteMeasure (ν y)]
  {hν : ∀ y, HasSmoothPositiveDensity (CoordinateSpace n) (ν y)}
  {g : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ}
  (hgν : ∀ y, ν y = μ.withDensity fun x ↦
    ENNReal.ofReal (‖(g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))
  (hA : ∀ y, IsSelfAdjoint
    (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le))
  (h : ∀ y, (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).HasCompactResolvent)
  (hpos : ∀ y (u : (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ (P y) hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le u, (u : LpSection ℂ V E 2 (ν y))⟫_ℂ)
  (hker : ∀ y, (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (P y) hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

namespace IsSectionClassicalElliptic

include hμ hgν hA h hpos hker hP hPe in
/-- **Continuity of the powers on the Sobolev scale for a family of densities.** On a compact
manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0` and `ν y = |g y|² μ` a family of densities, for units `g y` of the
ring of complex smooth functions, such that the realization `A y` of `P y` in `L²(E, ν y)` is
self-adjoint with compact resolvent and strictly positive. Suppose that for every real `r` the
extensions `H^r(M; E) → H^{r - m}(M; E)` of the `P y`, and the extensions
`H^r(M; E) → H^r(M; E)` of the multiplications by `g y` and by `(g y)⁻¹`, depend continuously on
`y` in the operator norm. Let `s ≥ 0` and `r` be real, and let
`L y : H^r(M; E) → H^{r + s m}(M; E)` extend the spectral power `A_y^{-s}` from smooth sections:
if `u` and `v` are smooth and `A_y^{-s} u = v`, then `L y u = v`. Then `L y` depends continuously
on `y` in the operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_eq_withDensity
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hg : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) r r)
    (hg' : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((((g y)⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) r r)
    (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 (ν y) v =
          (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 (ν y) u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L := by
  -- The conjugate operators `Q y = g y P y (g y)⁻¹`, whose realizations in `L²(E, μ)` are
  -- unitarily equivalent to the `A y`.
  set Q := fun y ↦ (g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) •
    (P y ∘ₗ ((((g y)⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id))
  have hQ (y : X) : Q y ∈ sectionClassicalPseudodifferentialOperators m :=
    smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators (hP y) _) _
  have hQe (y : X) : IsSectionClassicalElliptic m (Q y) :=
    (isSectionClassicalElliptic_smul_comp_smul_inv_iff (hP y) (g y)).2 (hPe y)
  have hPQ (y : X) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      Q y ((g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u) =
        (g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • P y u := by
    simp only [Q, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, smul_smul,
      Units.inv_mul, one_smul]
  -- The realizations `B y` of the `Q y` in `L²(E, μ)` inherit the hypotheses on the `A y`.
  have hB (y : X) := isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity (hμ := hμ)
    (g y) (hgν y) (hP y) (hQ y) (hPQ y) (hA y)
  have h' (y : X) := hasCompactResolvent_sectionChartSobolevRealization_of_eq_withDensity
    (hμ := hμ) (g y) (hgν y) (hP y) (hQ y) (hPQ y) (h y)
  have hpos' (y : X) := re_inner_sectionChartSobolevRealization_nonneg_of_eq_withDensity
    (hμ := hμ) (g y) (hgν y) (hP y) (hQ y) (hPQ y) (hpos y)
  have hker' (y : X) := ker_sectionChartSobolevRealization_eq_bot_of_eq_withDensity
    (hμ := hμ) (g y) (hgν y) (hP y) (hQ y) (hPQ y) (hker y)
  -- The extensions of the `Q y` are continuous in `y`, and so are those of the powers `B_y^{-s}`.
  have hcQ (r : ℝ) : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (Q y) r (r - m) := by
    refine ((hg (r - m)).clm_comp ((hc r).clm_comp (hg' r))).congr fun y ↦ ?_
    exact (sectionChartSobolevExtension_smul_comp_smul_id (hP y) hψ hρψ hψ hρψ _ _ r).symm
  choose L' hL' using fun y ↦
    (hQe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm (hB y)
      (h' y) (hpos' y) (hker' y) (hQ y) s r
  have hL'c := continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm hB h' hpos' hker'
    hQ hQe hcQ s r (fun y ↦ (L' y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) fun y ↦ hL' y
  -- `L y` is `(g y)⁻¹ L' y (g y)`, as both extend `A_y^{-s}` from smooth sections.
  refine (((hg' (r + s * m)).clm_comp hL'c).clm_comp (hg r)).congr fun y ↦
    LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) s u
  rw [hL y u v hv]
  exact comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (g y) (hgν y) (hP y) (hQ y) (hPQ y) s r _ (fun u v huv ↦ hL' y u v huv) hv

end IsSectionClassicalElliptic

end Family

/-! ### Jointly smooth families of densities -/

section Smooth

variable (hμ) (hm : 0 < m) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ν : X → Measure M} [∀ y, IsFiniteMeasure (ν y)]
  {hν : ∀ y, HasSmoothPositiveDensity (CoordinateSpace n) (ν y)}
  {g : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ}
  (hgν : ∀ y, ν y = μ.withDensity fun x ↦
    ENNReal.ofReal (‖(g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))
  (hA : ∀ y, IsSelfAdjoint
    (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le))
  (h : ∀ y, (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).HasCompactResolvent)
  (hpos : ∀ y (u : (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ (P y) hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le u, (u : LpSection ℂ V E 2 (ν y))⟫_ℂ)
  (hker : ∀ y, (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (P y) hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

namespace IsSectionClassicalElliptic

include hμ hgν hA h hpos hker hP hPe in
/-- **Continuity of the powers on the Sobolev scale for a smooth family of densities.** On a
compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0`, indexed by a real normed space, and `ν y = |g y|² μ` a family of
densities, for units `g y` of the ring of complex smooth functions jointly smooth in `y` and the
point of `M`, such that the realization `A y` of `P y` in `L²(E, ν y)` is self-adjoint with
compact resolvent and strictly positive. Suppose that for every real `r` the extensions
`H^r(M; E) → H^{r - m}(M; E)` of the `P y` depend continuously on `y` in the operator norm. Let
`s ≥ 0` and `r` be real, and let `L y : H^r(M; E) → H^{r + s m}(M; E)` extend the spectral power
`A_y^{-s}` from smooth sections: if `u` and `v` are smooth and `A_y^{-s} u = v`, then
`L y u = v`. Then `L y` depends continuously on `y` in the operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_contMDiff
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hg : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : X × M ↦ (g q.1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) q.2)
    (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 (ν y) v =
          (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 (ν y) u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L := by
  -- The inverses `(g y)⁻¹` are the pointwise inverses, so they are jointly smooth as well.
  have hmul (q : X × M) : (g q.1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) q.2 *
      (((g q.1)⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) q.2 = 1 :=
    congr($((g q.1).mul_inv) q.2)
  have hg' : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : X × M ↦ (((g q.1)⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) q.2 := fun q ↦ by
    simp_rw [fun q ↦ eq_inv_of_mul_eq_one_right (hmul q)]
    exact (contDiffAt_inv ℝ (left_ne_zero_of_mul_eq_one (hmul q))).contMDiffAt.comp q (hg q)
  exact continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_eq_withDensity hμ hm hgν
    hA h hpos hker hP hPe hc
    (fun r ↦ continuous_sectionChartSobolevExtension_smul_id hg hψ hρψ le_rfl)
    (fun r ↦ continuous_sectionChartSobolevExtension_smul_id hg' hψ hρψ le_rfl) s r L hL

include hμ hA h hpos hker hP hPe in
/-- **The powers of a family of elliptic operators for a smooth family of densities, on the Sobolev
scale.** On a compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential
operators `Γ(E) → Γ(E)` of order `m > 0`, indexed by a real normed space, and `ν y = w y μ` a family
of densities, for positive functions `w y` jointly smooth in `y` and the point of `M`, such that the
realization `A y` of `P y` in `L²(E, ν y)` is self-adjoint with compact resolvent and strictly
positive. Suppose that for every real `r` the extensions `H^r(M; E) → H^{r - m}(M; E)` of the `P y`
depend continuously on `y` in the operator norm. For all real `s ≥ 0` and `r` there are isomorphisms
`L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers `A_y^{-s}` from smooth
sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹` depend continuously on `y`
in the operator norm. -/
theorem exists_continuous_negPow_posPow_of_eq_withDensity {w : X → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : X × M ↦ w q.1 q.2)
    (hw₀ : ∀ y x, 0 < w y x) (hwν : ∀ y, ν y = μ.withDensity fun x ↦ ENNReal.ofReal (w y x))
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) (s : ℝ≥0) (r : ℝ) :
    ∃ L : X → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 (ν y) v =
            (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
              hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 (ν y) u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).posPow (hA y) (h y) s
            ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y) (hP y)
              (hker y) s u⟩ = ContMDiffSection.toLp 2 (ν y) v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  -- The units `√(w y)` and their inverses are jointly smooth, since `w` is positive.
  have hsqrt : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : X × M ↦ ((√(w q.1 q.2) : ℝ) : ℂ) := fun q ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (Real.contDiffAt_sqrt (hw₀ q.1 q.2).ne')).comp_contMDiffAt
        (f := fun q : X × M ↦ w q.1 q.2) (hw q)
  have hsqrt₀ (y : X) (x : M) : ((√(w y x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hw₀ y x)).ne'
  have hslice (y : X) : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞
      fun x : M ↦ ((√(w y x) : ℝ) : ℂ) := hsqrt.comp (contMDiff_const.prodMk contMDiff_id)
  let g (y : X) : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ :=
    { val := ⟨fun x ↦ ((√(w y x) : ℝ) : ℂ), hslice y⟩
      inv := ⟨fun x ↦ ((√(w y x) : ℝ) : ℂ)⁻¹, fun x ↦
        (contDiffAt_inv ℝ (hsqrt₀ y x)).contMDiffAt.comp x (hslice y x)⟩
      val_inv := ContMDiffMap.ext fun x ↦ mul_inv_cancel₀ (hsqrt₀ y x)
      inv_val := ContMDiffMap.ext fun x ↦ inv_mul_cancel₀ (hsqrt₀ y x) }
  have hgν (y : X) : ν y = μ.withDensity fun x ↦ ENNReal.ofReal
      (‖(g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2) := by
    rw [hwν y]
    congr with x
    have hgx : (g y : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x = ((√(w y x) : ℝ) : ℂ) := rfl
    rw [hgx, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw₀ y x).le]
  choose L hL _ using fun y ↦
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y) (h y) (hpos y) (hker y) (hP y) s r
  have hLc := continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow_of_contMDiff hμ hm hgν
    hA h hpos hker hP hPe hc hsqrt s r (fun y ↦ (L y).toContinuousLinearMap) fun y ↦ (hL y).1
  exact ⟨L, fun y ↦ (hL y).1, fun y ↦ (hL y).2, hLc,
    (hLc.clm_inverse fun y ↦ ContinuousLinearMap.isInvertible_equiv).congr fun y ↦
      ContinuousLinearMap.inverse_equiv _⟩

end IsSectionClassicalElliptic

end Smooth

end TauCeti
