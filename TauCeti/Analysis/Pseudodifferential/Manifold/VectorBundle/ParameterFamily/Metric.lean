/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily

/-!
# Powers of continuous families of elliptic operators for varying Hermitian metrics

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products `h` with continuous norms. Read the Sobolev spaces
`H^s(M; E)` through fixed chart and frame data whose chart cutoffs add up to `1`; they do not
depend on the Hermitian metric.

Other Hermitian metrics on `E` are written `h_G(u, v) = h(G u, G v)` for smooth bundle
automorphisms `G` of `E`; every Hermitian metric has this form, with `G` the positive square root
of the endomorphism representing it relative to `h`. Then `G` is a unitary from `L²(E, h_G)` onto
`L²(E, h)`, which conjugates the realization in `L²(E, h_G)` with domain `H^m(M; E)` of an operator
`P : Γ(E) → Γ(E)` of order `m` to the realization `B` in `L²(E, h)` of `G P G⁻¹`
(`TauCeti.sectionChartSobolevRealization`). So `P` is self-adjoint with compact resolvent,
strictly positive and with kernel `0` for `h_G` exactly when `B` is, and its spectral powers for
`h_G` are `G⁻¹ B^{-s} G`. These do not depend on the metric in which `P` is positive
(`TauCeti.toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`). The fibre
metric of `E` is fixed as an instance, so the statements below are phrased through `B`, the
realization for `h` of the conjugate operator, rather than through the space `L²(E, h_G)`.

Let `y ↦ P y` be a family of elliptic classical pseudodifferential operators of order `m > 0` and
`y ↦ G y` a family of invertible operators with `G y` and `(G y)⁻¹` classical of order `0`, for
instance smooth bundle automorphisms, such that each `P y` is strictly positive and self-adjoint
for the metric `h_{G y}`. This file shows that the spectral powers of `P y` for `h_{G y}` depend
continuously on `y` on the Sobolev scale, as soon as `P y`, `G y` and `(G y)⁻¹` do
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The conjugates `G y P y (G y)⁻¹` are elliptic
(`TauCeti.IsSectionClassicalElliptic.conj`) and continuous in `y` on the Sobolev scale, so their
powers for the fixed metric `h` are continuous by the fixed-metric theorem
`TauCeti.IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`.
Families of densities are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Density`.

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

variable (hm : 0 < m) {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {G : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hG : ∀ y, (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0)
  (hG' : ∀ y, ((G y).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0)
  (hB : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
    hψ hρψ ((G y).conj (P y)) hm.le))
  (h' : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    ((G y).conj (P y)) hm.le).HasCompactResolvent)
  (hpos' : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      ((G y).conj (P y)) hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      ((G y).conj (P y)) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker' : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    ((G y).conj (P y)) hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

namespace IsSectionClassicalElliptic

include hG hG' hB h' hpos' hker' hP hPe in
/-- **Continuity of the powers on the Sobolev scale for a family of Hermitian metrics.** On a
compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0`, and `y ↦ G y` a family of invertible operators on `Γ(E)` with
`G y` and `(G y)⁻¹` classical of order `0`, for instance smooth bundle automorphisms defining the
Hermitian metrics `h(G y ·, G y ·)`. Suppose that the realizations `B y` of the conjugates
`G y P y (G y)⁻¹` in `L²(E, μ)` are self-adjoint with compact resolvent and strictly positive; for
bundle automorphisms this says that `P y` is so for the metric `h(G y ·, G y ·)`. Suppose that for
every real `r` the extensions `H^r(M; E) → H^{r - m}(M; E)` of the `P y`, and the extensions
`H^r(M; E) → H^r(M; E)` of the `G y` and of the `(G y)⁻¹`, depend continuously on `y` in the
operator norm. Let `s ≥ 0` and `r` be real, and let `L y : H^r(M; E) → H^{r + s m}(M; E)` extend
the spectral power `(G y)⁻¹ B_y^{-s} G y` of `P y` from smooth sections: if `u` and `v` are smooth
and `B_y^{-s} (G y u) = G y v`, then `L y u = v`. Then `L y` depends continuously on `y` in the
operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hcG : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r)
    (hcG' : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((G y).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r)
    (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ (G y v) =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            ((G y).conj (P y)) hm.le).negPow (hB y) (h' y) s (ContMDiffSection.toLp 2 μ (G y u)) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L := by
  -- The conjugates `Q y = G y P y (G y)⁻¹` are elliptic classical operators of order `m`.
  have hQ (y : X) : (G y).conj (P y) ∈ sectionClassicalPseudodifferentialOperators m := by
    have h := comp_mem_sectionClassicalPseudodifferentialOperators
      (comp_mem_sectionClassicalPseudodifferentialOperators (hG y) (hP y)) (hG' y)
    rwa [zero_add, add_zero] at h
  have hQe (y : X) : IsSectionClassicalElliptic m ((G y).conj (P y)) :=
    (hPe y).conj (hP y) (G y) (hG y) (hG' y)
  -- The extensions of the `Q y` are continuous in `y`, and so are those of the powers `B_y^{-s}`.
  have hcQ (r : ℝ) : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((G y).conj (P y)) r (r - m) := by
    refine ((hcG (r - m)).clm_comp ((hc r).clm_comp (hcG' r))).congr fun y ↦ ?_
    rw [sectionChartSobolevExtension_comp_of_mem (hG' y) (hP y) hψ hρψ hψ hρψ (by rw [sub_zero])
        le_rfl,
      sectionChartSobolevExtension_comp_of_mem
        (comp_mem_sectionClassicalPseudodifferentialOperators (hP y) (hG' y)) (hG y) hψ hρψ hψ hρψ
        (by rw [add_zero]) (by rw [sub_zero])]
    rfl
  choose L' hL' using fun y ↦
    (hQe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm (hB y)
      (h' y) (hpos' y) (hker' y) (hQ y) s r
  have hL'c := continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm hB h' hpos' hker'
    hQ hQe hcQ s r (fun y ↦ (L' y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) fun y ↦ hL' y
  -- `L y` is `(G y)⁻¹ L' y (G y)`, as both extend the power of `P y` from smooth sections.
  refine (((hcG' (r + s * m)).clm_comp hL'c).clm_comp (hcG r)).congr fun y ↦
    LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨w, hw⟩ := (hQe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hB y)
    (h' y) (hQ y) s (G y u)
  rw [hL y u ((G y).symm w) (by rwa [LinearEquiv.apply_symm_apply]),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (hG y) hψ hρψ (by rw [sub_zero]),
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_coe, hL' y _ _ hw,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (hG' y) hψ hρψ
      (by rw [sub_zero]),
    LinearEquiv.coe_toLinearMap]

end IsSectionClassicalElliptic

end TauCeti
