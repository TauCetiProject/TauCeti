/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily

/-!
# Powers of continuous families of conjugated elliptic operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms. Read the Sobolev spaces
`H^s(M; E)` through fixed chart and frame data whose chart cutoffs add up to `1`.

Let `y ↦ P y` be a family of elliptic classical pseudodifferential operators of order `m > 0` and
`y ↦ G y` a family of invertible operators on `Γ(E)` with `G y` and `(G y)⁻¹` classical of order
`0`, for instance smooth bundle automorphisms. Suppose that the realizations `B y` in `L²(E, μ)`,
with domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), of the conjugates
`G y P y (G y)⁻¹` are self-adjoint with compact resolvent and strictly positive. This file shows
that the conjugated spectral powers `(G y)⁻¹ B_y^{-s} G y` depend continuously on `y` on the Sobolev
scale, as soon as `P y` and `G y` do
(`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj` in the namespace
`TauCeti.IsSectionClassicalElliptic`); the `(G y)⁻¹` then do too
(`TauCeti.continuous_sectionChartSobolevExtension_symm`). The conjugates `G y P y (G y)⁻¹` are
elliptic (`TauCeti.IsSectionClassicalElliptic.conj`) and continuous in `y` on the Sobolev scale, so
their powers are continuous by the fixed-metric theorem
`TauCeti.IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`.

Everything here is stated for the fixed Hermitian metric of `E`. Conjugation by bundle
automorphisms `G` is how families of Hermitian metrics `h(G ·, G ·)` are to be reduced to a fixed
metric, but `L²` sections and realizations for a metric other than the instance one are not
formalized, so no statement here is about a varying metric. Families of densities are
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

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
variable (hψ hρψ) in
include hψ hρψ hG hG' in
/-- **Inverses along continuous families of invertible operators of order `0`.** Let `y ↦ G y` be
a family of invertible operators on `Γ(E)` with `G y` and `(G y)⁻¹` classical of order `0`. If for
a real `r` the extensions `H^r(M; E) → H^r(M; E)` of the `G y` depend continuously on `y` in the
operator norm, then so do those of the `(G y)⁻¹`: they are the inverses of the former in the Banach
algebra of bounded operators on `H^r(M; E)`, in which inversion is continuous. -/
theorem continuous_sectionChartSobolevExtension_symm {r : ℝ}
    (hcG : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((G y).symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r := by
  -- The extensions of `G y` and `(G y)⁻¹` are inverse to each other.
  have hu (y : X) : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r *
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b ((G y).symm :
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r =
      1 := by
    rw [ContinuousLinearMap.mul_def, sectionChartSobolevExtension_comp_of_mem (hG' y) (hG y) hψ
      hρψ hψ hρψ (by rw [sub_zero]) (by rw [sub_zero]), LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      sectionChartSobolevExtension_id_self]
  have hu' (y : X) : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b ((G y).symm :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r *
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r =
      1 := by
    rw [ContinuousLinearMap.mul_def, sectionChartSobolevExtension_comp_of_mem (hG y) (hG' y) hψ
      hρψ hψ hρψ (by rw [sub_zero]) (by rw [sub_zero]), LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
      sectionChartSobolevExtension_id_self]
  -- They form a continuous family of units, whose topology is that of their values.
  have hc : Continuous fun y ↦ (⟨_, _, hu y, hu' y⟩ :
      (sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r)ˣ) := by
    refine (Units.isOpenEmbedding_val (R := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r)).continuous_iff.2 ?_
    simpa only [Function.comp_def, Units.val_mk] using hcG
  simpa only [Function.comp_def, Units.inv_mk, Units.val_mk] using
    Units.continuous_coe_inv.comp hc

namespace IsSectionClassicalElliptic

include hG hG' hB h' hpos' hker' hP hPe in
/-- **Continuity of conjugated powers on the Sobolev scale.** On a compact manifold, let
`y ↦ P y` be a family of elliptic classical pseudodifferential operators `Γ(E) → Γ(E)` of order
`m > 0`, and `y ↦ G y` a family of invertible operators on `Γ(E)` with `G y` and `(G y)⁻¹`
classical of order `0`, for instance smooth bundle automorphisms. Suppose that the realizations
`B y` of the conjugates `G y P y (G y)⁻¹` in `L²(E, μ)` are self-adjoint with compact resolvent
and strictly positive. Suppose that for every real `r` the extensions
`H^r(M; E) → H^{r - m}(M; E)` of the `P y`, and the extensions `H^r(M; E) → H^r(M; E)` of the
`G y`, depend continuously on `y` in the operator norm; then so do those of the `(G y)⁻¹`. Let
`s ≥ 0` and `r` be real, and let `L y : H^r(M; E) → H^{r + s m}(M; E)` extend the conjugated power
`(G y)⁻¹ B_y^{-s} G y` from smooth sections: if `u` and `v` are smooth and
`B_y^{-s} (G y u) = G y v`, then `L y u = v`. Then `L y` depends continuously on `y` in the
operator norm. -/
theorem continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hcG : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G y : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) r r)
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
  have hQ (y : X) : (G y).conj (P y) ∈ sectionClassicalPseudodifferentialOperators m :=
    conj_mem_sectionClassicalPseudodifferentialOperators (hP y) (G y) (hG y) (hG' y)
  have hQe (y : X) : IsSectionClassicalElliptic m ((G y).conj (P y)) :=
    (hPe y).conj (hP y) (G y) (hG y) (hG' y)
  have hcG' (r : ℝ) := continuous_sectionChartSobolevExtension_symm hψ hρψ hG hG' (hcG r)
  -- The extensions of the `Q y` are continuous in `y`, and so are those of the powers `B_y^{-s}`.
  have hcQ (r : ℝ) : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      ((G y).conj (P y)) r (r - m) := by
    refine ((hcG (r - m)).clm_comp ((hc r).clm_comp (hcG' r))).congr fun y ↦ ?_
    rw [sectionChartSobolevExtension_comp_of_mem (hG' y) (hP y) hψ hρψ hψ hρψ (by rw [sub_zero])
        le_rfl,
      sectionChartSobolevExtension_comp_of_mem
        (comp_mem_sectionClassicalPseudodifferentialOperators (hP y) (hG' y)) (hG y) hψ hρψ hψ hρψ
        (by rw [add_zero]) (by rw [sub_zero]), LinearEquiv.conj_apply, LinearMap.comp_assoc]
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
