/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

/-!
# Transporting the realization of an operator along a unitary

Let `M` be a compact manifold modelled on `ℝⁿ`, and `E`, `F` smooth complex vector bundles over
`M` with Hermitian fibres. Read their Sobolev spaces `H^s(M; E)`, `H^s(M; F)` through chart and
frame data whose chart cutoffs add up to `1`. An operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` has a
realization in `L²(E, μ)` with domain `H^m(M; E)` for every finite measure `μ` with a smooth
positive density (`TauCeti.sectionChartSobolevRealization`), and when it is self-adjoint with
compact resolvent, spectral powers `A^{-s}` (`LinearPMap.negPow`).

This file compares the realizations of operators that correspond under a unitary
`U : L²(E, μ₁) ≃ L²(F, μ₂)` which acts on smooth sections as an invertible operator
`G : Γ(E) ≃ Γ(F)` with `G` and `G⁻¹` classical of order `0`: `U [u] = [G u]` for every smooth
section `u`. The conjugation identity and the transfer of compact resolvent and injectivity only
use that `U` is a bounded linear isomorphism. A **change of density** is of this form: for a unit
`g` of the ring of complex smooth functions, multiplication by `g` is a unitary
`L²(E, |g|² μ) ≃ L²(E, μ)` (`TauCeti.LpSection.smulWithDensityEquiv`), with `G u = g u`; this case
is worked out in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Density`. A
smooth bundle isomorphism `Φ : E ≃ F` that is a linear isometry on each fibre gives a unitary
`TauCeti.LpSection.compBundleMapEquiv`, and `u ↦ Φ ∘ u` is linear over the smooth functions, hence
of order `0` (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`).

If `P : Γ(E) → Γ(E)` and `Q : Γ(F) → Γ(F)` are classical of order `m ≥ 0` with `Q G = G P`, then:

* `U` conjugates the realization `A` of `P` in `L²(E, μ₁)` to the realization `B` of `Q` in
  `L²(F, μ₂)`, `U A U⁻¹ = B`, both with domain `H^m`
  (`TauCeti.sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq`, for any bounded linear
  isomorphism `U`). It follows from a general intertwining statement for bounded maps acting on
  smooth sections as an operator of order `0`
  (`TauCeti.intertwines_sectionChartSobolevRealization_of_apply_toLp_eq`).
* So `B` has compact resolvent and is injective when `A` is, for any bounded linear isomorphism
  `U` (`TauCeti.hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq` and
  `TauCeti.ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq`), and for a unitary `U`
  it is self-adjoint and nonnegative when `A` is
  (`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq` and
  `TauCeti.re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq`). For self-adjoint
  realizations with compact resolvent, `U` carries the Green powers of `A` to those of `B`, even
  with nontrivial kernel, giving `U A^{-s} = B^{-s} U`
  (`TauCeti.comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq`). On smooth sections,
  `A^{-s} u = v` gives `B^{-s} (G u) = G v`
  (`TauCeti.toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`). One statement
  collects the hypotheses of the theorems on spectral powers for `B`, obtained from those for `A`,
  with the converse, that `B^{-s} (G u) = G v` gives `A^{-s} u = v`
  (`exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_apply_toLp_eq` in
  `TauCeti`).
* On the Sobolev scale, the extension of `A^{-s}` to `H^r(M; E) → H^{r + s m}(M; E)` is the
  extension of `B^{-s}` conjugated by the extensions of `G` and `G⁻¹`
  (`comp_comp_sectionChartSobolevExtension_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
  in `TauCeti`).

The last point reduces the spectral powers of `P` on `E` to those of the conjugate operator
`Q = G P G⁻¹` on `F`, for the measure `μ₂`.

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
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ₁ μ₂ : Measure M} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ} {hm : 0 ≤ m}

/-! ### Operators of order `0` intertwine realizations -/

section Intertwines

variable (hμ₁ : HasSmoothPositiveDensity (CoordinateSpace n) μ₁)
  (hμ₂ : HasSmoothPositiveDensity (CoordinateSpace n) μ₂)
  {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Y : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ W F 2 μ₂}

include hψ hρψ in
/-- A bounded map `Y : L²(E, μ₁) → L²(F, μ₂)` acting on smooth sections as an operator `G` of
order `0` acts on the image of `H^s(M; E)`, `s ≥ 0`, as the extension `H^s(M; E) → H^s(M; F)` of
`G`. -/
private theorem comp_sectionChartSobolevToLpSection_eq
    (hG : G ∈ sectionClassicalPseudodifferentialOperators 0)
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (G u))
    {s : ℝ} (hs : 0 ≤ s) :
    Y ∘L sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hs =
      sectionChartSobolevToLpSection μ₂ he' φ t' χ hχ b' hμ₂ hφ hχφ hs ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' G s s := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hY,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hG hψ hρψ (sub_zero s).ge u,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace]

/-- **Operators of order `0` intertwine realizations.** Let `Y : L²(E, μ₁) → L²(F, μ₂)` be a
bounded map, between the `L²` spaces of two bundles for two measures with smooth positive
densities, acting on smooth sections as a classical pseudodifferential operator `G : Γ(E) → Γ(F)`
of order `0`. Let `P : Γ(E) → Γ(E)` and `Q : Γ(F) → Γ(F)` be classical pseudodifferential
operators of order `m ≥ 0` with `Q (G u) = G (P u)`. Then `Y` intertwines the realizations of `P`
in `L²(E, μ₁)` and of `Q` in `L²(F, μ₂)`, with domains `H^m(M; E)` and `H^m(M; F)`: it maps the
domain of the first into that of the second, and `Y (A x) = B (Y x)` there. -/
theorem intertwines_sectionChartSobolevRealization_of_apply_toLp_eq
    (hG : G ∈ sectionClassicalPseudodifferentialOperators 0)
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (G u))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hPQ : ∀ u, Q (G u) = G (P u)) :
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).Intertwines
      (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm)
      Y := by
  have hm' := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ hG hY hm (he := he) (ψ := ψ) (t := t)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (he' := he') (φ := φ) (t' := t') (hχ := hχ)
    (b' := b') (hφ := hφ) (hχφ := hχφ)
  have h0 := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ hG hY le_rfl (he := he) (ψ := ψ)
    (t := t) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (he' := he') (φ := φ) (t' := t')
    (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ)
  rw [sectionChartSobolevToLpSection_zero, sectionChartSobolevToLpSection_zero] at h0
  -- On `H^m(M; E)`, the extensions of `G P` and of `Q G` agree, since `G P = Q G`.
  have hcomm : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' G 0 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0 =
      sectionChartSobolevExtension he' φ t' χ hχ b' he' φ t' χ hχ b' Q m 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' G m m := by
    rw [sectionChartSobolevExtension_comp_of_mem hP hG hψ hρψ hψ hρψ (by linarith) (by linarith),
      sectionChartSobolevExtension_comp_of_mem hG hQ hψ hρψ hφ hχφ (by linarith) (by linarith),
      show G ∘ₗ P = Q ∘ₗ G from LinearMap.ext fun u ↦ (hPQ u).symm]
  have hmem (x : sectionChartSobolevSpace he ψ t ρ hρ b m) :
      Y (sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hm x) =
        sectionChartSobolevToLpSection μ₂ he' φ t' χ hχ b' hμ₂ hφ hχφ hm
          (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' G m m x) :=
    congr($hm' x)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [← hx, hmem]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ₂ he' φ t' χ
      hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm _
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [sectionChartSobolevRealization_apply hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hx,
      sectionChartSobolevRealization_apply hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm
        (x := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' G m m x)
        (by rw [← hmem, hx])]
    exact congr($h0 _).trans congr(sectionChartSobolevSpaceZeroEquivLpSection μ₂ he' φ t' χ hχ b'
      hμ₂ hφ hχφ ($hcomm x))

end Intertwines

/-! ### Conjugation by a bounded linear isomorphism -/

variable {hμ₁ : HasSmoothPositiveDensity (CoordinateSpace n) μ₁}
  {hμ₂ : HasSmoothPositiveDensity (CoordinateSpace n) μ₂}

section ContinuousLinearEquiv

variable (U : LpSection ℂ V E 2 μ₁ ≃L[ℂ] LpSection ℂ W F 2 μ₂)
  (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
  (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
    sectionClassicalPseudodifferentialOperators 0)
  (hG' : (G.symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
    sectionClassicalPseudodifferentialOperators 0)
  (hU : ∀ u, U (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (G u))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
  (hPQ : ∀ u, Q (G u) = G (P u))

include hG hG' hU hP hQ hPQ

/-- **Conjugation of realizations.** Let `U : L²(E, μ₁) ≃ L²(F, μ₂)` be a bounded linear
isomorphism, for instance a unitary, acting on smooth sections as an invertible operator
`G : Γ(E) ≃ Γ(F)`, with `G` and `G⁻¹` classical of order `0`. Let `P : Γ(E) → Γ(E)` and
`Q : Γ(F) → Γ(F)` be classical pseudodifferential operators of order `m ≥ 0` with
`Q (G u) = G (P u)`, that is `Q = G P G⁻¹`. Then `U` conjugates the realization `A` of `P` in
`L²(E, μ₁)` to the realization `B` of `Q` in `L²(F, μ₂)`: `U A U⁻¹ = B`. -/
theorem sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq :
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).conj
        (U : LpSection ℂ V E 2 μ₁ ≃ₗ[ℂ] LpSection ℂ W F 2 μ₂) =
      sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm := by
  refine (LinearPMap.conj_eq_iff_intertwines _).2
    ⟨intertwines_sectionChartSobolevRealization_of_apply_toLp_eq hμ₁ hμ₂ hG hU hP hQ hPQ,
      intertwines_sectionChartSobolevRealization_of_apply_toLp_eq hμ₂ hμ₁ hG' (fun v ↦ ?_) hQ hP
        fun v ↦ ?_⟩
  -- `U⁻¹` acts on smooth sections as `G⁻¹`.
  · have h : U.symm (ContMDiffSection.toLp 2 μ₂ v) = ContMDiffSection.toLp 2 μ₁ (G.symm v) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hU, LinearEquiv.apply_symm_apply]
    simpa using h
  -- `P (G⁻¹ v) = G⁻¹ (Q v)`, from `Q (G (G⁻¹ v)) = G (P (G⁻¹ v))`.
  · have h : P (G.symm v) = G.symm (Q v) := by
      rw [LinearEquiv.eq_symm_apply, ← hPQ, LinearEquiv.apply_symm_apply]
    simpa using h

/-- The realization of `Q = G P G⁻¹` in `L²(F, μ₂)` has compact resolvent when the realization of
`P` in `L²(E, μ₁)` has, for a bounded linear isomorphism `U` acting on smooth sections as `G`. -/
theorem hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq
    (h : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent) :
    (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
      hm).HasCompactResolvent :=
  Eq.subst (motive := LinearPMap.HasCompactResolvent)
    (sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq U G hG hG' hU hP hQ hPQ)
    ((LinearPMap.hasCompactResolvent_conj_iff U).2 h)

/-- The realization of `Q = G P G⁻¹` in `L²(F, μ₂)` is injective when the realization of `P` in
`L²(E, μ₁)` is, for a bounded linear isomorphism `U` acting on smooth sections as `G`. -/
theorem ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq
    (hker : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) :
    (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
      hm).ker = ⊥ :=
  Eq.subst (motive := fun B : LpSection ℂ W F 2 μ₂ →ₗ.[ℂ] LpSection ℂ W F 2 μ₂ ↦ B.ker = ⊥)
    (sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq U G hG hG' hU hP hQ hPQ)
    (LinearPMap.ker_conj_eq_bot_iff.2 hker)

end ContinuousLinearEquiv

/-! ### Transport of self-adjointness, positivity and the spectral powers along a unitary -/

variable (U : LpSection ℂ V E 2 μ₁ ≃ₗᵢ[ℂ] LpSection ℂ W F 2 μ₂)
  (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
  (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
    sectionClassicalPseudodifferentialOperators 0)
  (hG' : (G.symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
    sectionClassicalPseudodifferentialOperators 0)
  (hU : ∀ u, U (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (G u))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
  (hPQ : ∀ u, Q (G u) = G (P u))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
include hU in
/-- The unitary `U`, as a bounded linear isomorphism, still acts on smooth sections as `G`. -/
private theorem toContinuousLinearEquiv_apply_toLp (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    U.toContinuousLinearEquiv (ContMDiffSection.toLp 2 μ₁ u) =
      ContMDiffSection.toLp 2 μ₂ (G u) := by
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, hU]

include hG hG' hU hP hQ hPQ

/-- The realization of `Q = G P G⁻¹` in `L²(F, μ₂)` is self-adjoint when the realization of `P` in
`L²(E, μ₁)` is, for a unitary `U` acting on smooth sections as `G`. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)) :
    IsSelfAdjoint
      (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm) :=
  -- The chart data of the conjugation identity occur only in its statement, so they are read off
  -- the goal by substituting with an explicit motive rather than by rewriting.
  Eq.subst (motive := IsSelfAdjoint)
    (sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq U.toContinuousLinearEquiv G hG hG'
      (toContinuousLinearEquiv_apply_toLp U G hU) hP hQ hPQ) (hA.conj U)

/-- The realization of `Q = G P G⁻¹` in `L²(F, μ₂)` has nonnegative quadratic form when the
realization of `P` in `L²(E, μ₁)` has, for a unitary `U` acting on smooth sections as `G`. -/
theorem re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq
    (hpos : ∀ u : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain, 0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ
        hρ b hψ hρψ P hm) u, (u : LpSection ℂ V E 2 μ₁)⟫_ℂ)
    (u : (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
      hm).domain) :
    0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ
      hχφ Q hm) u, (u : LpSection ℂ W F 2 μ₂)⟫_ℂ :=
  Eq.subst (motive := fun B : LpSection ℂ W F 2 μ₂ →ₗ.[ℂ] LpSection ℂ W F 2 μ₂ ↦
      ∀ u : B.domain, 0 ≤ RCLike.re ⟪B u, (u : LpSection ℂ W F 2 μ₂)⟫_ℂ)
    (sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq U.toContinuousLinearEquiv G hG hG'
      (toContinuousLinearEquiv_apply_toLp U G hU) hP hQ hPQ)
    (LinearPMap.re_inner_conj_nonneg U hpos) u

variable {hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)}
  {h : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent}
  {hB : IsSelfAdjoint
    (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm)}
  {h' : (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
    hm).HasCompactResolvent}

/-- **The spectral powers under a unitary.** Let `U : L²(E, μ₁) ≃ L²(F, μ₂)` be a unitary acting on
smooth sections as an invertible operator `G : Γ(E) ≃ Γ(F)`, with `G` and `G⁻¹` classical of order
`0`, and let `P` and `Q = G P G⁻¹` be classical pseudodifferential operators of order `m ≥ 0`.
Suppose their realizations `A` in `L²(E, μ₁)` and `B` in `L²(F, μ₂)` are self-adjoint with compact
resolvent. The hypotheses on `B` follow from those on `A` by
`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq` and
`TauCeti.hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq`; they are arguments
of the statement because `B^{-s}` depends on them. Then `U` carries the spectral powers of `A` to
those of `B`: `U A^{-s} = B^{-s} U` for every real `s ≥ 0`. Unitary conjugation preserves
nonnegativity, so either both Green operators are nonnegative or both Green powers vanish by
convention. -/
theorem comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq (s : ℝ≥0) :
    (U.toContinuousLinearEquiv : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ W F 2 μ₂) ∘L
        (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h s =
      (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
          hm).negPow hB h' s ∘L
        (U.toContinuousLinearEquiv : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ W F 2 μ₂) := by
  refine (intertwines_sectionChartSobolevRealization_of_apply_toLp_eq hμ₁ hμ₂ hG
    (toContinuousLinearEquiv_apply_toLp U G hU) hP hQ hPQ).comp_negPow ?_ s
  rw [LinearPMap.greenOperator_nonneg_iff, LinearPMap.greenOperator_nonneg_iff]
  refine ⟨re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq U G hG hG' hU hP hQ hPQ,
    fun hpos ↦ ?_⟩
  exact Eq.subst (motive := fun A : LpSection ℂ V E 2 μ₁ →ₗ.[ℂ] LpSection ℂ V E 2 μ₁ ↦
      ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : LpSection ℂ V E 2 μ₁)⟫_ℂ)
    (LinearPMap.conj_eq_iff_eq_conj_symm.mp
      (sectionChartSobolevRealization_conj_eq_of_apply_toLp_eq U.toContinuousLinearEquiv G hG hG'
        (toContinuousLinearEquiv_apply_toLp U G hU) hP hQ hPQ)).symm
    (LinearPMap.re_inner_conj_nonneg U.symm hpos)

/-- **The spectral powers under a unitary, on smooth sections.** In the setting of
`TauCeti.comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq`, if smooth sections `u` and
`v` of `E` satisfy `A^{-s} u = v` in `L²(E, μ₁)`, then `B^{-s} (G u) = G v` in `L²(F, μ₂)`. -/
theorem toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow (s : ℝ≥0)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 μ₁ v =
      (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 μ₁ u)) :
    ContMDiffSection.toLp 2 μ₂ (G v) =
      (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
        hm).negPow hB h' s (ContMDiffSection.toLp 2 μ₂ (G u)) := by
  have := congr($(comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq U G hG hG' hU hP hQ
    hPQ (hA := hA) (h := h) (hB := hB) (h' := h') s) (ContMDiffSection.toLp 2 μ₁ u))
  simpa [← huv, hU] using this

/-- **Transport of the spectral hypotheses along a unitary.** In the setting of
`TauCeti.comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq`, suppose that the realization
`A` of `P` in `L²(E, μ₁)` is self-adjoint with compact resolvent, has nonnegative quadratic form and
is injective. Then so is the realization `B` of `Q = G P G⁻¹` in `L²(F, μ₂)`, and for smooth
sections `u` and `v` of `E`, `B^{-s} (G u) = G v` gives `A^{-s} u = v`, the converse of
`TauCeti.toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`. -/
theorem exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_apply_toLp_eq
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
    (h : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent)
    (hpos : ∀ u : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain, 0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ
        hρ b hψ hρψ P hm) u, (u : LpSection ℂ V E 2 μ₁)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
    let B := sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q hm
    ∃ (hB : IsSelfAdjoint B) (h' : B.HasCompactResolvent),
      (∀ u : B.domain, 0 ≤ RCLike.re ⟪B u, (u : LpSection ℂ W F 2 μ₂)⟫_ℂ) ∧ B.ker = ⊥ ∧
      ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ₂ (G v) =
            B.negPow hB h' s (ContMDiffSection.toLp 2 μ₂ (G u)) →
          ContMDiffSection.toLp 2 μ₁ v =
            (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
              hm).negPow hA h s (ContMDiffSection.toLp 2 μ₁ u) := by
  intro B
  have hU' := toContinuousLinearEquiv_apply_toLp U G hU
  have hB : IsSelfAdjoint B :=
    isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq U G hG hG' hU hP hQ hPQ hA
  have h' : B.HasCompactResolvent :=
    hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq U.toContinuousLinearEquiv G
      hG hG' hU' hP hQ hPQ h
  refine ⟨hB, h',
    re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq U G hG hG' hU hP hQ hPQ hpos,
    ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq U.toContinuousLinearEquiv G hG hG'
      hU' hP hQ hPQ hker, fun u v huv ↦ U.injective ?_⟩
  -- `U A^{-s} = B^{-s} U`, applied to `u`.
  have hcomm := congr($(comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq U G hG hG' hU
    hP hQ hPQ (hA := hA) (h := h) (hB := hB) (h' := h') s) (ContMDiffSection.toLp 2 μ₁ u))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [hcomm, hU, hU, huv]

/-- **The powers on the Sobolev scale under a unitary.** In the setting of
`TauCeti.comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq`, let
`L : H^r(M; F) → H^{r + s m}(M; F)` extend the power `B^{-s}` of the realization of `Q = G P G⁻¹`
in `L²(F, μ₂)` from smooth sections. Then the conjugate of `L` by the extensions of `G` and `G⁻¹`
extends the power `A^{-s}` of the realization of `P` in `L²(E, μ₁)`: if smooth sections `u` and `v`
satisfy `A^{-s} u = v`, then `G⁻¹ L (G u) = v`. Such extensions `L` exist and are unique when `Q`
is moreover elliptic, `m > 0`, and `B` is nonnegative and injective
(`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the
namespace `TauCeti.IsSectionClassicalElliptic`, applied to `Q` and the measure `μ₂`). -/
theorem comp_comp_sectionChartSobolevExtension_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (s : ℝ≥0) (r : ℝ)
    (L : sectionChartSobolevSpace he' φ t' χ hχ b' r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r + s * m))
    (hL : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ContMDiffSection.toLp 2 μ₂ v =
          (sectionChartSobolevRealization hμ₂ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ Q
            hm).negPow hB h' s (ContMDiffSection.toLp 2 μ₂ u) →
        L (toSectionChartSobolevSpace he' φ t' χ hχ b' r u) =
          toSectionChartSobolevSpace he' φ t' χ hχ b' (r + s * m) v)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 μ₁ v =
      (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 μ₁ u)) :
    (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b
        (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (r + s * m) (r + s * m) ∘L
      L ∘L sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) r r)
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hG hψ hρψ (sub_zero r).ge u,
    LinearEquiv.coe_toLinearMap,
    hL _ _ (toLp_apply_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow U G hG hG' hU hP
      hQ hPQ s huv),
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hG' hφ hχφ
      (sub_zero (r + s * m)).ge, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

end TauCeti
