/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# Operators of order `-∞` approximate operators through `L²` from positive Sobolev order

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with a smooth Hermitian metric, and `F` a
smooth complex vector bundle with normed fibres. Read the sections of `E` and `F` in Sobolev spaces
of chart and frame data, those of `E` with cutoffs adding up to `1`
(`TauCeti.sectionChartSobolevSpace`). This file shows that for every bounded operator
`B : L²(E, μ) → H^q(M; F)` and every `r > 0` the composite

`B ∘ ι : H^r(M; E) → H^q(M; F)`,

with `ι : H^r(M; E) ⊆ L²(E, μ)` the inclusion (`TauCeti.sectionChartSobolevToLpSection`), is a limit
in operator norm of the extensions to these Sobolev spaces of operators of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt`).

For instance `B` can be the extension to `L²` of an operator of order `0`, such as an operator of
order `-∞` amplified to a product of manifolds, which is not itself of negative order. The order
`-∞` approximants are then what lets such terms be added to classical pseudodifferential operators
while staying close in operator norm, as in the approximation of the external product
`D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators by classical operators on the product, where the
bounded terms `S ⊗ 1` and `Γ ⊗ S'` coming from the smoothing remainders of the factors are replaced
by finite-rank truncations.

## The argument

Rellich's theorem makes `ι` compact (`TauCeti.isCompactOperator_sectionChartSobolevToLpSection`),
so the image of the unit ball of `H^r(M; E)` is relatively compact in `L²(E, μ)`. On a compact set,
the orthogonal projections onto the spans of finite subsets of a set with dense span approximate
the identity uniformly
(`TauCeti.exists_finset_subset_forall_norm_sub_starProjection_span_lt`). Applied to the classes
of smooth sections, which are dense (`ContMDiffSection.denseRange_toLp`), this gives a
finite-dimensional space `U` of classes of smooth sections with `‖ι x - Π_U ι x‖ ≤ ε` for
`‖x‖ ≤ 1`, so `B Π_U ι` lies within `‖B‖ ε` of `B ι`. For an orthonormal basis
`[u₁], …, [u_N]` of `U`, `B Π_U ι x = ∑ₖ ⟪[uₖ], ι x⟫ B [uₖ]`. Choosing smooth sections `wₖ`
close to `B [uₖ]` in `H^q(M; F)`, where smooth sections are dense, the finite-rank operator
`Q s = ∑ₖ (∫ ⟪uₖ, s⟫ dμ) • wₖ` has order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`),
and its extension `x ↦ ∑ₖ ⟪[uₖ], ι x⟫ [wₖ]` is close to `B Π_U ι`.

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt`:
  for `r > 0`, `B ∘ ι` is within any `δ > 0` of the extension of an operator of order `-∞`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (approximation of the bounded terms of the external product by finite-rank operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}

/-- **Finite-rank truncations through smooth sections are close to operators of order `-∞`.** Let
`U` be a finite-dimensional subspace of `L²(E, μ)` consisting of classes of smooth sections, and
`B : L²(E, μ) → H^q(M; F)` a bounded operator. Then `B Π_U ι : H^r(M; E) → H^q(M; F)`, for the
inclusion `ι : H^r(M; E) → L²(E, μ)`, lies within any `η > 0` of the extension of an operator of
order `-∞`: with `[u₁], …, [u_N]` an orthonormal basis of `U`, it is
`x ↦ ∑ₖ ⟪[uₖ], ι x⟫ B [uₖ]`, and the operator `s ↦ ∑ₖ (∫ ⟪uₖ, s⟫ dμ) • wₖ` with `wₖ` smooth and
close to `B [uₖ]` in `H^q(M; F)` has order `-∞`. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_starProjection_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (B : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q)
    (U : Submodule ℂ (LpSection ℂ V E 2 μ)) [FiniteDimensional ℂ U]
    (hU : ∀ f ∈ U, ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r q -
          B ∘L U.starProjection ∘L sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr‖ ≤
          η := by
  set ι₀ := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr
  -- An orthonormal basis `[u k]` of `U`, and smooth sections `w k` within `c` of `B [u k]`.
  let OB := stdOrthonormalBasis ℂ U
  choose u hu using fun k ↦ hU _ (OB k).property
  set c := η / ((Fintype.card (Fin (Module.finrank ℂ U)) + 1) * (‖ι₀‖ + 1)) with hc_def
  have hc : 0 < c := div_pos hη (by positivity)
  choose w hw using fun k ↦
    (denseRange_toSectionChartSobolevSpace he' φ t' χ hχ b' q).exists_dist_lt (B (OB k)) hc
  -- The finite-rank operator `s ↦ ∑ₖ (∫ ⟪uₖ, s⟫ dμ) • wₖ`, of order `-∞`.
  let Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    ∑ k, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 μ (u k))).comp
      (ContMDiffSection.toLp 2 μ)).smulRight (w k)
  have hQ : Q ∈ sectionSmoothingPseudodifferentialOperators :=
    mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul
      (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) hE
      (fun k _ ↦ (u k).isClosed_tsupport.isCompact) (fun k _ ↦ (w k).isClosed_tsupport.isCompact)
      (S := Finset.univ) fun σ ↦ by simp [Q, ContMDiffSection.inner_toLp]
  refine ⟨Q, hQ, ?_⟩
  -- Both operators are sums over `k` of `x ↦ ⟪[u k], ι x⟫ v` with `v = [w k]` and `v = B [u k]`.
  have hext : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r q =
      ∑ k, ((innerSL ℂ (OB k : LpSection ℂ V E 2 μ)).comp ι₀).smulRight
        (toSectionChartSobolevSpace he' φ t' χ hχ b' q (w k)) := by
    refine DFunLike.coe_injective (ext_toSectionChartSobolevSpace (map_continuous _)
      (map_continuous _) fun σ ↦ ?_)
    rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (r - q) hQ) hψ hρψ (by linarith)]
    simp [ι₀, Q, hu]
  have hB : B ∘L U.starProjection ∘L ι₀ =
      ∑ k, ((innerSL ℂ (OB k : LpSection ℂ V E 2 μ)).comp ι₀).smulRight (B (OB k)) := by
    ext x
    simp [OB.starProjection_eq_sum_rankOne]
  rw [hext, hB, ← Finset.sum_sub_distrib]
  -- Each difference has norm at most `‖ι‖ c`, and there are at most `card + 1` of them.
  refine (norm_sum_le (E := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
    sectionChartSobolevSpace he' φ t' χ hχ b' q) _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ (?_ : _ ≤ ‖ι₀‖ * c)).trans ?_
  · have hsub (L : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] ℂ)
        (y y' : sectionChartSobolevSpace he' φ t' χ hχ b' q) :
        L.smulRight y - L.smulRight y' = L.smulRight (y - y') := by
      ext; simp [smul_sub]
    have hOB : ‖(OB k : LpSection ℂ V E 2 μ)‖ = 1 :=
      (Submodule.norm_coe (OB k)).trans (OB.orthonormal.1 k)
    have hk : ‖(innerSL ℂ (OB k : LpSection ℂ V E 2 μ)).comp ι₀‖ ≤ ‖ι₀‖ :=
      ((innerSL ℂ (OB k : LpSection ℂ V E 2 μ)).opNorm_comp_le ι₀).trans
        (by rw [innerSL_apply_norm, hOB, one_mul])
    rw [hsub, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul hk (by rw [← dist_eq_norm, dist_comm]; exact (hw k).le) (norm_nonneg _)
      ι₀.opNorm_nonneg
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ ((Fintype.card (Fin (Module.finrank ℂ U)) : ℝ) + 1) * ((‖ι₀‖ + 1) * c) := by
          gcongr <;> linarith
      _ = η := by rw [hc_def]; field_simp

/-- **Operators through `L²` are norm limits of operators of order `-∞` from positive Sobolev
order.** On a compact manifold, let `μ` be a finite measure with a smooth positive density, let the
Hermitian metric of `E` be smooth, and read the sections of `E` in the Sobolev spaces of chart and
frame data whose cutoffs add up to `1`. Then for every bounded operator `B : L²(E, μ) → H^q(M; F)`,
every `r > 0` and every `δ > 0` there is an operator `Q : Γ(E) → Γ(F)` of order `-∞` whose
extension `H^r(M; E) → H^q(M; F)` lies within `δ` of `B ∘ ι` in operator norm, where
`ι : H^r(M; E) → L²(E, μ)` is the inclusion. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {r q : ℝ} (hr : 0 < r)
    (B : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r q -
          B ∘L sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr.le‖ < δ := by
  set ι₀ := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr.le
  -- A finite set of classes of smooth sections whose span `U` approximates the image of the unit
  -- ball within `ε`, by Rellich's theorem.
  set ε := δ / (2 * (‖B‖ + 1)) with hε_def
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hdense : Dense (Submodule.span ℂ (Set.range (ContMDiffSection.toLp 2 μ :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] LpSection ℂ V E 2 μ)) :
        Set (LpSection ℂ V E 2 μ)) :=
    (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).mono Submodule.subset_span
  obtain ⟨s, hsS, hs⟩ := exists_finset_subset_forall_norm_sub_starProjection_span_lt hdense
    ((isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hr
      ).isCompact_closure_image_closedBall 1) hε
  set U := Submodule.span ℂ (s : Set (LpSection ℂ V E 2 μ))
  have hU (f : LpSection ℂ V E 2 μ) (hf : f ∈ U) :
      ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f :=
    (Submodule.span_le (p := LinearMap.range (ContMDiffSection.toLp 2 μ))).2 hsS hf
  obtain ⟨Q, hQ, hQU⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_starProjection_le (t := t)
      (hρ := hρ) (b := b) hμ hE hψ hρψ hr.le B U hU (half_pos hδ)
  refine ⟨Q, hQ, ?_⟩
  -- On the unit sphere, `‖B Π_U ι x - B ι x‖ ≤ ‖B‖ ‖ι x - Π_U ι x‖ ≤ ‖B‖ ε < δ / 2`.
  have hle : ‖B ∘L U.starProjection ∘L ι₀ - B ∘L ι₀‖ ≤ ‖B‖ * ε := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx ↦ ?_
    have hx' : (B ∘L U.starProjection ∘L ι₀ - B ∘L ι₀) x = B (U.starProjection (ι₀ x) - ι₀ x) := by
      simp
    rw [hx', map_sub, norm_sub_rev, ← map_sub]
    refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs _ ?_).le (norm_nonneg _))
    exact subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx.le))
  have hBε : ‖B‖ * ε < δ / 2 := by
    rw [hε_def, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg B]
  calc _ = ‖(sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r q -
          B ∘L U.starProjection ∘L ι₀) + (B ∘L U.starProjection ∘L ι₀ - B ∘L ι₀)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ δ / 2 + ‖B‖ * ε := (norm_add_le (E := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' q) _ _).trans (add_le_add hQU hle)
    _ < δ := by linarith

end TauCeti
