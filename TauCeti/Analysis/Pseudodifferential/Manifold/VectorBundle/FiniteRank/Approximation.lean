/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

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
order `-∞` amplified to a product of manifolds, which in general is not of negative order. The
order `-∞` approximants are then what lets such terms be added to classical pseudodifferential
operators while staying close in operator norm, as in the approximation of the external product
`D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators by classical operators on the product, where the
bounded terms `S ⊗ 1` and `Γ ⊗ S'` coming from the smoothing remainders of the factors are replaced
by finite-rank truncations.

## The argument

Rellich's theorem makes `ι` compact (`TauCeti.isCompactOperator_sectionChartSobolevToLpSection`),
and a uniformly bounded family of operators converging strongly to `0` converges in operator norm
after composition with a compact operator
(`ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator`). The orthogonal projections onto the
spans of the classes of finite sets of smooth sections converge strongly to the identity
(`Submodule.starProjection_tendsto_self`), since these classes are dense
(`ContMDiffSection.denseRange_toLp`). This gives a finite-dimensional space `U` of classes of smooth
sections with `‖Π_U ι - ι‖ < ε`, so `B Π_U ι` lies within `‖B‖ ε` of `B ι`. For an orthonormal basis
`[u₁], …, [u_N]` of `U`, `B Π_U ι x = ∑ₖ ⟪[uₖ], ι x⟫ B [uₖ]`. Choosing smooth sections `wₖ`
close to `B [uₖ]` in `H^q(M; F)`, where smooth sections are dense, the finite-rank operator
`Q s = ∑ₖ (∫ ⟪uₖ, s⟫ dμ) • wₖ` has order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`),
and its extension `x ↦ ∑ₖ ⟪[uₖ], ι x⟫ [wₖ]` is close to `B Π_U ι`.

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_comp_lt`:
  for `r > 0`, `B ∘ ι` is within any `δ > 0` of the extension of an operator of order `-∞`.

## Operators of negative order are approximated on `L²` by finite-rank operators

Let `E` and `F` be Hermitian bundles over a compact manifold `M` and `μ` a finite measure with a
smooth positive density. This part shows that every classical pseudodifferential operator
`S : Γ(E) → Γ(F)` of negative order is approximated on `H⁰ = L²` by its composition with a
finite-rank operator `P u = ∑ᵢ ⟪[aᵢ], [u]⟫_{L²} aᵢ` built from finitely many smooth sections `aᵢ`
of `E`: for every `ε > 0` there is such a `P` with

`‖S u - S (P u)‖_{H⁰} ≤ ε ‖u‖_{H⁰}`

(`TauCeti.exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le`). When the Hermitian
metric of `E` is smooth (`IsContMDiffRiemannianBundle`), such a `P` has order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`).

This comes from the compactness of `S` on `L²`
(`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), together with the density of the
classes of smooth sections in `L²`: a compact operator between Hilbert spaces is almost unchanged
by first applying the orthogonal projection onto the span of finitely many vectors of a dense
subspace (`IsCompactOperator.exists_orthonormal_norm_sub_apply_sum_inner_smul_le`). The inclusion
`H^r ⊆ H⁰`, `r > 0`, is approximated in the same way, on the other side
(`TauCeti.exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le`).

These are the factorwise approximations behind the approximation of the amplifications `S ⊗ 1` and
`1 ⊗ S` of operators of negative order on a product `M × N` by operators of order `-∞`, in the
operator norm from `H¹(M × N)` to `L²(M × N)`.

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
  classical
  set ι₀ := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr.le
  set ε := δ / (2 * (‖B‖ + 1)) with hε_def
  have hε : 0 < ε := div_pos hδ (by positivity)
  let Uₛ (s : Finset Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : Submodule ℂ (LpSection ℂ V E 2 μ) :=
    Submodule.span ℂ (s.image (ContMDiffSection.toLp 2 μ) : Set (LpSection ℂ V E 2 μ))
  -- The spans `Uₛ s` of classes of finite sets of smooth sections increase to a dense subspace,
  -- so their projections converge strongly to the identity.
  have hmono : Monotone Uₛ := fun s s' h ↦
    Submodule.span_mono (Finset.coe_subset.2 (Finset.image_subset_image h))
  have htop : ⊤ ≤ (⨆ s, Uₛ s).topologicalClosure := by
    refine (Submodule.dense_iff_topologicalClosure_eq_top.1 ((ContMDiffSection.denseRange_toLp
      (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ ENNReal.ofNat_ne_top).mono ?_)).ge
    rintro _ ⟨u, rfl⟩
    exact Submodule.mem_iSup_of_mem {u} (Submodule.subset_span (by simp))
  have hlim (f : LpSection ℂ V E 2 μ) :
      Filter.Tendsto (fun s ↦ ((Uₛ s).starProjection - 1) f) Filter.atTop (nhds 0) := by
    simpa using (Submodule.starProjection_tendsto_self Uₛ hmono f htop).sub_const f
  -- By Rellich's theorem, `(Π_U - 1) ι` tends to `0` in norm, so some `U = Uₛ s` makes it `< ε`.
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1
    (ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator (C := 2)
      (fun s ↦ (norm_sub_le _ _).trans ((add_le_add (Uₛ s).starProjection_norm_le
        ContinuousLinearMap.norm_id_le).trans_eq one_add_one_eq_two)) hlim ι₀
      (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ hr)) ε hε).exists
  set U := Uₛ s
  have hU (f : LpSection ℂ V E 2 μ) (hf : f ∈ U) :
      ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f :=
    (Submodule.span_le (p := LinearMap.range (ContMDiffSection.toLp 2 μ))).2
      (by rw [Finset.coe_image, Set.image_subset_iff]; exact fun u _ ↦ LinearMap.mem_range_self _ u)
      hf
  obtain ⟨Q, hQ, hQU⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_starProjection_le (t := t)
      (hρ := hρ) (b := b) hμ hE hψ hρψ hr.le B U hU (half_pos hδ)
  refine ⟨Q, hQ, ?_⟩
  -- `‖B Π_U ι - B ι‖ ≤ ‖B‖ ‖(Π_U - 1) ι‖ ≤ ‖B‖ ε < δ / 2`.
  have hle : ‖B ∘L U.starProjection ∘L ι₀ - B ∘L ι₀‖ ≤ ‖B‖ * ε := by
    have : B ∘L U.starProjection ∘L ι₀ - B ∘L ι₀ = B ∘L ((U.starProjection - 1) ∘L ι₀) := by
      ext; simp
    rw [this]
    rw [dist_zero_right] at hs
    exact (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hs.le (norm_nonneg _))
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

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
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
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : ι → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ V)

/-- **Operators of negative order are approximated on `L²` by finite-rank operators built from
smooth sections.** On a compact manifold, let `S : Γ(E) → Γ(F)` be a classical pseudodifferential
operator of order `m < 0` between Hermitian bundles and `μ` a finite measure with a smooth positive
density. Read the sections of `E` with chart data whose cutoffs add up to `1` and those of `F` with
any chart data. For every `ε > 0` there are finitely many smooth sections `aᵢ` of `E` such that the
operator `P u = ∑ᵢ ⟪[aᵢ], [u]⟫_{L²} aᵢ` satisfies

`‖S (u - P u)‖_{H⁰} ≤ ε ‖u‖_{H⁰}`

for every smooth section `u`, so that `S` is within `ε` on `L²` of the finite-rank operator
`S P u = ∑ᵢ ⟪[aᵢ], [u]⟫_{L²} S aᵢ`. When the Hermitian metric of `E` is smooth, `P` has order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`). -/
theorem exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {m : ℝ} (hm : m < 0)
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m) {ι' κ' : Type*} [Fintype ι']
    [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ι' → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis κ' ℂ W) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (a : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∀ u, ‖sectionChartReading he' φ t' χ hχ b' 0
          (S (u - ∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ • a i))‖ ≤
        ε * ‖sectionChartReading he ψ t ρ hρ b 0 u‖ := by
  -- Chart data of `F` whose cutoffs add up to `1`, to read `S` on `L²`.
  obtain ⟨_, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  set b₁ := Module.finBasis ℂ W
  obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_zero_le_norm_toLp he' φ t' χ hχ b' hμ
  obtain ⟨C₂, hC₂⟩ := exists_norm_toLp_le_norm_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ
  -- `S` acts on `L²` as the compact operator `K = Φ₁ ∘ S ∘ Φ⁻¹`.
  set Φ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  set Φ₁ := sectionChartSobolevSpaceZeroEquivLpSection μ
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c₁ i)) ψ₁ (fun i ↦ trivializationAt W F (c₁ i)) ρ₁
    hρ₁ b₁ hμ hψ₁ hρψ₁
  set K := (Φ₁ : _ →L[ℂ] LpSection ℂ W F 2 μ) ∘L sectionChartSobolevExtension he ψ t ρ hρ b
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c₁ i)) ψ₁ (fun i ↦ trivializationAt W F (c₁ i)) ρ₁
    hρ₁ b₁ S 0 0 ∘L (Φ.symm : LpSection ℂ V E 2 μ →L[ℂ] _)
  have hK : IsCompactOperator K :=
    ((isCompactOperator_sectionChartSobolevExtension_of_mem hS hψ hρψ (by linarith)).comp_clm
      _).clm_comp _
  have hKu (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      K (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (S u) := by
    simp [K, Φ, Φ₁, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hS hψ hρψ
      (by linarith : (0 : ℝ) ≤ 0 - m)]
  obtain ⟨k, f, -, hfD, hKf⟩ := hK.exists_orthonormal_norm_sub_apply_sum_inner_smul_le
    (D := LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
      2 μ))
    (by rw [LinearMap.coe_range]; exact ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
    (ε := ε / ((|C₁| + 1) * (|C₂| + 1))) (by positivity)
  choose a ha using hfD
  refine ⟨k, a, fun u ↦ ?_⟩
  have hu := hKf (ContMDiffSection.toLp 2 μ u)
  simp only [← ha, ← map_smul, ← map_sum, ← map_sub, hKu] at hu
  calc _ ≤ C₁ * ‖ContMDiffSection.toLp 2 μ
          (S (u - ∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ • a i))‖ :=
        hC₁ _
    _ ≤ (|C₁| + 1) * (ε / ((|C₁| + 1) * (|C₂| + 1)) * ‖ContMDiffSection.toLp 2 μ u‖) := by
        refine mul_le_mul (by linarith [le_abs_self C₁]) ?_ (norm_nonneg _) (by positivity)
        simpa [map_sub, map_sum, map_smul] using hu
    _ ≤ (|C₁| + 1) * (ε / ((|C₁| + 1) * (|C₂| + 1)) *
          ((|C₂| + 1) * ‖sectionChartReading he ψ t ρ hρ b 0 u‖)) := by
        gcongr
        exact (hC₂ u).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂])
          (norm_nonneg _))
    _ = ε * ‖sectionChartReading he ψ t ρ hρ b 0 u‖ := by field_simp

end TauCeti
