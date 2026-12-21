/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection

/-!
# Finite-rank approximations by smooth sections on a compact manifold

Let `E` and `F` be Hermitian bundles over a compact manifold `M` and `μ` a finite measure with a
smooth positive density. For finitely many smooth sections `cⱼ` of `E`, the finite-rank operator
`K v = ∑ⱼ ⟪[cⱼ], [v]⟫_{L²} cⱼ` has order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`). This file
shows that such operators approximate

* the identity from `H^r(M; E)` to `H⁰(M; E)`, for every `r > 0`: for every `ε > 0` there is such a
  `K` with `‖v - K v‖_{H⁰} ≤ ε ‖v‖_{H^r}`
  (`TauCeti.exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le`);
* every classical pseudodifferential operator `S : Γ(E) → Γ(F)` of negative order, composed on the
  right, on `H⁰ = L²`: for every `ε > 0` there is such a `P` with
  `‖S u - S (P u)‖_{H⁰} ≤ ε ‖u‖_{H⁰}`
  (`TauCeti.exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le`).

Both come from compactness: of the inclusion `H^r ⊆ H⁰ = L²` (the Rellich theorem
`TauCeti.isCompactOperator_sectionChartSobolevInclusion`), and of `S` on `L²`
(`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), together with the density of the
classes of smooth sections in `L²`. A compact operator into a Hilbert space is almost fixed by the
orthogonal projection onto the span of finitely many vectors of a dense subspace
(`IsCompactOperator.exists_orthonormal_norm_sub_sum_inner_smul_le`), and almost unchanged by
first applying it (`IsCompactOperator.exists_orthonormal_norm_sub_apply_sum_inner_smul_le`).

These are the factorwise approximations behind the approximation of the amplifications `S ⊗ 1` and
`1 ⊗ S` of operators of negative order on a product `M × N` by operators of order `-∞`, in the
operator norm from `H¹(M × N)` to `L²(M × N)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (approximation of operators by finite-rank operators built from smooth sections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions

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
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}

/-- **The identity is approximated from `H^r` by finite-rank operators with smooth kernels.** On a
compact manifold, read the sections of a Hermitian bundle `E` with chart data whose cutoffs add up
to `1`, and let `μ` be a finite measure with a smooth positive density. For every order `r > 0` and
every `ε > 0` there are finitely many smooth sections `cⱼ` of `E` such that the operator
`K v = ∑ⱼ ⟪[cⱼ], [v]⟫_{L²} cⱼ`, of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`),
satisfies

`‖v - K v‖_{H⁰} ≤ ε ‖v‖_{H^r}`

for every smooth section `v`. -/
theorem exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∀ v, ‖sectionChartReading he ψ t ρ hρ b 0
          (v - ∑ j, ⟪ContMDiffSection.toLp 2 μ (c j), ContMDiffSection.toLp 2 μ v⟫_ℂ • c j)‖ ≤
        ε * ‖sectionChartReading he ψ t ρ hρ b r v‖ := by
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_zero_le_norm_toLp he ψ t ρ hρ b hμ
  -- The inclusion `H^r ⊆ H⁰ = L²` is compact.
  set Φ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  set J := (Φ : _ →L[ℂ] LpSection ℂ V E 2 μ) ∘L sectionChartSobolevInclusion he ψ t ρ hρ b hr.le
  have hJ : IsCompactOperator J :=
    (isCompactOperator_sectionChartSobolevInclusion he ψ t ρ hρ b hr).clm_comp _
  have hJv (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      J (toSectionChartSobolevSpace he ψ t ρ hρ b r v) = ContMDiffSection.toLp 2 μ v := by
    simp [J, Φ, LinearMap.rangeClosureMap_toRangeClosure]
  obtain ⟨k, f, -, hfD, hJf⟩ := hJ.exists_orthonormal_norm_sub_sum_inner_smul_le
    (D := LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
      2 μ))
    (by rw [LinearMap.coe_range]; exact ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
    (ε := ε / (|C| + 1)) (by positivity)
  choose c hc using hfD
  refine ⟨k, c, fun v ↦ ?_⟩
  have hv := hJf (toSectionChartSobolevSpace he ψ t ρ hρ b r v)
  rw [hJv, LinearMap.norm_toRangeClosure] at hv
  calc _ ≤ C * ‖ContMDiffSection.toLp 2 μ
          (v - ∑ j, ⟪ContMDiffSection.toLp 2 μ (c j), ContMDiffSection.toLp 2 μ v⟫_ℂ • c j)‖ :=
        hC _
    _ ≤ (|C| + 1) * (ε / (|C| + 1) * ‖sectionChartReading he ψ t ρ hρ b r v‖) := by
        refine mul_le_mul (by linarith [le_abs_self C]) ?_ (norm_nonneg _) (by positivity)
        simpa [hc, map_sub, map_sum, map_smul] using hv
    _ = ε * ‖sectionChartReading he ψ t ρ hρ b r v‖ := by field_simp

/-- **Operators of negative order are approximated on `L²` by finite-rank operators with smooth
kernels.** On a compact manifold, let `S : Γ(E) → Γ(F)` be a classical pseudodifferential operator
of order `m < 0` between Hermitian bundles and `μ` a finite measure with a smooth positive density.
Read the sections of `E` with chart data whose cutoffs add up to `1` and those of `F` with any
chart data. For every `ε > 0` there are finitely many smooth sections `aᵢ` of `E` such that the
operator `P u = ∑ᵢ ⟪[aᵢ], [u]⟫_{L²} aᵢ`, of order `-∞`, satisfies

`‖S (u - P u)‖_{H⁰} ≤ ε ‖u‖_{H⁰}`

for every smooth section `u`, so that `S` is within `ε` of the operator `S P` of order `-∞`. -/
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
