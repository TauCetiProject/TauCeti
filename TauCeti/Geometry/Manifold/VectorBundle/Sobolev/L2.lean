/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection
import TauCeti.Geometry.Manifold.Sobolev.L2
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# The Sobolev space `H⁰(M; E)` of a compact manifold is `L²(M; E)`

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with
finite-dimensional model fibre `V`, whose fibres carry Hermitian inner products with continuous
norms (`TauCeti.ContinuousFiberNorm`). The Sobolev space `H^s(M; E)`
(`TauCeti.sectionChartSobolevSpace`) of charts `eᵢ` with cutoffs `ψᵢ`, trivializations `tᵢ`,
functions `ρᵢ` supported in their base sets and a basis `(b_k)` of `V` is the completion of the
smooth sections in the norm `(∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{H^s})^{1/2}`. Let `μ` be a
finite measure on `M` with a smooth positive density (`TauCeti.HasSmoothPositiveDensity`), such as
a Riemannian volume. This file shows that at order `s = 0` the chart norm and the norm of
`L²(E, μ)` (`TauCeti.LpSection`), `‖u‖² = ∫ ‖u x‖² dμ`, are equivalent on smooth sections:

`c ‖u‖_{L²(E, μ)} ≤ (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{L²})^{1/2} ≤ C ‖u‖_{L²(E, μ)}`

(`TauCeti.exists_norm_sectionChartReading_zero_le_norm_toLp` and
`TauCeti.exists_norm_toLp_le_norm_sectionChartReading_zero`), the lower bound for chart data whose
cutoffs read on `M` add up to `1` and with `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. Since the smooth sections
are dense in both spaces (`ContMDiffSection.denseRange_toLp`), the identity of smooth sections
extends to an isomorphism of Banach spaces `H⁰(M; E) ≃ L²(E, μ)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). It is not an isometry: the chart norm
depends on the chart data, while the `L²` norm depends on `μ` and on the fibre metric. This is the
bundle version of `TauCeti.chartSobolevSpaceZeroEquivLp`, for functions.

The `L²` inner product `∫ ⟪u x, v x⟫ dμ` is the one in which formal adjoints of operators between
sections are taken, so this isomorphism lets pseudodifferential operators between bundles, which
act on the spaces `H^s(M; E)` (`TauCeti.sectionChartSobolevExtension`), be read as operators in
`L²(E, μ)`. For `s ≥ 0` the space `H^s(M; E)` is a subspace of `L²(E, μ)`
(`TauCeti.sectionChartSobolevToLpSection`, injective by
`TauCeti.sectionChartSobolevToLpSection_injective`), and the smooth sections are exactly the
elements of `L²(E, μ)` lying in all of them
(`TauCeti.exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection`). If `Q` is a
formal adjoint of `P` for `μ` and the fibre metrics, then any extensions of `P` and `Q` to the
Sobolev scale are adjoint for the `L²` inner product
(`TauCeti.inner_sectionChartSobolevToLpSection_eq_of_forall_integral_inner_eq`).

## The argument

The bounds reduce to the scalar chart estimates of `TauCeti.chartSobolevSpaceZeroEquivLp`, applied
to the frame coefficients `fᵢₖ = ρᵢ b_k*(tᵢ u)`, which are smooth functions on `M`. Over the
compact support of `ρᵢ`, inside the base set of `tᵢ`, the fibre norms and the norm of `V` are
uniformly comparable (`Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`).
For the upper bound, `|fᵢₖ(x)| ≤ D ‖u x‖`, so the `L²(μ)` norm of `fᵢₖ`, which controls that of its
reading `ψᵢ · (fᵢₖ ∘ eᵢ⁻¹)` (`TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`), is at most
`D ‖u‖_{L²(E, μ)}`. For the lower bound, `u = ∑ᵢ Ψᵢ u` with `Ψᵢ = ψᵢ ∘ eᵢ`. Where `Ψᵢ ≠ 0`,
`ρᵢ = 1` and `u x = tᵢ⁻¹ (∑ₖ b_k*(tᵢ u x) b_k)`, so `‖Ψᵢ(x) u x‖ ≤ D ∑ₖ |Ψᵢ(x) fᵢₖ(x)|`, and the
`L²(μ)` norm of `Ψᵢ fᵢₖ` is controlled by that of the reading of `fᵢₖ`
(`TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`).

## Main results

* `TauCeti.exists_norm_sectionChartReading_zero_le_norm_toLp`: the chart norm of order `0` is
  bounded by the `L²(E, μ)` norm.
* `TauCeti.exists_norm_toLp_le_norm_sectionChartReading_zero`: for a chart partition, the
  `L²(E, μ)` norm is bounded by the chart norm of order `0`.
* `TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`: the isomorphism `H⁰(M; E) ≃ L²(E, μ)`
  extending the identity of smooth sections
  (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace`).
* `TauCeti.sectionChartSobolevToLpSection`: the injection `H^s(M; E) → L²(E, μ)` for `s ≥ 0`.
* `TauCeti.exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection`: the sections of
  `L²` lying in every `H^s(M; E)` are the smooth ones.
* `TauCeti.isCompactOperator_sectionChartSobolevToLpSection`: for `s > 0` it is compact.
* `TauCeti.exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le`: for `r > 0`, the
  inclusion `H^r ⊆ H⁰` is approximated by finite-rank operators `v ↦ ∑ⱼ ⟪[cⱼ], [v]⟫ cⱼ` built from
  smooth sections.
* `TauCeti.inner_sectionChartSobolevToLpSection_eq_of_forall_integral_inner_eq`: extensions of
  formally adjoint operators between bundles are adjoint in `L²`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity; `H⁰` is `L²`).
-/

public section

noncomputable section

open Bundle Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal NNReal
  InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

section Normed

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]

/-- Where a smooth function `Ψ` does not vanish, let `ρ = 1`. Then `Ψ u`, for a section `u`, is
bounded by a constant times the sum of the norms of `Ψ` times the cut-off frame coefficients
`ρ b_k*(t u)` in a basis `(b_k)`, since `Ψ u = ∑ₖ Ψ ρ b_k*(t u) · ρ t⁻¹ b_k`
(`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`). -/
private theorem exists_norm_smul_apply_le_sum (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (hρc : HasCompactSupport ρ) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℂ V) (Ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hΨ : ∀ x, Ψ x ≠ 0 → ρ x = 1) :
    ∃ D : ℝ≥0, ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M),
      ‖Ψ x • u x‖ ≤
        D * ∑ k, ‖(Ψ x : ℂ) * t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u x‖ := by
  obtain ⟨C, _, hC⟩ := t.exists_norm_symm_le_and_norm_le_of_isCompact ℂ hρc hρ
  refine ⟨C * ∑ k, ‖b k‖₊, fun u x ↦ ?_⟩
  by_cases hx : Ψ x = 0
  · rw [hx, zero_smul, norm_zero]
    positivity
  have hρx := hΨ x hx
  have hxρ : x ∈ tsupport ρ := subset_tsupport _ (by simp [Function.mem_support, hρx])
  have hu := congrArg (· x) (t.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection ρ hρ Ψ hΨ b u)
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffSection.coe_sum,
    Finset.sum_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.ofReal_apply, Trivialization.cutoffFrameSection_apply, hρx, one_smul] at hu
  rw [← Complex.coe_smul, hu, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hC x hxρ (b k)).1.trans ?_) (norm_nonneg _)
  push_cast
  gcongr
  exact Finset.single_le_sum (f := fun j ↦ ‖b j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)

/-! ### Comparison of the norms on a compact manifold -/

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- **The chart norm of order `0` is bounded by the `L²(E, μ)` norm.** For a measure `μ` with a
smooth positive density, charts `eᵢ` with cutoffs `ψᵢ`, trivializations `tᵢ` and a basis
`(b_k)` of the model fibre, there is a constant `C` such that every smooth section `u` of `E`
satisfies

`(∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{L²})^{1/2} ≤ C ‖u‖_{L²(E, μ)}`. -/
theorem exists_norm_sectionChartReading_zero_le_norm_toLp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖sectionChartReading he ψ t ρ hρ b 0 u‖ ≤ C * ‖ContMDiffSection.toLp 2 μ u‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_cutoffPushforwardSchwartz_le hμ (he i) (ψ i) 2
  choose D hD using fun ik : ι × κ ↦ (t ik.1).exists_eLpNorm_cutoffFrameCoeff_le (ρ ik.1)
    (hρ ik.1) (HasCompactSupport.of_compactSpace _) (b.coord ik.2).toContinuousLinearMap 2 μ
  refine ⟨∑ ik : ι × κ, (C ik.1 * D ik : ℝ), fun u ↦ ?_⟩
  have hu : eLpNorm (fun x ↦ ‖u x‖) 2 μ ≠ ⊤ :=
    (ContMDiffSection.memLp_norm_of_mem_compactlySupported (I := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (s := u) (by simp)).eLpNorm_ne_top
  rw [ContMDiffSection.norm_toLp, Finset.sum_mul]
  refine (PiLp.norm_le_sum_norm _).trans (Finset.sum_le_sum fun ik _ ↦ ?_)
  set f := (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u
  rw [sectionChartReading_apply, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero]
  calc _ ≤ ((C ik.1 : ℝ≥0∞) * D ik * eLpNorm (fun x ↦ ‖u x‖) 2 μ).toReal :=
        ENNReal.toReal_mono (by finiteness)
          ((hC ik.1 f).trans (by rw [mul_assoc]; gcongr; exact hD ik u))
    _ = _ := by simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- **The `L²(E, μ)` norm is bounded by the chart norm of order `0`.** For a measure `μ` with a
smooth positive density, cutoffs `ψᵢ` in charts `eᵢ` whose readings on `M` add up to `1`,
trivializations `tᵢ` and functions `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`, and a basis `(b_k)` of
the model fibre, there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖u‖_{L²(E, μ)} ≤ C (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{L²})^{1/2}`. -/
theorem exists_norm_toLp_le_norm_sectionChartReading_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖ContMDiffSection.toLp 2 μ u‖ ≤ C * ‖sectionChartReading he ψ t ρ hρ b 0 u‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le hμ (he i) (ψ i) 2
  set Ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := fun i ↦ (e i).cutoffPullback (he i) (ψ i) 1
  choose D hD using fun i ↦ exists_norm_smul_apply_le_sum (t i) (ρ i) (hρ i)
    (HasCompactSupport.of_compactSpace _) b (Ψ i) fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ :=
        (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 (subset_tsupport _ hx)
      exact hρψ i y hy
  refine ⟨∑ ik : ι × κ, (D ik.1 * C ik.1 : ℝ), fun u ↦ ?_⟩
  set f : ι × κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u
  set h : ι × κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (Ψ ik.1)) (f ik)
  -- `u = ∑ᵢ Ψᵢ u`, and each piece is controlled by the frame coefficients.
  have hpt (x : M) : ‖u x‖ ≤ ∑ ik : ι × κ, (D ik.1 : ℝ) * ‖h ik x‖ := by
    calc ‖u x‖ = ‖∑ i, Ψ i x • u x‖ := by rw [← Finset.sum_smul, hψ x, one_smul]
      _ ≤ ∑ i, ‖Ψ i x • u x‖ := norm_sum_le _ _
      _ ≤ ∑ i, (D i : ℝ) * ∑ k, ‖(Ψ i x : ℂ) * f (i, k) x‖ :=
          Finset.sum_le_sum fun i _ ↦ hD i u x
      _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum, h]
  have hle : eLpNorm (fun x ↦ ‖u x‖) 2 μ ≤
      ∑ ik : ι × κ, D ik.1 * (C ik.1 *
        eLpNorm ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)) 2 volume) := by
    calc eLpNorm (fun x ↦ ‖u x‖) 2 μ
        ≤ eLpNorm (∑ ik : ι × κ, (D ik.1 : ℝ) • fun x ↦ ‖h ik x‖) 2 μ :=
          eLpNorm_mono_real
            u.contMDiff.continuous.norm_bundle_of_continuousFiberNorm.aestronglyMeasurable
            fun x ↦ by simpa [Finset.sum_apply] using hpt x
      _ ≤ ∑ ik : ι × κ, eLpNorm ((D ik.1 : ℝ) • fun x ↦ ‖h ik x‖) 2 μ :=
          eLpNorm_sum_le one_le_two
      _ = ∑ ik : ι × κ, D ik.1 * eLpNorm (h ik) 2 μ := by
          refine Finset.sum_congr rfl fun ik _ ↦ ?_
          rw [eLpNorm_const_smul, eLpNorm_norm _ (h ik).contMDiff.continuous.aestronglyMeasurable]
          simp
      _ ≤ _ := by gcongr with ik; exact hC ik.1 (f ik)
  have hF (ik : ι × κ) :
      eLpNorm ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)) 2 volume ≠ ⊤ :=
    ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)).memLp 2 two_ne_zero volume
      |>.eLpNorm_ne_top
  have hF' (ik : ι × κ) : (D ik.1 : ℝ≥0∞) * (C ik.1 *
      eLpNorm ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)) 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hF ik))
  rw [ContMDiffSection.norm_toLp, Finset.sum_mul]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun ik _ ↦ hF' ik) hle).trans ?_
  rw [ENNReal.toReal_sum fun ik _ ↦ hF' ik]
  refine Finset.sum_le_sum fun ik _ ↦ ?_
  have hr := PiLp.norm_apply_le (sectionChartReading he ψ t ρ hρ b 0 u) ik
  rw [sectionChartReading_apply, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero] at hr
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (C ik.1).coe_nonneg)
    (D ik.1).coe_nonneg

end Normed

/-! ### The isomorphism `H⁰(M; E) ≃ L²(M; E)` -/

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V) [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

variable (μ) in
/-- **`H⁰(M; E)` is `L²(M; E)`.** For a chart partition of a compact manifold, whose cutoffs read
on `M` add up to `1`, functions `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`, a finite measure `μ` with
a smooth positive density and Hermitian fibres with continuous norms, the Sobolev space
`H⁰(M; E)` of these data is isomorphic as a Banach space to `L²(E, μ)`, through the isomorphism
that sends the chart readings of a smooth section to its class in `L²(E, μ)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace`). It is not an
isometry: the chart norm depends on the charts, frames and basis, while the `L²` norm depends on
`μ` and on the fibre metric. -/
def sectionChartSobolevSpaceZeroEquivLpSection :
    sectionChartSobolevSpace he ψ t ρ hρ b 0 ≃L[ℂ] LpSection ℂ V E 2 μ :=
  (LinearEquiv.refl ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯).extend
    (toSectionChartSobolevSpace he ψ t ρ hρ b 0) (ContMDiffSection.toLp 2 μ)
    (sectionChartReading he ψ t ρ hρ b 0).denseRange_toRangeClosure
    (by simpa using exists_norm_toLp_le_norm_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ)
    (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
    (by simpa using exists_norm_sectionChartReading_zero_le_norm_toLp he ψ t ρ hρ b hμ)

@[simp]
theorem sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (toSectionChartSobolevSpace he ψ t ρ hρ b 0 u) =
      ContMDiffSection.toLp 2 μ u := by
  rw [sectionChartSobolevSpaceZeroEquivLpSection, LinearEquiv.extend_eq, LinearEquiv.refl_apply]

@[simp]
theorem sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm
        (ContMDiffSection.toLp 2 μ u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b 0 u := by
  rw [← sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ
    hρψ u, ContinuousLinearEquiv.symm_apply_apply]

/-! ### The Sobolev spaces of nonnegative order in `L²(M; E)` -/

variable (μ) in
/-- For `s ≥ 0`, the Sobolev space `H^s(M; E)` as a subspace of `L²(E, μ)`: the inclusion
`H^s(M; E) ⊆ H⁰(M; E)` followed by the isomorphism `H⁰(M; E) ≃ L²(E, μ)`. It is injective
(`TauCeti.sectionChartSobolevToLpSection_injective`) and sends the chart readings of a smooth
section to its class in `L²` (`TauCeti.sectionChartSobolevToLpSection_toSectionChartSobolevSpace`).
-/
def sectionChartSobolevToLpSection {s : ℝ} (hs : 0 ≤ s) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] LpSection ℂ V E 2 μ :=
  (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ :
      sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] LpSection ℂ V E 2 μ) ∘L
    sectionChartSobolevInclusion he ψ t ρ hρ b hs

/-- `TauCeti.sectionChartSobolevToLpSection` is the inclusion `H^s(M; E) ⊆ H⁰(M; E)` followed by
`H⁰(M; E) ≃ L²(E, μ)`. -/
theorem sectionChartSobolevToLpSection_apply {s : ℝ} (hs : 0 ≤ s)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x =
      sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (sectionChartSobolevInclusion he ψ t ρ hρ b hs x) :=
  (rfl)

/-- `TauCeti.sectionChartSobolevToLpSection` sends the chart readings of a smooth section to its
class in `L²`. -/
@[simp]
theorem sectionChartSobolevToLpSection_toSectionChartSobolevSpace {s : ℝ} (hs : 0 ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      ContMDiffSection.toLp 2 μ u := by
  simp [sectionChartSobolevToLpSection]

/-- On `H⁰(M; E)`, `TauCeti.sectionChartSobolevToLpSection` is the isomorphism
`H⁰(M; E) ≃ L²(E, μ)`. -/
@[simp]
theorem sectionChartSobolevToLpSection_zero :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (le_refl (0 : ℝ)) =
      (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ :
        sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] LpSection ℂ V E 2 μ) := by
  rw [sectionChartSobolevToLpSection, sectionChartSobolevInclusion_self,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- `TauCeti.sectionChartSobolevToLpSection` is compatible with the inclusions: for `0 ≤ r ≤ s`,
the image in `L²(E, μ)` of the inclusion in `H^r(M; E)` of `x ∈ H^s(M; E)` is the image of `x`. -/
@[simp]
theorem sectionChartSobolevToLpSection_sectionChartSobolevInclusion {r s : ℝ} (hr : 0 ≤ r)
    (h : r ≤ s) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr
        (sectionChartSobolevInclusion he ψ t ρ hρ b h x) =
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hr.trans h) x := by
  rw [sectionChartSobolevToLpSection_apply, sectionChartSobolevToLpSection_apply,
    ← ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion]

/-- For `s ≥ 0`, an element of `H^s(M; E)` is determined by its image in `L²(E, μ)`. -/
theorem sectionChartSobolevToLpSection_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) :=
  (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective.comp
    (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hs)

/-- For `s ≥ 0`, the inclusion `H^s(M; E) → L²(E, μ)` has dense range, since its image
contains the classes of all smooth sections. -/
theorem denseRange_sectionChartSobolevToLpSection {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  refine DenseRange.of_comp (g := toSectionChartSobolevSpace he ψ t ρ hρ b s) ?_
  simpa only [Function.comp_def, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
    using ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
      2 μ ENNReal.ofNat_ne_top

/-- **The Sobolev spaces are nested in `L²`.** For `0 ≤ s ≤ u`, the image of `H^u(M; E)` in
`L²(E, μ)` is contained in that of `H^s(M; E)`. -/
theorem range_sectionChartSobolevToLpSection_subset {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (hs.trans hsu)) ⊆
      range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hsu x,
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion ..⟩

/-- Equal Sobolev orders have equal images in `L²(E, μ)`, for orders that are equal but not
definitionally so, such as `u + 0 * m` and `u`. -/
theorem range_sectionChartSobolevToLpSection_congr {s s' : ℝ} (h : s = s') (hs : 0 ≤ s)
    (hs' : 0 ≤ s') :
    range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) =
      range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs') := by
  subst h
  rfl

/-- **Smooth sections are the elements of every Sobolev space.** An element of `L²(E, μ)` is the
class of a smooth section of `E` exactly when it lies in the image of `H^s(M; E)` for every
`s ≥ 0`. This is the bundle form of `TauCeti.exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp`.
-/
theorem exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection
    (f : LpSection ℂ V E 2 μ) :
    (∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f) ↔
      ∀ s (hs : 0 ≤ s),
        f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  refine ⟨fun ⟨u, hu⟩ s hs ↦ ⟨toSectionChartSobolevSpace he ψ t ρ hρ b s u, by
    rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hu]⟩, fun hf ↦ ?_⟩
  set J := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  -- The element `J⁻¹ f` of `H⁰(M; E)` lifts to every higher order, so it is smooth.
  obtain ⟨u, hu⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ (J.symm f)).2 fun a ha ↦ by
    obtain ⟨y, rfl⟩ := hf a ha
    exact ⟨y, by rw [sectionChartSobolevToLpSection_apply, ContinuousLinearEquiv.symm_apply_apply]⟩
  refine ⟨u, ?_⟩
  rw [← sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ
    hρψ u, hu, ContinuousLinearEquiv.apply_symm_apply]

/-- **The Rellich theorem in `L²`.** For `s > 0`, the inclusion `H^s(M; E) ⊆ L²(E, μ)` is a compact
operator. -/
theorem isCompactOperator_sectionChartSobolevToLpSection {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs.le) :=
  (isCompactOperator_sectionChartSobolevInclusion he ψ t ρ hρ b hs).clm_comp _

include hμ hψ hρψ in
/-- **The inclusion `H^r ⊆ L²` is approximated by finite-rank operators built from smooth
sections.** For every order `r > 0` and every `ε > 0` there are finitely many smooth sections `cⱼ`
of `E` such that the operator `K v = ∑ⱼ ⟪[cⱼ], [v]⟫_{L²} cⱼ` satisfies

`‖v - K v‖_{H⁰} ≤ ε ‖v‖_{H^r}`

for every smooth section `v`. This comes from the compactness of the inclusion
(`TauCeti.isCompactOperator_sectionChartSobolevToLpSection`) and the density of the classes of
smooth sections in `L²` (`ContMDiffSection.denseRange_toLp`), through
`IsCompactOperator.exists_orthonormal_norm_sub_sum_inner_smul_le`. -/
theorem exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∀ v, ‖sectionChartReading he ψ t ρ hρ b 0
          (v - ∑ j, ⟪ContMDiffSection.toLp 2 μ (c j), ContMDiffSection.toLp 2 μ v⟫_ℂ • c j)‖ ≤
        ε * ‖sectionChartReading he ψ t ρ hρ b r v‖ := by
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_zero_le_norm_toLp he ψ t ρ hρ b hμ
  obtain ⟨k, f, -, hfD, hJf⟩ := (isCompactOperator_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ
    hψ hρψ hr).exists_orthonormal_norm_sub_sum_inner_smul_le
    (D := LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
      2 μ))
    (by rw [LinearMap.coe_range]; exact ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
    (ε := ε / (|C| + 1)) (by positivity)
  choose c hc using hfD
  refine ⟨k, c, fun v ↦ ?_⟩
  have hv := hJf (toSectionChartSobolevSpace he ψ t ρ hρ b r v)
  rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, LinearMap.norm_toRangeClosure]
    at hv
  calc _ ≤ C * ‖ContMDiffSection.toLp 2 μ
          (v - ∑ j, ⟪ContMDiffSection.toLp 2 μ (c j), ContMDiffSection.toLp 2 μ v⟫_ℂ • c j)‖ :=
        hC _
    _ ≤ (|C| + 1) * (ε / (|C| + 1) * ‖sectionChartReading he ψ t ρ hρ b r v‖) := by
        refine mul_le_mul (by linarith [le_abs_self C]) ?_ (norm_nonneg _) (by positivity)
        simpa [hc, map_sub, map_sum, map_smul] using hv
    _ = ε * ‖sectionChartReading he ψ t ρ hρ b r v‖ := by field_simp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-- **Formal adjoints are adjoint in `L²`.** Let `Q : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)` for `μ` and the Hermitian fibre metrics:
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth sections `u` and `v`. If
`A : H^s(M; E) → H^r(M; F)` and `B : H^{s'}(M; F) → H^{r'}(M; E)` are continuous extensions of
`P` and `Q`, all four orders being nonnegative, then `⟪A x, y⟫ = ⟪x, B y⟫` in `L²` for all
`x ∈ H^s(M; E)` and `y ∈ H^{s'}(M; F)`. For an operator `P` of order `m ≥ 0` with formal adjoint
`Q`, extended to `H^m(M; E) → H⁰(M; F)` and `H^m(M; F) → H⁰(M; E)`, this says that the
realizations of `P` and `Q` in `L²` with domains `H^m` are formally adjoint. -/
theorem inner_sectionChartSobolevToLpSection_eq_of_forall_integral_inner_eq
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {s r s' r' : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hs' : 0 ≤ s') (hr' : 0 ≤ r')
    {A : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}
    (hA : ∀ u, A (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u))
    {B : sectionChartSobolevSpace he' φ t' χ hχ b' s' →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r'}
    (hB : ∀ v, B (toSectionChartSobolevSpace he' φ t' χ hχ b' s' v) =
      toSectionChartSobolevSpace he ψ t ρ hρ b r' (Q v))
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s)
    (y : sectionChartSobolevSpace he' φ t' χ hχ b' s') :
    ⟪sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hr (A x),
        sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ hs' y⟫_ℂ =
      ⟪sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x,
        sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr' (B y)⟫_ℂ := by
  -- Both sides are continuous in `x` and `y`, and agree on smooth sections.
  refine (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine (sectionChartReading he' φ t' χ hχ b' s').denseRange_toRangeClosure.induction_on y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp only [hA, hB, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContMDiffSection.inner_toLp, hPQ]

end TauCeti
