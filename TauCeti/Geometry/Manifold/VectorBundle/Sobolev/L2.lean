/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Geometry.Manifold.Sobolev.L2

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

(`TauCeti.exists_norm_sectionChartReading_zero_le_norm_toL2` and
`TauCeti.exists_norm_toL2_le_norm_sectionChartReading_zero`), the lower bound for chart data whose
cutoffs read on `M` add up to `1` and with `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. Since the smooth sections
are dense in both spaces (`ContMDiffSection.denseRange_toL2`), the identity of smooth sections
extends to an isomorphism of Banach spaces `H⁰(M; E) ≃ L²(E, μ)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). It is not an isometry: the chart norm
depends on the chart data, while the `L²` norm depends on `μ` and on the fibre metric. This is the
bundle version of `TauCeti.chartSobolevSpaceZeroEquivLp`, for functions.

The `L²` inner product `∫ ⟪u x, v x⟫ dμ` is the one in which formal adjoints of operators between
sections are taken, so this isomorphism lets pseudodifferential operators between bundles, which
act on the spaces `H^s(M; E)` (`TauCeti.sectionChartSobolevExtension`), be read as operators in
`L²(E, μ)`. For `s ≥ 0` the space `H^s(M; E)` is a subspace of `L²(E, μ)`
(`TauCeti.sectionChartSobolevToLpSection`, injective by
`TauCeti.sectionChartSobolevToLpSection_injective`), and if `Q` is a formal adjoint of `P` for `μ`
and the fibre metrics, then any extensions of `P` and `Q` to the Sobolev scale are adjoint for
the `L²` inner product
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

* `ContMDiffSection.toL2`: the class in `L²(E, μ)` of a smooth section over a compact manifold,
  with dense range (`ContMDiffSection.denseRange_toL2`) and the inner product
  `ContMDiffSection.inner_toL2`.
* `TauCeti.exists_norm_sectionChartReading_zero_le_norm_toL2`: the chart norm of order `0` is
  bounded by the `L²(E, μ)` norm.
* `TauCeti.exists_norm_toL2_le_norm_sectionChartReading_zero`: for a chart partition, the
  `L²(E, μ)` norm is bounded by the chart norm of order `0`.
* `TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`: the isomorphism `H⁰(M; E) ≃ L²(E, μ)`
  extending the identity of smooth sections
  (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace`).
* `TauCeti.sectionChartSobolevToLpSection`: the injection `H^s(M; E) → L²(E, μ)` for `s ≥ 0`.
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

/-! ### Smooth sections in `L²` -/

namespace ContMDiffSection

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  (μ : Measure B) [IsFiniteMeasure μ] [NormedAddCommGroup F] [NormedSpace ℂ F]

section Normed

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [TauCeti.ContinuousFiberNorm F E]

/-- The **class in `L²`** of a smooth section `u` of a complex vector bundle `E` with continuous
fibre norms over a compact manifold, for a finite measure `μ`: the class of `u` in `L²(E, μ)`
(`TauCeti.LpSection`). It is represented by `u` (`ContMDiffSection.coeFn_toL2`), its norm is
`(∫ ‖u x‖² dμ)^{1/2}` (`ContMDiffSection.norm_toL2`), and for Hermitian fibres the inner product
of two classes is `∫ ⟪u x, v x⟫ dμ` (`ContMDiffSection.inner_toL2`). -/
def toL2 : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] TauCeti.LpSection ℂ F E 2 μ where
  toFun u := TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ ⟨u, by simp⟩
  map_add' u v := map_add (TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ) ⟨u, by simp⟩
    ⟨v, by simp⟩
  map_smul' c u := by
    rw [TauCeti.LpSection.ext_iff]
    filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
        ⟨c • u, by simp⟩,
      TauCeti.LpSection.coeFn_smul (c := c)
        (f := TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ ⟨u, by simp⟩),
      TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ) ⟨u, by simp⟩]
      with x h1 h2 h3
    simp [h1, h2, h3]

/-- `ContMDiffSection.toL2` is the class `TauCeti.LpSection.ofCompactlySupported` of the section,
which is compactly supported since the base is compact. -/
theorem toL2_apply (u : Cₛ^∞⟮I; F, E⟯) :
    toL2 μ u = TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ ⟨u, by simp⟩ :=
  (rfl)

/-- The class in `L²` of a smooth section is represented by the section. -/
theorem coeFn_toL2 (u : Cₛ^∞⟮I; F, E⟯) : ∀ᵐ x ∂μ, toL2 μ u x = u x :=
  TauCeti.LpSection.coeFn_ofCompactlySupported _

/-- The `L²` norm of the class of a smooth section is the `L²` norm of its fibre norm. -/
@[simp]
theorem norm_toL2 (u : Cₛ^∞⟮I; F, E⟯) : ‖toL2 μ u‖ = (eLpNorm (fun x ↦ ‖u x‖) 2 μ).toReal :=
  TauCeti.LpSection.norm_ofCompactlySupported _

/-- For a measure positive on nonempty open sets, a smooth section is determined by its class in
`L²`. -/
theorem toL2_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toL2 μ : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] _) := fun _ _ h ↦
  congrArg Subtype.val (TauCeti.LpSection.ofCompactlySupported_injective h)

variable [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F E I]

/-- The classes of smooth sections are dense in `L²(E, μ)`. -/
theorem denseRange_toL2 : DenseRange (toL2 μ : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] _) :=
  (TauCeti.LpSection.denseRange_ofCompactlySupported (𝕜 := ℂ) (I := I) (p := 2) (μ := μ)
    (F := F) (E := E) ENNReal.ofNat_ne_top).mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.val, rfl⟩)

end Normed

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [TauCeti.ContinuousFiberNorm F E]

/-- The `L²` inner product of the classes of two smooth sections of a bundle with Hermitian fibres
is the integral of their fibre inner product. -/
theorem inner_toL2 (u v : Cₛ^∞⟮I; F, E⟯) : ⟪toL2 μ u, toL2 μ v⟫_ℂ = ∫ x, ⟪u x, v x⟫_ℂ ∂μ :=
  TauCeti.LpSection.inner_ofCompactlySupported _ _

end ContMDiffSection

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

section Normed

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]

/-! ### Frame coefficients and fibre norms -/

/-- Over the support of `ρ`, assumed compact, the cut-off frame coefficient `ρ ℓ(t u)` of a
section `u` is bounded by a constant times the fibre norm of `u`. -/
private theorem exists_norm_cutoffFrameCoeff_apply_le (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (hρc : HasCompactSupport ρ) (ℓ : V →L[ℂ] ℂ) :
    ∃ D : ℝ≥0, ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M),
      ‖t.cutoffFrameCoeff ρ hρ ℓ u x‖ ≤ D * ‖u x‖ := by
  obtain ⟨_, C', hC'⟩ := t.exists_norm_symm_le_and_norm_le_of_isCompact ℂ hρc hρ
  obtain ⟨A, hA⟩ := ρ.contMDiff.continuous.bounded_above_of_compact_support hρc
  refine ⟨A.toNNReal * ‖ℓ‖₊ * C', fun u x ↦ ?_⟩
  rw [Trivialization.cutoffFrameCoeff_apply, norm_smul]
  by_cases hx : x ∈ tsupport ρ
  · have h1 := (hC' x hx (t.continuousLinearMapAt ℂ x (u x))).2
    rw [← t.symmL_apply (R := ℂ) (hρ hx), t.symmL_continuousLinearMapAt (hρ hx)] at h1
    calc ‖ρ x‖ * ‖ℓ (t.continuousLinearMapAt ℂ x (u x))‖
        ≤ A.toNNReal * (‖ℓ‖ * ‖t.continuousLinearMapAt ℂ x (u x)‖) :=
          mul_le_mul ((hA x).trans A.le_coe_toNNReal) (ℓ.le_opNorm _) (norm_nonneg _)
            (NNReal.coe_nonneg _)
      _ ≤ A.toNNReal * (‖ℓ‖ * (C' * ‖u x‖)) := by gcongr
      _ = _ := by push_cast; ring
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul]
    positivity

/-- Where a function `Ψ` does not vanish, let `ρ = 1`. Then `Ψ u`, for a section `u`, is bounded
by a constant times the sum of the norms of `Ψ` times the cut-off frame coefficients
`ρ b_k*(t u)` in a basis `(b_k)`, since `u = t⁻¹ (∑ₖ b_k*(t u) b_k)` over the support of `ρ`. -/
private theorem exists_norm_smul_apply_le_sum (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (hρc : HasCompactSupport ρ) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℂ V) (Ψ : M → ℝ) (hΨ : ∀ x, Ψ x ≠ 0 → ρ x = 1) :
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
  set v := t.continuousLinearMapAt ℂ x (u x)
  have hu : u x = t.symm x v := by
    rw [← t.symmL_apply (R := ℂ) (hρ hxρ), t.symmL_continuousLinearMapAt (hρ hxρ)]
  -- `‖v‖ ≤ (∑ₖ ‖b k‖) ∑ₖ |b_k*(v)|`.
  have hv : ‖v‖ ≤ (∑ k, ‖b k‖) * ∑ k, ‖b.coord k v‖ := by
    calc ‖v‖ = ‖∑ k, b.coord k v • b k‖ := by simp [Module.Basis.coord_apply, b.sum_repr]
      _ ≤ ∑ k, ‖b.coord k v‖ * ‖b k‖ := (norm_sum_le _ _).trans (by simp [norm_smul])
      _ ≤ ∑ k, ‖b.coord k v‖ * (∑ j, ‖b j‖) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j))
            (Finset.mem_univ k)) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  calc ‖Ψ x • u x‖ = ‖Ψ x‖ * ‖t.symm x v‖ := by rw [norm_smul, hu]
    _ ≤ ‖Ψ x‖ * (C * ((∑ k, ‖b k‖) * ∑ k, ‖b.coord k v‖)) := by
        gcongr
        exact (hC x hxρ v).1.trans (by gcongr)
    _ = _ := by
        simp only [Trivialization.cutoffFrameCoeff_apply, hρx, one_smul, norm_mul,
          Complex.norm_real, LinearMap.coe_toContinuousLinearMap', ← Finset.mul_sum]
        push_cast
        ring

/-- Where the cutoff `ψ ∘ e` read on `M` does not vanish, a function equal to `1` on
`e⁻¹(supp ψ)` is `1`. -/
private theorem eq_one_of_cutoffPullback_one_ne_zero [T2Space M]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {ρ : M → ℝ} (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)
    {x : M} (hx : e.cutoffPullback he ψ 1 x ≠ 0) : ρ x = 1 := by
  by_cases hxs : x ∈ e.source
  · rw [cutoffPullback_one_apply_of_mem he _ hxs] at hx
    simpa [e.left_inv hxs] using hρψ (e x) (subset_tsupport _ hx)
  · exact absurd (cutoffPullback_apply_of_notMem he _ _ hxs) hx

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
theorem exists_norm_sectionChartReading_zero_le_norm_toL2
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖sectionChartReading he ψ t ρ hρ b 0 u‖ ≤ C * ‖ContMDiffSection.toL2 μ u‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_cutoffPushforwardSchwartz_le hμ (he i) (ψ i) 2
  choose D hD using fun ik : ι × κ ↦ exists_norm_cutoffFrameCoeff_apply_le (t ik.1) (ρ ik.1)
    (hρ ik.1) (HasCompactSupport.of_compactSpace _) (b.coord ik.2).toContinuousLinearMap
  refine ⟨∑ ik : ι × κ, (C ik.1 * D ik : ℝ), fun u ↦ ?_⟩
  have hu : eLpNorm (fun x ↦ ‖u x‖) 2 μ ≠ ⊤ :=
    (ContMDiffSection.memLp_norm_of_mem_compactlySupported (I := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (s := u) (by simp)).eLpNorm_ne_top
  rw [ContMDiffSection.norm_toL2, Finset.sum_mul]
  refine (PiLp.norm_le_sum_norm _).trans (Finset.sum_le_sum fun ik _ ↦ ?_)
  set f := (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u
  -- The frame coefficient `f` is bounded by `D` times the fibre norm of `u`.
  have hf : eLpNorm f 2 μ ≤ D ik * eLpNorm (fun x ↦ ‖u x‖) 2 μ := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x ↦ ‖u x‖) (μ := μ)
      f.contMDiff.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ (hD ik u x).trans_eq (by rw [norm_norm])) 2).trans_eq ?_
    rw [ENNReal.ofReal_coe_nnreal]
  rw [sectionChartReading_apply, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, mul_assoc,
    ← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) ((hC ik.1 f).trans (by gcongr))

/-- **The `L²(E, μ)` norm is bounded by the chart norm of order `0`.** For a measure `μ` with a
smooth positive density, cutoffs `ψᵢ` in charts `eᵢ` whose readings on `M` add up to `1`,
trivializations `tᵢ` and functions `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`, and a basis `(b_k)` of
the model fibre, there is a constant `C` such that every smooth section `u` of `E` satisfies

`‖u‖_{L²(E, μ)} ≤ C (∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{L²})^{1/2}`. -/
theorem exists_norm_toL2_le_norm_sectionChartReading_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖ContMDiffSection.toL2 μ u‖ ≤ C * ‖sectionChartReading he ψ t ρ hρ b 0 u‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le hμ (he i) (ψ i) 2
  set Ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := fun i ↦ (e i).cutoffPullback (he i) (ψ i) 1
  choose D hD using fun i ↦ exists_norm_smul_apply_le_sum (t i) (ρ i) (hρ i)
    (HasCompactSupport.of_compactSpace _) b (Ψ i)
    fun _ ↦ eq_one_of_cutoffPullback_one_ne_zero (he i) (hρψ i)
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
        ≤ eLpNorm (∑ ik : ι × κ, fun x ↦ (D ik.1 : ℝ) * ‖h ik x‖) 2 μ :=
          eLpNorm_mono_real
            u.contMDiff.continuous.norm_bundle_of_continuousFiberNorm.aestronglyMeasurable
            fun x ↦ by simpa [Finset.sum_apply] using hpt x
      _ ≤ ∑ ik : ι × κ, eLpNorm (fun x ↦ (D ik.1 : ℝ) * ‖h ik x‖) 2 μ :=
          eLpNorm_sum_le one_le_two
      _ = ∑ ik : ι × κ, D ik.1 * eLpNorm (h ik) 2 μ := by
          refine Finset.sum_congr rfl fun ik _ ↦ ?_
          rw [show (fun x ↦ (D ik.1 : ℝ) * ‖h ik x‖) = (D ik.1 : ℝ) • fun x ↦ ‖h ik x‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm _ (h ik).contMDiff.continuous.aestronglyMeasurable]
          simp
      _ ≤ _ := by gcongr with ik; exact hC ik.1 (f ik)
  have hF (ik : ι × κ) :
      eLpNorm ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)) 2 volume ≠ ⊤ :=
    ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)).memLp 2 volume |>.eLpNorm_ne_top
  have hF' (ik : ι × κ) : (D ik.1 : ℝ≥0∞) * (C ik.1 *
      eLpNorm ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1) (f ik)) 2 volume) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hF ik))
  rw [ContMDiffSection.norm_toL2, Finset.sum_mul]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun ik _ ↦ hF' ik) hle).trans ?_
  rw [ENNReal.toReal_sum fun ik _ ↦ hF' ik]
  refine Finset.sum_le_sum fun ik _ ↦ ?_
  have hr := PiLp.norm_apply_le (sectionChartReading he ψ t ρ hρ b 0 u) ik
  rw [sectionChartReading_apply, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero] at hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, mul_assoc]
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
    (toSectionChartSobolevSpace he ψ t ρ hρ b 0) (ContMDiffSection.toL2 μ)
    (sectionChartReading he ψ t ρ hρ b 0).denseRange_toRangeClosure
    (by simpa using exists_norm_toL2_le_norm_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ)
    (ContMDiffSection.denseRange_toL2 μ)
    (by simpa using exists_norm_sectionChartReading_zero_le_norm_toL2 he ψ t ρ hρ b hμ)

@[simp]
theorem sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (toSectionChartSobolevSpace he ψ t ρ hρ b 0 u) =
      ContMDiffSection.toL2 μ u := by
  rw [sectionChartSobolevSpaceZeroEquivLpSection, LinearEquiv.extend_eq, LinearEquiv.refl_apply]

@[simp]
theorem sectionChartSobolevSpaceZeroEquivLpSection_symm_toL2
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm
        (ContMDiffSection.toL2 μ u) =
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
      ContMDiffSection.toL2 μ u := by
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

/-- For `s ≥ 0`, an element of `H^s(M; E)` is determined by its image in `L²(E, μ)`. -/
theorem sectionChartSobolevToLpSection_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) :=
  (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective.comp
    (sectionChartSobolevInclusion_injective he ψ t ρ hρ b hs)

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
    ContMDiffSection.inner_toL2, hPQ]

end TauCeti
