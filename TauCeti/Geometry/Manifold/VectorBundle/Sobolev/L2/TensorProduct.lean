/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2

/-!
# Tensoring with `H⁰(M; V)` or with `L²(V, μ)`

Let `V → M` be a smooth complex vector bundle with Hermitian fibres over a compact manifold
modelled on `ℝⁿ`, and `μ` a finite measure on `M` with a smooth positive density. The chart norm of
order `0` of smooth sections and the norm of `L²(V, μ)` are equivalent
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). This file shows that, for every inner
product space `X`, so are the norms of finite sums `∑ₐ xₐ ⊗ uₐ` of tensors in `X ⊗ ⨁ L²(ℝⁿ)`, in
which the sections `uₐ` are read by their chart readings of order `0`, and in `X ⊗ L²(V, μ)`
(`TauCeti.exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le`, and
`TauCeti.exists_pos_forall_norm_sum_sectionChartReading_zero_tmul_sq_le_and_le` with the sections
in the first factor), with a constant independent of `X`.

The amplifications `1 ⊗ T` (`ContinuousLinearMap.lTensor`), of norm at most `‖T‖`, of the
isomorphism `H⁰(M; V) ≃ L²(V, μ)` and of the orthogonal projection onto `H⁰(M; V)` followed by it
pass between the two sums.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections defined through charts, local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti TensorProduct
open scoped ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm F V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ F)

/-- **Tensoring with chart readings of order `0` or with `L²`.** For a chart partition of a compact
manifold, whose cutoffs read on `M` add up to `1`, functions `ρᵢ` equal to `1` on
`eᵢ⁻¹(supp ψᵢ)`, and a finite measure `μ` with a smooth positive density, there is `D > 0` such
that for every inner product space `X`, all vectors `xₐ` of `X` and all smooth sections `uₐ` of `V`,
the finite sums `∑ₐ xₐ ⊗ uₐ` in `X ⊗ ⨁ L²(ℝⁿ)`, reading `uₐ` in charts, and in `X ⊗ L²(V, μ)`
satisfy

`‖∑ₐ xₐ ⊗ uₐ‖²_{X ⊗ ⨁ L²(ℝⁿ)} ≤ D ‖∑ₐ xₐ ⊗ [uₐ]‖²_{X ⊗ L²(V, μ)}` and conversely. -/
theorem exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {α : Type*}
      (s : Finset α) (x : α → X) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯),
      ‖∑ a ∈ s, x a ⊗ₜ[ℂ] sectionChartReading he ψ t ρ hρ b 0 (u a)‖ ^ 2 ≤
          D * ‖∑ a ∈ s, x a ⊗ₜ[ℂ] ContMDiffSection.toLp 2 μ (u a)‖ ^ 2 ∧
        ‖∑ a ∈ s, x a ⊗ₜ[ℂ] ContMDiffSection.toLp 2 μ (u a)‖ ^ 2 ≤
          D * ‖∑ a ∈ s, x a ⊗ₜ[ℂ] sectionChartReading he ψ t ρ hρ b 0 (u a)‖ ^ 2 := by
  -- `H⁰(M; V)` as a subspace of the Hilbert sum of chart readings, and `H⁰(M; V) ≃ L²(V, μ)`.
  set K := sectionChartSobolevSpace he ψ t ρ hρ b 0
  set S := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  set T : LpSection ℂ F V 2 μ →L[ℂ] PiLp 2 fun _ : ι × κ ↦ H^{0}(CoordinateSpace n) :=
    K.subtypeL ∘L (S.symm : LpSection ℂ F V 2 μ →L[ℂ] K)
  set T' : (PiLp 2 fun _ : ι × κ ↦ H^{0}(CoordinateSpace n)) →L[ℂ] LpSection ℂ F V 2 μ :=
    (S : K →L[ℂ] LpSection ℂ F V 2 μ) ∘L K.orthogonalProjectionOnto
  refine ⟨(max ‖T‖ ‖T'‖ + 1) ^ 2, by positivity, fun {X} _ _ α s x u ↦ ?_⟩
  -- The amplifications `1 ⊗ T` and `1 ⊗ T'` pass between the two sums.
  have hT : T.lTensor X (∑ a ∈ s, x a ⊗ₜ[ℂ] ContMDiffSection.toLp 2 μ (u a)) =
      ∑ a ∈ s, x a ⊗ₜ[ℂ] sectionChartReading he ψ t ρ hρ b 0 (u a) := by
    simp only [T, S, map_sum, ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp, LinearMap.coe_toRangeClosure]
  have hT' : T'.lTensor X (∑ a ∈ s, x a ⊗ₜ[ℂ] sectionChartReading he ψ t ρ hρ b 0 (u a)) =
      ∑ a ∈ s, x a ⊗ₜ[ℂ] ContMDiffSection.toLp 2 μ (u a) := by
    simp only [T', S, map_sum, ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← LinearMap.coe_toRangeClosure (sectionChartReading he ψ t ρ hρ b 0) (u a),
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
  -- `‖1 ⊗ A‖ ≤ ‖A‖ < max ‖T‖ ‖T'‖ + 1` for `A = T, T'`.
  have h₁ : ‖T.lTensor X‖ ≤ max ‖T‖ ‖T'‖ + 1 :=
    (T.norm_lTensor_le X).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have h₂ : ‖T'.lTensor X‖ ≤ max ‖T‖ ‖T'‖ + 1 :=
    (T'.norm_lTensor_le X).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  constructor
  · rw [← hT, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ h₁ _) 2
  · rw [← hT', ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ h₂ _) 2

/-- **Tensoring with chart readings of order `0` or with `L²`, in the first factor.** The form of
`TauCeti.exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le` with the sections of
`V` in the first factor: there is `D > 0` such that

`‖∑ₐ uₐ ⊗ xₐ‖²_{⨁ L²(ℝⁿ) ⊗ X} ≤ D ‖∑ₐ [uₐ] ⊗ xₐ‖²_{L²(V, μ) ⊗ X}` and conversely. -/
theorem exists_pos_forall_norm_sum_sectionChartReading_zero_tmul_sq_le_and_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {α : Type*}
      (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (x : α → X),
      ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ] x a‖ ^ 2 ≤
          D * ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (u a) ⊗ₜ[ℂ] x a‖ ^ 2 ∧
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (u a) ⊗ₜ[ℂ] x a‖ ^ 2 ≤
          D * ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ] x a‖ ^ 2 := by
  obtain ⟨D, hD, H⟩ :=
    exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le he ψ t ρ hρ b hμ hψ hρψ
  refine ⟨D, hD, fun {X} _ _ α s u x ↦ ?_⟩
  have e₁ : ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ] x a‖ =
      ‖∑ a ∈ s, x a ⊗ₜ[ℂ] sectionChartReading he ψ t ρ hρ b 0 (u a)‖ := by
    rw [← norm_comm, map_sum]
    simp
  have e₂ : ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (u a) ⊗ₜ[ℂ] x a‖ =
      ‖∑ a ∈ s, x a ⊗ₜ[ℂ] ContMDiffSection.toLp 2 μ (u a)‖ := by
    rw [← norm_comm, map_sum]
    simp
  rw [e₁, e₂]
  exact H s x u

end TauCeti
