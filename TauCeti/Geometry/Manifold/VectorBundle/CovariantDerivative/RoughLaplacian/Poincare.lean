/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Spectrum

/-!
# The Poincaré inequality modulo parallel sections

Let `∇` be a smooth metric connection on a vector bundle `V` over a closed Riemannian manifold `M`.
A smooth section `σ` of `V` is controlled in `L²(V)` by its covariant derivative, up to a parallel
section: there are finitely many smooth parallel sections `eᵢ` and a constant `C` with

`∫ |σ - ∑ᵢ (∫ ⟪eᵢ, σ⟫ dV) eᵢ|² dV ≤ C ∫ |∇σ|² dV`

for every smooth `σ`
(`CovariantDerivative.IsMetricCompatible.exists_forall_integral_norm_sub_sum_sq_le`). For the
trivial line bundle over a connected manifold the parallel sections are the constants, and this is
the `L²` Poincaré–Wirtinger inequality.

The `eᵢ` are the members of an `L²`-orthonormal eigenbasis of the rough Laplacian `∇*∇` with
eigenvalue zero, and `C⁻¹` is a lower bound for the positive eigenvalues, which exists because only
finitely many eigenvalues lie below any bound.

## Main results

* `CovariantDerivative.IsMetricCompatible.exists_forall_integral_norm_sub_sum_sq_le`: the inequality
  above.
* `CovariantDerivative.IsMetricCompatible.exists_linearMap_parallel_integral_norm_sub_sq_le`: the
  same inequality for a linear map from sections to parallel sections, which is moreover bounded in
  the supremum norm.
* `CovariantDerivative.IsMetricCompatible.apply_eq_zero_of_forall_norm_sub_le`: if a coclosed
  one-form is close to `∇σ`, relative to `|∇σ|` and the distance of `σ` from a parallel section,
  then `∇σ = 0`.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the spectral decomposition of a self-adjoint elliptic operator on a compact
  manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

open SobolevH1

-- A smooth metric on the tangent bundle is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- Nonnegative numbers, of which only finitely many are at most one, are bounded below by a
positive number, apart from those which vanish. -/
private theorem exists_pos_forall_le_of_ne_zero {ι : Type*} {μ : ι → ℝ} (h₀ : ∀ i, 0 ≤ μ i)
    (hfin : {i | μ i ≤ 1}.Finite) : ∃ c > 0, ∀ i, μ i ≠ 0 → c ≤ μ i := by
  classical
  let T := hfin.toFinset.filter (μ · ≠ 0)
  by_cases hT : T.Nonempty
  · obtain ⟨j, hj, hmin⟩ := T.exists_min_image μ hT
    refine ⟨min 1 (μ j), lt_min one_pos ((h₀ j).lt_of_ne' (Finset.mem_filter.1 hj).2),
      fun i hi ↦ ?_⟩
    by_cases h1 : μ i ≤ 1
    · exact (min_le_right _ _).trans (hmin i (by simp [T, h1, hi]))
    · exact (min_le_left _ _).trans (not_le.1 h1).le
  · refine ⟨1, one_pos, fun i hi ↦ ?_⟩
    by_contra h1
    exact hT ⟨i, by simp [T, (not_le.1 h1).le, hi]⟩

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A linear combination of parallel sections is parallel. -/
private theorem apply_sum_smul_eq_zero {ι : Type*} {S : Finset ι} {e : ι → Cₛ^∞⟮I₀; F, V⟯}
    (he : ∀ i ∈ S, cov (e i) = 0) (a : ι → ℝ) :
    cov (∑ i ∈ S, a i • e i : Cₛ^∞⟮I₀; F, V⟯) = 0 := by
  have h : cov.smoothCovariantDerivative (∑ i ∈ S, a i • e i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h₀ : cov.smoothCovariantDerivative (e i) = 0 :=
      DFunLike.coe_injective (by simpa using he i hi)
    rw [map_smul, h₀]
    exact ContMDiffSection.ext fun x ↦ smul_zero (a i)
  exact funext fun x ↦ by rw [← smoothCovariantDerivative_apply, h]; rfl

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Subtracting a parallel section does not change the covariant derivative. -/
private theorem apply_sub_of_apply_eq_zero (σ : Cₛ^∞⟮I₀; F, V⟯) {ρ : Cₛ^∞⟮I₀; F, V⟯}
    (hρ : cov ρ = 0) (x : M) : cov (σ - ρ : Cₛ^∞⟮I₀; F, V⟯) x = cov σ x := by
  rw [← smoothCovariantDerivative_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    smoothCovariantDerivative_apply, smoothCovariantDerivative_apply, hρ, Pi.zero_apply]
  exact sub_zero _

/-- **The Poincaré inequality modulo parallel sections.** For a smooth metric connection `∇` on a
bundle over a closed manifold there are finitely many smooth parallel sections `eᵢ` and a constant
`C` such that `∫ |σ - ∑ᵢ (∫ ⟪eᵢ, σ⟫ dV) eᵢ|² dV ≤ C ∫ |∇σ|² dV` for every smooth section `σ`. -/
theorem IsMetricCompatible.exists_forall_integral_norm_sub_sum_sq_le
    (hcov : cov.IsMetricCompatible) :
    ∃ (N : ℕ) (e : Fin N → Cₛ^∞⟮I₀; F, V⟯) (C : ℝ), 0 ≤ C ∧ (∀ i, cov (e i) = 0) ∧
      ∀ σ : Cₛ^∞⟮I₀; F, V⟯,
        ∫ x, ‖(σ - ∑ i, (∫ y, ⟪e i y, σ y⟫_ℝ ∂riemannianVolume I₀ M) • e i :
            Cₛ^∞⟮I₀; F, V⟯) x‖ ^ 2 ∂riemannianVolume I₀ M ≤
          C * ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨ι, b, μ, s, hs, hμ⟩ := exists_hilbertBasis_smoothSchrodinger_eq_smul (K := 0) hcov
    fun x ↦ by simp [LinearMap.IsSymmetric]
  simp only [smoothSchrodinger_zero] at hμ
  have hw i := energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul hcov (hμ i)
  have hnn i : 0 ≤ μ i := nonneg_of_forall_energyForm_eq (hw i) (by
    rw [hs]; exact b.orthonormal.ne_zero i)
  have hfin := finite_setOf_le_of_orthonormal hcov (u := fun i ↦ ofSmooth cov (s i))
    (by simpa only [Function.comp_def, hs] using b.orthonormal) hw
  -- The parallel sections are the eigensections with eigenvalue zero.
  let S := (hfin 0).toFinset
  have hS i : i ∈ S ↔ μ i = 0 := by simp [S, (hnn i).ge_iff_eq']
  have hpar i (hi : i ∈ S) : cov (s i) = 0 := by
    refine (hcov.roughLaplacian_eq_zero_iff_apply_eq_zero (s i).contMDiff).1 (funext fun x ↦ ?_)
    simp [← smoothRoughLaplacian_apply, hμ i, (hS i).1 hi]
  obtain ⟨c, hc, hgap⟩ := exists_pos_forall_le_of_ne_zero hnn (hfin 1)
  refine ⟨S.card, fun k ↦ s (S.equivFin.symm k), c⁻¹, by positivity,
    fun k ↦ hpar _ (S.equivFin.symm k).property, fun σ ↦ ?_⟩
  let J : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] LpSection ℝ F V 2 (riemannianVolume I₀ M) :=
    (toLp cov).toLinearMap ∘ₗ ofSmooth cov
  have hJ (τ : Cₛ^∞⟮I₀; F, V⟯) : J τ = toLp cov (ofSmooth cov τ) := rfl
  have hproj : ∑ k, (∫ y, ⟪s (S.equivFin.symm k) y, σ y⟫_ℝ ∂riemannianVolume I₀ M) •
      s (S.equivFin.symm k) = ∑ i ∈ S, ⟪b i, J σ⟫_ℝ • s i := by
    rw [← S.sum_coe_sort, ← S.equivFin.symm.sum_comp]
    simp only [← inner_toLp_ofSmooth (cov := cov), hs, hJ]
  rw [hproj]
  set ρ := ∑ i ∈ S, ⟪b i, J σ⟫_ℝ • s i with hρ
  -- Hence `σ - ρ` has the same energy as `σ`.
  have hsub : ∀ x, cov (σ - ρ : Cₛ^∞⟮I₀; F, V⟯) x = cov σ x :=
    apply_sub_of_apply_eq_zero σ (apply_sum_smul_eq_zero hpar fun i ↦ ⟪b i, J σ⟫_ℝ)
  -- The coordinates of `σ - ρ` along the parallel eigensections vanish.
  have hcoord i (hi : i ∈ S) : ⟪b i, J (σ - ρ)⟫_ℝ = 0 := by
    have hJρ : J ρ = ∑ i ∈ S, ⟪b i, J σ⟫_ℝ • b i := by simp only [hρ, map_sum, map_smul, hJ, hs]
    rw [map_sub, hJρ, inner_sub_right, b.orthonormal.inner_right_sum _ hi, sub_self]
  have h₁ := hasSum_norm_sq hcov hs hw (ofSmooth cov (σ - ρ))
  have h₂ : HasSum (fun i ↦ ⟪b i, J (σ - ρ)⟫_ℝ ^ 2) (‖J (σ - ρ)‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq (J (σ - ρ))
  have hle : c * ‖J (σ - ρ)‖ ^ 2 ≤ ‖ofSmooth cov (σ - ρ)‖ ^ 2 - ‖J (σ - ρ)‖ ^ 2 :=
    hasSum_le (fun i ↦ by
      rw [← hJ]
      by_cases hi : i ∈ S
      · rw [hcoord i hi]; simp
      · nlinarith [mul_le_mul_of_nonneg_right (hgap i ((hS i).not.1 hi))
          (sq_nonneg ⟪b i, J (σ - ρ)⟫_ℝ)])
      (h₂.mul_left c) (h₁.sub h₂)
  rw [norm_ofSmooth_sq, hJ, ← real_inner_self_eq_norm_sq (toLp cov _), inner_toLp_ofSmooth] at hle
  simp only [real_inner_self_eq_norm_sq, add_sub_cancel_left, innerCovariantDerivative_def,
    hsub] at hle
  simpa only [le_inv_mul_iff₀ hc, innerCovariantDerivative_def] using hle

/-- **The parallel part of a section.** For a smooth metric connection `∇` on a bundle over a
closed manifold there are a linear map `Q` from smooth sections to parallel smooth sections and a
constant `C` such that `Q` is bounded by `C` in the supremum norm and
`∫ |σ - Q σ|² dV ≤ C ∫ |∇σ|² dV` for every smooth section `σ`. -/
theorem IsMetricCompatible.exists_linearMap_parallel_integral_norm_sub_sq_le
    (hcov : cov.IsMetricCompatible) :
    ∃ (Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) (C : ℝ), 0 ≤ C ∧ (∀ σ, cov (Q σ) = 0) ∧
      (∀ σ r, (∀ x, ‖σ x‖ ≤ r) → ∀ x, ‖Q σ x‖ ≤ C * r) ∧
      ∀ σ, ∫ x, ‖(σ - Q σ) x‖ ^ 2 ∂riemannianVolume I₀ M ≤
        C * ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨N, e, C, hC, he, hP⟩ := hcov.exists_forall_integral_norm_sub_sum_sq_le
  let Q : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯ := ∑ i, ((innerSL ℝ (toLp cov (ofSmooth cov
    (e i)))).toLinearMap ∘ₗ (toLp cov).toLinearMap ∘ₗ ofSmooth cov).smulRight (e i)
  have hQ σ : Q σ = ∑ i, (∫ y, ⟪e i y, σ y⟫_ℝ ∂riemannianVolume I₀ M) • e i := by
    simp [Q, LinearMap.sum_apply]
  -- A common bound for the sections `e i`.
  obtain ⟨B, hB₀, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ i x, ‖e i x‖ ≤ B := by
    choose b hb using fun i ↦ isCompact_univ.exists_bound_of_continuousOn
      (((e i).contMDiff.continuous.norm_bundle).continuousOn)
    refine ⟨∑ i, |b i|, by positivity, fun i x ↦ ?_⟩
    exact ((by simpa using hb i x (Set.mem_univ x)) : ‖e i x‖ ≤ b i).trans <|
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |b i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  let v := (riemannianVolume I₀ M).real Set.univ
  refine ⟨Q, max C (N * (v * B * B)), hC.trans (le_max_left _ _), fun σ ↦ ?_,
    fun σ r hr x ↦ ?_, fun σ ↦ ?_⟩
  · rw [hQ]
    exact apply_sum_smul_eq_zero (fun i _ ↦ he i) _
  · have hr₀ : 0 ≤ r := (norm_nonneg _).trans (hr x)
    have hint i : |∫ y, ⟪e i y, σ y⟫_ℝ ∂riemannianVolume I₀ M| ≤ v * (B * r) := by
      rw [← Real.norm_eq_abs, mul_comm v]
      exact norm_integral_le_of_norm_le_const (.of_forall fun y ↦
        (norm_inner_le_norm _ _).trans (mul_le_mul (hB i y) (hr y) (norm_nonneg _) hB₀))
    calc ‖Q σ x‖ = ‖∑ i, (∫ y, ⟪e i y, σ y⟫_ℝ ∂riemannianVolume I₀ M) • e i x‖ := by
          rw [hQ]; simp
      _ ≤ ∑ _i : Fin N, v * (B * r) * B := norm_sum_le_of_le _ fun i _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hint i) (hB i x) (norm_nonneg _) (by positivity)
      _ = N * (v * B * B) * r := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀
  · rw [hQ]
    exact (hP σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (cov.integral_innerCovariantDerivative_self_nonneg _ _))

omit [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ContMDiffCovariantDerivative cov ∞] in
/-- The pointwise estimate behind `apply_eq_zero_of_forall_norm_sub_le`: a one-form close to `∇σ`
has almost the inner product `|∇σ|²` with `∇σ`. -/
private theorem sub_le_hilbertSchmidtInner_of_norm_sub_le {σ τ : Cₛ^∞⟮I₀; F, V⟯}
    {α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (h : ∀ x, ‖α x - cov σ x‖ ≤ ε * (‖τ x‖ + ‖cov σ x‖)) (x : M) :
    cov.innerCovariantDerivative σ σ x -
      n * ε / 2 * (‖τ x‖ ^ 2 + 3 * cov.innerCovariantDerivative σ σ x) ≤
        (α x).hilbertSchmidtInner (cov σ x) := by
  have h₁ := (abs_le.1 (ContinuousLinearMap.abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm
    (α x - cov σ x) (cov σ x))).1
  have hn : Module.finrank ℝ (TangentSpace I₀ x) = n :=
    finrank_euclideanSpace_fin
  have h₂ : ‖cov σ x‖ ^ 2 ≤ cov.innerCovariantDerivative σ σ x := by
    have h := cov.norm_le_sqrt_innerCovariantDerivative σ x
    exact (Real.le_sqrt (by positivity) (cov.innerCovariantDerivative_self_nonneg σ x)).1 h
  rw [ContinuousLinearMap.hilbertSchmidtInner_sub_left, hn, ← innerCovariantDerivative_def] at h₁
  have h₃ : n * ‖α x - cov σ x‖ * ‖cov σ x‖ ≤
      n * ε / 2 * (‖τ x‖ ^ 2 + 3 * ‖cov σ x‖ ^ 2) :=
    calc n * ‖α x - cov σ x‖ * ‖cov σ x‖
        ≤ n * (ε * (‖τ x‖ + ‖cov σ x‖)) * ‖cov σ x‖ := by gcongr; exact h x
      _ ≤ n * ε / 2 * (‖τ x‖ ^ 2 + 3 * ‖cov σ x‖ ^ 2) := by
        have := mul_nonneg (mul_nonneg n.cast_nonneg hε₀)
          (sq_nonneg (‖τ x‖ - ‖cov σ x‖))
        linarith
  have h₄ : n * ε / 2 * (‖τ x‖ ^ 2 + 3 * ‖cov σ x‖ ^ 2) ≤
      n * ε / 2 * (‖τ x‖ ^ 2 + 3 * cov.innerCovariantDerivative σ σ x) := by gcongr
  linarith

/-- **A coclosed one-form close to `∇σ` forces `σ` to be parallel.** Let `∇` be a smooth metric
connection on a bundle over a closed manifold of dimension `n`, let `σ` and `ρ` be smooth sections
with `∫ |σ - ρ|² dV ≤ C ∫ |∇σ|² dV`, and let `α` be a smooth one-form with `∇*α = 0`. If
`|α - ∇σ| ≤ ε (|σ - ρ| + |∇σ|)` at every point, with `n ε (C + 3) < 2`, then `∇σ = 0`. -/
theorem IsMetricCompatible.apply_eq_zero_of_forall_norm_sub_le (hcov : cov.IsMetricCompatible)
    {σ ρ : Cₛ^∞⟮I₀; F, V⟯}
    {α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯} {C ε : ℝ}
    (hC : ∫ x, ‖(σ - ρ) x‖ ^ 2 ∂riemannianVolume I₀ M ≤
      C * ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M)
    (hα : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) α = 0) (hε₀ : 0 ≤ ε)
    (hε : n * ε * (C + 3) < 2)
    (h : ∀ x, ‖α x - cov σ x‖ ≤ ε * (‖(σ - ρ) x‖ + ‖cov σ x‖)) : cov σ = 0 := by
  have hE₀ := cov.innerCovariantDerivative_self_nonneg σ
  -- The estimate at a point.
  have hpt := sub_le_hilbertSchmidtInner_of_norm_sub_le hε₀ h
  -- Integrate it, using that `α` is orthogonal to `∇σ`.
  have hint := hcov.integral_inner_formalAdjoint α.contMDiff σ.contMDiff
    isClosed_closure.isCompact
  have hα₀ x : cov.formalAdjoint (leviCivitaConnection I₀ M) α x = 0 := by
    rw [← smoothFormalAdjoint_apply, hα]; rfl
  simp only [hα₀, inner_zero_left, integral_zero] at hint
  have hEc := (cov.contMDiff_innerCovariantDerivative σ.contMDiff σ.contMDiff).continuous
  have hEi : Integrable (cov.innerCovariantDerivative σ σ) (riemannianVolume I₀ M) :=
    hEc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hNi : Integrable (fun x ↦ ‖(σ - ρ) x‖ ^ 2) (riemannianVolume I₀ M) :=
    ((σ - ρ).contMDiff.continuous.norm_bundle.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hαi : Integrable (fun x ↦ (α x).hilbertSchmidtInner (cov σ x)) (riemannianVolume I₀ M) :=
    (α.contMDiff.hilbertSchmidtInner_bundle
      (cov.contMDiff_covariantDerivative σ.contMDiff)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hmono := integral_mono (hEi.sub ((hNi.add (hEi.const_mul 3)).const_mul (n * ε / 2))) hαi hpt
  have hsum : ∫ x, (cov.innerCovariantDerivative σ σ x -
      n * ε / 2 * (‖(σ - ρ) x‖ ^ 2 + 3 * cov.innerCovariantDerivative σ σ x))
        ∂riemannianVolume I₀ M = ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M -
      n * ε / 2 * (∫ x, ‖(σ - ρ) x‖ ^ 2 ∂riemannianVolume I₀ M +
        3 * ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M) := by
    have hi : Integrable (fun x ↦ n * ε / 2 * (‖(σ - ρ) x‖ ^ 2 +
        3 * cov.innerCovariantDerivative σ σ x)) (riemannianVolume I₀ M) :=
      (hNi.add (hEi.const_mul 3)).const_mul _
    rw [integral_sub hEi hi, integral_const_mul, integral_add hNi (hEi.const_mul 3),
      integral_const_mul]
  replace hmono := hsum.symm.trans_le (hmono.trans_eq hint.symm)
  have hD₀ := cov.integral_innerCovariantDerivative_self_nonneg (riemannianVolume I₀ M) σ
  set D := ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I₀ M
  have hD : D = 0 := by
    have h₁ := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ n * ε / 2)
    nlinarith
  exact funext fun x ↦ (cov.innerCovariantDerivative_self_eq_zero_iff σ x).1 <| congrFun
    ((hEc.ae_eq_iff_eq _ continuous_zero).1 ((integral_eq_zero_iff_of_nonneg hE₀ hEi).1 hD)) x

end CovariantDerivative
