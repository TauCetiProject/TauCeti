/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis

/-!
# Spectral truncation on `H¹` of a closed manifold

Let `M` be a closed manifold with a `C¹` Riemannian metric, and let `b` be a Hilbert basis of
`L²(M)` whose vectors are the values `bᵢ = J uᵢ` of weak eigenfunctions `uᵢ ∈ H¹(M)` of the
nonnegative Laplacian `Δ⁺ = -div grad`, with eigenvalues `μᵢ`; here `J : H¹(M) → L²(M)` is the
value map `TauCeti.Manifold.SobolevH1.toLp`. The shifted Laplacian `L = Δ⁺ + 1` has the
eigenvalues `μᵢ + 1` in this basis. Its *spectral truncation* at `R` is the coordinate projection

`Π_R = b.projection {i | μᵢ + 1 ≤ R²}`

onto the eigenfunctions with eigenvalue of `L` at most `R²`. This file shows that `Π_R` has finite
rank, with range in the span of finitely many eigenfunctions, and that every bounded operator `T`
on `L²(M)` is approximated by the finite-rank operators `T ∘ Π_R` in the operator norm from
`H¹(M)` to the target:

`‖T ∘ J - T ∘ Π_R ∘ J‖_{H¹ → F} ≤ ‖T‖ / R`

(`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`), so that
`T ∘ Π_R ∘ J → T ∘ J` as `R → ∞`
(`TauCeti.Manifold.SobolevH1.tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp`).

The estimate is measured in the norm of `H¹(M)`, the form domain of `Δ⁺`, rather than in the graph
norm of `Δ⁺`: in an eigenbasis, `‖w‖²_{H¹} = ∑ (μᵢ + 1) ⟪bᵢ, J w⟫²`
(`TauCeti.Manifold.SobolevH1.hasSum_norm_sq`), and the coordinates of `J w - Π_R (J w)` live on
the indices with `μᵢ + 1 > R²`, so `R² ‖J w - Π_R (J w)‖² ≤ ‖w‖²_{H¹}`
(`HilbertBasis.mul_norm_apply_projection_sq_le`). For a smooth metric the eigenfunctions can be
taken smooth (`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`),
and then every truncation `Π_R f` is a finite combination of smooth eigenfunctions.

## Main results

* `TauCeti.Manifold.SobolevH1.finite_setOf_add_one_le`: only finitely many indices are kept by
  `Π_R`.
* `TauCeti.Manifold.SobolevH1.hasFiniteRange_projection_setOf_add_one_le`: the truncation `Π_R`
  has finite rank.
* `TauCeti.Manifold.SobolevH1.projection_setOf_add_one_le_apply_mem`: its values are the values in
  `L²(M)` of finite combinations of the eigenfunctions `uᵢ` with `μᵢ + 1 ≤ R²`.
* `TauCeti.Manifold.SobolevH1.mul_norm_apply_sub_apply_projection_le`: the pointwise truncation
  estimate `R ‖T (J w) - T (Π_R (J w))‖ ≤ ‖T‖ ‖w‖_{H¹}`.
* `TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`,
  `TauCeti.Manifold.SobolevH1.tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp`: the same
  estimate in the operator norm of `H¹(M) → F`, and the resulting convergence in that norm.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VI.5 (compact operators as norm limits of finite-rank operators).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (approximation of the product of two elliptic operators).
-/

public section

open Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} {b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))}
  {u : ι → SobolevH1 I M} {μ : ι → ℝ}

/-! ### Finite rank -/

/-- **Finiteness of the spectral truncation indices.** If a Hilbert basis `b` of `L²(M)` consists of
the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, then only finitely many eigenvalues
`μᵢ + 1` of the shifted Laplacian `Δ⁺ + 1` lie below any bound `C`. -/
theorem finite_setOf_add_one_le (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (C : ℝ) : {i | μ i + 1 ≤ C}.Finite := by
  have hon : Orthonormal ℝ (toLp ∘ u) := by
    simpa only [Function.comp_def, hu] using b.orthonormal
  simpa only [le_sub_iff_add_le] using finite_setOf_le_of_orthonormal hon hμ (C - 1)

/-- **Spectral truncations on a closed manifold have finite rank.** If a Hilbert basis `b` of
`L²(M)` consists of the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, then for every
`C` the projection `b.projection {i | μᵢ + 1 ≤ C}` onto the eigenfunctions of `Δ⁺ + 1` with
eigenvalue at most `C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_one_le (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (C : ℝ) :
    (b.projection {i | μ i + 1 ≤ C} :
      Lp ℝ 2 (riemannianVolume I M) →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M)).HasFiniteRange :=
  b.hasFiniteRange_projection _ (finite_setOf_add_one_le hu hμ C)

/-- **Spectral truncations are finite eigenfunction expansions.** If a Hilbert basis `b` of
`L²(M)` consists of the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, then every value
of the projection `b.projection {i | μᵢ + 1 ≤ C}` is the value in `L²(M)` of an element of the span
of the eigenfunctions `uᵢ` with `μᵢ + 1 ≤ C`, a finite set of them. -/
theorem projection_setOf_add_one_le_apply_mem (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (C : ℝ) (f : Lp ℝ 2 (riemannianVolume I M)) :
    b.projection {i | μ i + 1 ≤ C} f ∈ (Submodule.span ℝ (u '' {i | μ i + 1 ≤ C})).map
      (toLp : SobolevH1 I M →L[ℝ] _).toLinearMap := by
  obtain ⟨t, ht⟩ : ∃ t : Finset ι, (t : Set ι) = {i | μ i + 1 ≤ C} :=
    ⟨_, (finite_setOf_add_one_le hu hμ C).coe_toFinset⟩
  refine ⟨∑ i ∈ t, ⟪b i, f⟫_ℝ • u i, Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, by rw [← ht]; exact hi, rfl⟩), ?_⟩
  rw [← ht, b.projection_eq_sum, ContinuousLinearMap.coe_coe, map_sum]
  simp only [map_smul, hu]

/-! ### The truncation estimate in `H¹` -/

variable [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The spectral truncation estimate in `H¹`.** Let a Hilbert basis `b` of `L²(M)` consist of the
values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, and let
`Π_R = b.projection {i | μᵢ + 1 ≤ R²}` be the spectral truncation of `Δ⁺ + 1` at `R²`. For every
bounded operator `T` on `L²(M)`, every `R ≥ 0` and every `w ∈ H¹(M)`,

`R ‖T w - T (Π_R w)‖ ≤ ‖T‖ ‖w‖_{H¹}`. -/
theorem mul_norm_apply_sub_apply_projection_le (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] F) {R : ℝ} (hR : 0 ≤ R)
    (w : SobolevH1 I M) :
    R * ‖T (toLp w) - T (b.projection {i | μ i + 1 ≤ R ^ 2} (toLp w))‖ ≤ ‖T‖ * ‖w‖ := by
  have hμ₀ (i : ι) : 0 ≤ μ i :=
    nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ i) (by rw [hu]; exact b.orthonormal.ne_zero i)
  have hsub : T (toLp w) - T (b.projection {i | μ i + 1 ≤ R ^ 2} (toLp w)) =
      T (b.projection {i | μ i + 1 ≤ R ^ 2}ᶜ (toLp w)) := by
    simp [b.projection_compl]
  -- The coordinates of `w - Π_R w` live where `R² < μᵢ + 1`, and `‖w‖²_{H¹} = ∑ (μᵢ + 1) cᵢ²`.
  have hq : HasSum (fun i ↦ (μ i + 1) * ‖⟪b i, toLp w⟫_ℝ‖ ^ 2) (‖w‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hasSum_norm_sq hu hμ w
  have h := b.mul_norm_apply_projection_sq_le {i | μ i + 1 ≤ R ^ 2}ᶜ T (sq_nonneg R)
    (fun i hi ↦ le_of_lt (not_le.1 hi)) (fun i _ ↦ by linarith [hμ₀ i]) hq
  rw [hsub, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow]
  exact h

/-- **The spectral truncation estimate in the operator norm of `H¹(M) → F`.** Let a Hilbert basis
`b` of `L²(M)` consist of the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, and let
`Π_R = b.projection {i | μᵢ + 1 ≤ R²}`. For every bounded operator `T` on `L²(M)` and `R > 0`, the
finite-rank operator `T ∘ Π_R ∘ J` approximates `T ∘ J`, where `J : H¹(M) → L²(M)` is the value
map:

`‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`. -/
theorem norm_comp_toLp_sub_comp_projection_comp_toLp_le (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] F) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp - T ∘L b.projection {i | μ i + 1 ≤ R ^ 2} ∘L (toLp : SobolevH1 I M →L[ℝ] _)‖ ≤
      ‖T‖ / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm _ R]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  exact mul_norm_apply_sub_apply_projection_le hu hμ T hR.le w

/-- **Norm convergence of the spectral truncations.** Let a Hilbert basis `b` of `L²(M)` consist of
the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`. For every bounded operator `T` on
`L²(M)`, the finite-rank operators `T ∘ b.projection {i | μᵢ + 1 ≤ R²} ∘ J` converge to `T ∘ J` in
the operator norm of `H¹(M) → F` as `R → ∞`, where `J : H¹(M) → L²(M)` is the value map. -/
theorem tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] F) :
    Tendsto (fun R : ℝ ↦ ‖T ∘L toLp -
        T ∘L b.projection {i | μ i + 1 ≤ R ^ 2} ∘L (toLp : SobolevH1 I M →L[ℝ] _)‖)
      atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hR ↦
      norm_comp_toLp_sub_comp_projection_comp_toLp_le hu hμ T hR)
    (tendsto_const_nhds.div_atTop tendsto_id)

end TauCeti.Manifold.SobolevH1
