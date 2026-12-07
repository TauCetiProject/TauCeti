/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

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

**Smooth kernels.** If the basis vectors are the classes of smooth functions `uᵢ` and a bounded
operator `T` sends finitely many of them, `bᵢ` with `i ∈ s`, to classes of smooth functions `wᵢ`,
as a smoothing operator does, then `T ∘ b.projection s` is the integral operator
(`TauCeti.integralOperatorL2`) of the smooth kernel `K(x, y) = ∑_{i ∈ s} wᵢ(x) uᵢ(y)` on `M × M`
(`TauCeti.Manifold.SobolevH1.exists_comp_projection_eq_integralOperatorL2`): its rank-one pieces
`⟪bᵢ, ·⟫ • T bᵢ` are the integral operators of the kernels `wᵢ(x) uᵢ(y)`
(`TauCeti.integralOperatorL2_prodMul_star`,
`TauCeti.Manifold.SobolevH1.prodMul_toLp_ofSmooth_star`). With the truncation estimate, an operator
sending smooth eigenfunctions to smooth functions is thus approximated in the operator norm from
`H¹(M)` by integral operators with smooth kernels, within `‖T‖ / R`
(`TauCeti.Manifold.SobolevH1.exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le`).

## Main results

* `TauCeti.Manifold.SobolevH1.finite_setOf_add_one_le`: only finitely many indices are kept by
  `Π_R`.
* `TauCeti.Manifold.SobolevH1.hasFiniteRange_projection_setOf_add_one_le`: the truncation `Π_R`
  has finite rank.
* `TauCeti.Manifold.SobolevH1.projection_setOf_add_one_le_apply_mem`: its values are the values in
  `L²(M)` of finite combinations of the eigenfunctions `uᵢ` with `μᵢ + 1 ≤ R²`.
* `TauCeti.Manifold.SobolevH1.exists_comp_projection_eq_integralOperatorL2`: a truncation
  `T ∘ b.projection s` of an operator sending the `bᵢ`, `i ∈ s`, to smooth functions is the
  integral operator of a smooth kernel, with `TauCeti.Manifold.SobolevH1.prodMul_toLp_ofSmooth_star`
  the class of the rank-one kernel of two smooth functions.
* `TauCeti.Manifold.SobolevH1.mul_norm_apply_sub_apply_projection_le`: the pointwise truncation
  estimate `R ‖T (J w) - T (Π_R (J w))‖ ≤ ‖T‖ ‖w‖_{H¹}`.
* `TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`,
  `TauCeti.Manifold.SobolevH1.tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp`: the same
  estimate in the operator norm of `H¹(M) → F`, and the resulting convergence in that norm.
* `TauCeti.Manifold.SobolevH1.exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le`: the
  approximation within `‖T‖ / R` by an integral operator with a smooth kernel.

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

/-! ### Smooth kernels of truncated operators -/

section SmoothKernel

variable [SecondCountableTopology M]

omit [I.Boundaryless] in
/-- **The rank-one kernel of two smooth functions.** For smooth functions `f` and `g` on `M`, the
pointwise product `(x, y) ↦ f x * conj (g y)` of their values in `L²(M)` is the class in
`L²(M × M)` of the smooth function `(x, y) ↦ f x * g y`. -/
theorem prodMul_toLp_ofSmooth_star (f g : C^∞⟮I, M; ℝ⟯) :
    Lp.prodMul (toLp (ofSmooth f)) (star (toLp (ofSmooth g))) =
      ContinuousMap.toLp 2 ((riemannianVolume I M).prod (riemannianVolume I M)) ℝ
        (ContinuousMap.ofClass (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_prodMul (toLp (ofSmooth f)) (star (toLp (ofSmooth g))),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (toLp_ofSmooth_ae_eq f),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      ((Lp.coeFn_star (toLp (ofSmooth g))).trans ((toLp_ofSmooth_ae_eq g).fun_comp star)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
      ((riemannianVolume I M).prod (riemannianVolume I M))
      (ContinuousMap.ofClass (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd))]
    with q hq hf hg hK
  simp only [Function.comp_apply] at hf hg
  rw [hq, hK, hf, hg]
  simp

omit [I.Boundaryless] in
/-- **Truncations of operators have smooth kernels.** Let a Hilbert basis `b` of `L²(M)` consist
of the values of smooth functions `uᵢ`, let `s` be a finite set of indices, and let `T` be a
bounded operator on `L²(M)` sending each `bᵢ`, `i ∈ s`, to the value of a smooth function `wᵢ`,
as a smoothing operator does. Then `T ∘ b.projection s` is the integral operator of the smooth
kernel `K(x, y) = ∑_{i ∈ s} wᵢ(x) uᵢ(y)` on `M × M`: for every `f ∈ L²(M)` and almost every `x`,

`T (b.projection s f) (x) = ∫ K(x, y) f(y) dV(y)`. -/
theorem exists_comp_projection_eq_integralOperatorL2 {u : ι → C^∞⟮I, M; ℝ⟯}
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) (s : Finset ι)
    {w : ι → C^∞⟮I, M; ℝ⟯} (hw : ∀ i ∈ s, T (b i) = toLp (ofSmooth (w i))) :
    ∃ K : C^∞⟮I.prod I, M × M; ℝ⟯, (∀ x y, K (x, y) = ∑ i ∈ s, w i x * u i y) ∧
      T ∘L b.projection s = integralOperatorL2 (riemannianVolume I M) (riemannianVolume I M)
        (ContinuousMap.toLp 2 ((riemannianVolume I M).prod (riemannianVolume I M)) ℝ
          (ContinuousMap.ofClass K)) := by
  set K : C^∞⟮I.prod I, M × M; ℝ⟯ :=
    ∑ i ∈ s, (w i).comp ContMDiffMap.fst * (u i).comp ContMDiffMap.snd
  have hK (q : M × M) : K q = ∑ i ∈ s, w i q.1 * u i q.2 := by
    have h := congrFun (map_sum (ContMDiffMap.coeFnLinearMap (𝕜 := ℝ))
      (fun i ↦ (w i).comp ContMDiffMap.fst * (u i).comp ContMDiffMap.snd) s) q
    simpa only [ContMDiffMap.coeFnLinearMap_apply, Finset.sum_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, ContMDiffMap.comp_apply, ContMDiffMap.fst_apply, ContMDiffMap.snd_apply]
      using h
  refine ⟨K, fun x y ↦ hK (x, y), ?_⟩
  -- The kernel is the sum of the rank-one kernels `wᵢ ⊗ uᵢ`, whose integral operators are the
  -- rank-one operators `⟪bᵢ, ·⟫ • T bᵢ` making up `T ∘ b.projection s`.
  have hsum : ContinuousMap.ofClass K = ∑ i ∈ s,
      ContinuousMap.ofClass ((w i).comp ContMDiffMap.fst * (u i).comp ContMDiffMap.snd) :=
    ContinuousMap.ext fun q ↦ by simp [hK]
  ext1 f
  rw [hsum, map_sum, ← Finset.sum_congr rfl fun i _ ↦ prodMul_toLp_ofSmooth_star (w i) (u i),
    map_sum, _root_.sum_apply, ContinuousLinearMap.comp_apply, b.projection_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integralOperatorL2_prodMul_star, InnerProductSpace.rankOne_apply, map_smul, hu, hw i hi]

end SmoothKernel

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
  refine b.mul_norm_apply_sub_apply_projection_le (fun i ↦ ?_) (fun v ↦ ?_) T hR w
  · linarith [nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ i)
      (by rw [hu]; exact b.orthonormal.ne_zero i)]
  · simpa only [Real.norm_eq_abs, sq_abs] using hasSum_norm_sq hu hμ v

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
  refine b.norm_comp_sub_comp_projection_comp_le (fun i ↦ ?_) (fun v ↦ ?_) T hR
  · linarith [nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ i)
      (by rw [hu]; exact b.orthonormal.ne_zero i)]
  · simpa only [Real.norm_eq_abs, sq_abs] using hasSum_norm_sq hu hμ v

/-- **Norm convergence of the spectral truncations.** Let a Hilbert basis `b` of `L²(M)` consist of
the values of weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`. For every bounded operator `T` on
`L²(M)`, the finite-rank operators `T ∘ b.projection {i | μᵢ + 1 ≤ R²} ∘ J` converge to `T ∘ J` in
the operator norm of `H¹(M) → F` as `R → ∞`, where `J : H¹(M) → L²(M)` is the value map. -/
theorem tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] F) :
    Tendsto (fun R : ℝ ↦ ‖T ∘L toLp -
        T ∘L b.projection {i | μ i + 1 ≤ R ^ 2} ∘L (toLp : SobolevH1 I M →L[ℝ] _)‖)
      atTop (𝓝 0) := by
  refine b.tendsto_norm_comp_sub_comp_projection_comp (fun i ↦ ?_) (fun v ↦ ?_) T
  · linarith [nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ i)
      (by rw [hu]; exact b.orthonormal.ne_zero i)]
  · simpa only [Real.norm_eq_abs, sq_abs] using hasSum_norm_sq hu hμ v

variable [SecondCountableTopology M] in
/-- **Approximation by operators with smooth kernels in `H¹`.** Let a Hilbert basis `b` of `L²(M)`
consist of the values of smooth weak eigenfunctions `uᵢ` with eigenvalues `μᵢ`, and let `T` be a
bounded operator on `L²(M)` sending each `bᵢ` with `μᵢ + 1 ≤ R²` to the value of a smooth function
`wᵢ`, as a smoothing operator does. Then for `R > 0` there is an integral operator `T_K` with a
smooth kernel `K` on `M × M` such that, with `J : H¹(M) → L²(M)` the value map,

`‖T ∘ J - T_K ∘ J‖ ≤ ‖T‖ / R`.

The statement records only that such a `K` exists. The proof takes for `T_K` the truncation
`T ∘ Π_R` of `T` by the spectral projection of `Δ⁺ + 1` at `R²`, whose kernel is
`K(x, y) = ∑ wᵢ(x) uᵢ(y)` over the finitely many `i` with `μᵢ + 1 ≤ R²`
(`TauCeti.Manifold.SobolevH1.exists_comp_projection_eq_integralOperatorL2`). -/
theorem exists_norm_comp_toLp_sub_integralOperatorL2_comp_toLp_le {u : ι → C^∞⟮I, M; ℝ⟯}
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, ofSmooth (u i) ∈ weakEigenspace I M (μ i))
    (T : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) {R : ℝ} (hR : 0 < R)
    {w : ι → C^∞⟮I, M; ℝ⟯} (hw : ∀ i, μ i + 1 ≤ R ^ 2 → T (b i) = toLp (ofSmooth (w i))) :
    ∃ K : C^∞⟮I.prod I, M × M; ℝ⟯,
      ‖T ∘L toLp - integralOperatorL2 (riemannianVolume I M) (riemannianVolume I M)
          (ContinuousMap.toLp 2 ((riemannianVolume I M).prod (riemannianVolume I M)) ℝ
            (ContinuousMap.ofClass K)) ∘L (toLp : SobolevH1 I M →L[ℝ] _)‖ ≤ ‖T‖ / R := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, (s : Set ι) = {i | μ i + 1 ≤ R ^ 2} :=
    ⟨_, (finite_setOf_add_one_le (u := fun i ↦ ofSmooth (u i)) hu hμ _).coe_toFinset⟩
  obtain ⟨K, -, hK⟩ := exists_comp_projection_eq_integralOperatorL2 hu T s fun i hi ↦
    hw i (by rw [← Finset.mem_coe, hs] at hi; exact hi)
  refine ⟨K, ?_⟩
  have h := norm_comp_toLp_sub_comp_projection_comp_toLp_le (u := fun i ↦ ofSmooth (u i)) hu hμ T hR
  rwa [← hs, ← ContinuousLinearMap.comp_assoc, hK] at h

end TauCeti.Manifold.SobolevH1
