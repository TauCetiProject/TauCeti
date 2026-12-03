/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Radial
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic

/-!
# The mean curvature of small geodesic spheres

Let `p` be a point of a Riemannian manifold `M` of dimension `n`, and `d = d(p, ·)`. The geodesic
sphere of radius `t` about `p` is the image of the unit sphere of `T_p M` under
`u ↦ exp_p (t u)`. A tangent vector `w ⊥ v` to the unit sphere at `v` is carried to the
exponential Jacobi field `J_w(t) = d(exp_p)_(t v) (t w)`, so in these polar coordinates the metric
induced on the geodesic sphere of radius `t` has, in a basis `b` of `v^⊥`, the Gram matrix
`A(t) = (⟪J_(b i)(t), J_(b j)(t)⟫)`.

This file computes the logarithmic derivative of this Gram matrix and estimates it near the
centre. By the Gauss lemma the fields `J_(b i)(t)` lie in the orthogonal complement `K` of
`grad d`, the tangent space of the geodesic sphere, and they form a basis of it. The covariant
derivative of `J_w` along the radial geodesic is the distance Hessian applied to `J_w`, so
`A' = 2 [Hess d|_K]`, the matrix of the restricted Hessian in the basis `J`. Hence
`tr (A⁻¹ A') = 2 tr_K (Hess d)`, twice the metric trace of `Hess d` on `K`: twice the mean
curvature of the geodesic sphere, in the sign convention in which the round sphere of radius `t`
has mean curvature `(n - 1) / t`. On `K` the Hessian is `g / d + O(1)`
(`TauCeti.Manifold.exists_abs_hessian_dist_sub_inner_div_le`), and `K` has dimension `n - 1`. So

`tr (A⁻¹ A') = 2 (n - 1) / t + O(1)`,

uniformly in the unit direction `v` and in the basis `b`. This is the trace estimate for the
distance tubes about a point, read in polar coordinates, which the bending step of the
Gromov–Lawson surgery construction consumes.

## Main results

* `TauCeti.Manifold.IsNormalDomain.hasDerivAt_inner_mfderiv_riemannianExp`: the derivative of
  `⟪J_w(t), J_w'(t)⟫` is `2 Hess d (J_w(t), J_w'(t))` for `w, w' ⊥ v`.
* `TauCeti.Manifold.IsNormalDomain.inner_mgradient_dist_mfderiv_riemannianExp_eq_zero`: the Gauss
  lemma in gradient form, `⟪grad d, J_w(t)⟫ = 0` for `w ⊥ v`.
* `TauCeti.Manifold.IsNormalDomain.exists_basis_orthogonal_mgradient_dist`: the Jacobi fields
  `d(exp_p)_(t v) (t b_i)` of a basis `b` of `v^⊥` form a basis of the tangent space of the
  geodesic sphere through `exp_p (t v)`.
* `TauCeti.Manifold.exists_abs_metricTrace_hessian_dist_sub_le`: near `p` the metric trace of the
  distance Hessian on the orthogonal complement of `grad d` is `(n - 1) / d + O(1)`.
* `TauCeti.Manifold.IsNormalDomain.trace_inv_gram_mul_deriv_inner_mfderiv_riemannianExp`:
  `tr (A⁻¹ A') = 2 tr_K (Hess d)`.
* `TauCeti.Manifold.exists_abs_trace_inv_gram_mul_deriv_inner_mfderiv_riemannianExp_sub_le`: the
  uniform estimate `|tr (A⁻¹ A') - 2 (n - 1) / t| ≤ C` for small `t`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer, 2018, Chapters 6,
  10 and 11.
* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A (the principal curvatures of
  small distance tubes).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Matrix Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {R t : ℝ}

/-- A vector `t • v` with `‖v‖ = 1` and `0 ≤ t < R` lies in the ball of radius `R`. -/
private theorem smul_mem_ball_zero_of_norm_eq_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : F} (hv : ‖v‖ = 1) (ht : 0 ≤ t) (htR : t < R) :
    t • v ∈ Metric.ball 0 R := by
  simpa [mem_ball_zero_iff, norm_smul_of_nonneg ht, hv] using htR

omit [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- The orthogonal complement of a nonzero tangent vector has codimension one. -/
private theorem finrank_orthogonal_span_singleton_add_one {q : M} {x : TangentSpace I q}
    (hx : x ≠ 0) : finrank ℝ (ℝ ∙ x)ᗮ + 1 = finrank ℝ E := by
  have h₁ := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  rw [finrank_span_singleton hx] at h₁
  -- The tangent space at `q` is the model space `E`.
  exact (add_comm _ _).trans h₁

namespace IsNormalDomain

/-- On a metric normal ball, the gradient of the distance from `p` vanishes nowhere off `p`. -/
private theorem mgradient_dist_ne_zero (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p) :
    mgradient I (fun x ↦ dist p x) q ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_mgradient_dist hU hq hne]
  exact one_ne_zero

/-- **The Gauss lemma in gradient form.** On a metric normal ball, the exponential Jacobi field
`d(exp_p)_(t v) (t w)` of a direction `w ⊥ v` is orthogonal to the gradient of the distance from
`p`: it is tangent to the geodesic sphere through `exp_p (t v)`. -/
theorem inner_mgradient_dist_mfderiv_riemannianExp_eq_zero (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) {v w : TangentSpace I p} (hv : ‖v‖ = 1)
    (hw : ⟪v, w⟫_ℝ = 0) (ht : 0 < t) (htR : t < R) :
    ⟪mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)⟫_ℝ =
      0 := by
  rw [← h.curveVelocity_riemannianExp_smul_eq_mgradient_dist hU hv ht htR]
  have hball := smul_mem_ball_zero_of_norm_eq_one hv ht.le htR
  rw [curveVelocity_riemannianExp_smul (h.subset_expDomain (hU hball))]
  exact inner_mfderiv_riemannianExp_radial_angular (h.subset_expDomain (hU hball)) hw

/-- **The derivative of the polar Gram matrix of a geodesic sphere.** On a metric normal ball,
for a unit vector `v` and directions `w, w' ⊥ v`, the pairing of the exponential Jacobi fields
`J_w(s) = d(exp_p)_(s v) (s w)` and `J_w'(s)` has derivative `2 Hess d (J_w(t), J_w'(t))` at every
`0 < t < R`, where `d = d(p, ·)`. -/
theorem hasDerivAt_inner_mfderiv_riemannianExp (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) {v w w' : TangentSpace I p} (hv : ‖v‖ = 1)
    (hw : ⟪v, w⟫_ℝ = 0) (hw' : ⟪v, w'⟫_ℝ = 0) (ht : 0 < t) (htR : t < R) :
    HasDerivAt (fun s : ℝ ↦
        ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w),
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w')⟫_ℝ)
      (2 * hessian I (fun x ↦ dist p x) (riemannianExp I M p (t • v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w'))) t := by
  have hball := smul_mem_ball_zero_of_norm_eq_one hv ht.le htR
  have hmem : t ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.2 (h.subset_expDomain (hU hball))
  have hnhds : geodesicInterval I M p v ∈ 𝓝 t := isOpen_geodesicInterval.mem_nhds hmem
  have hq : riemannianExp I M p (t • v) ∈ Metric.ball p R :=
    h.image_riemannianExp_ball_eq_ball hU ▸ mem_image_of_mem _ hball
  have hne := h.riemannianExp_smul_ne hU hv ht htR
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
  have hJ' := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w'
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
    (hJ.isGeodesicCurveOn.mdifferentiableOn t hmem)
    (hJ.differentiableWithinAt_sectionCoord hmem) (hJ'.differentiableWithinAt_sectionCoord hmem)
  refine (hd.hasDerivAt hnhds).congr_deriv ?_
  -- Both covariant derivatives are the distance Hessian, which is symmetric.
  rw [alongCurveWithin_of_mem_nhds _ _ _ hnhds, alongCurveWithin_of_mem_nhds _ _ _ hnhds,
    h.inner_alongCurve_mfderiv_riemannianExp_eq_hessian_dist_of_inner_eq_zero hU hv hw ht htR,
    real_inner_comm,
    h.inner_alongCurve_mfderiv_riemannianExp_eq_hessian_dist_of_inner_eq_zero hU hv hw' ht htR,
    h.hessian_dist_symm hU hq hne, ← two_mul]

/-- **The exponential Jacobi fields span the tangent space of a geodesic sphere.** On a metric
normal ball, let `v` be a unit vector, `b` a basis of `v^⊥` and `0 < t < R`. Then the exponential
Jacobi fields `d(exp_p)_(t v) (t b_i)` form a basis of the orthogonal complement of the gradient of
the distance from `p`, the tangent space of the geodesic sphere through `exp_p (t v)`. -/
theorem exists_basis_orthogonal_mgradient_dist (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) {ι : Type*} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    (b : Basis ι ℝ (ℝ ∙ v)ᗮ) (ht : 0 < t) (htR : t < R) :
    ∃ c : Basis ι ℝ (ℝ ∙ mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)))ᗮ,
      ∀ i, (c i : TangentSpace I (riemannianExp I M p (t • v))) =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
          (t • (b i : TangentSpace I p)) := by
  set q := riemannianExp I M p (t • v)
  set K := (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ
  set L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hball := smul_mem_ball_zero_of_norm_eq_one hv ht.le htR
  -- The Jacobi fields lie in `K` by the Gauss lemma.
  let c' : ι → K := fun i ↦ ⟨L (t • (b i : TangentSpace I p)),
    Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (h.inner_mgradient_dist_mfderiv_riemannianExp_eq_zero hU hv
        (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).property) ht htR)⟩
  -- They are linearly independent, since `L` is injective, and `K` has the dimension of `v^⊥`.
  have hli : LinearIndependent ℝ c' := by
    refine LinearIndependent.of_comp K.subtype ?_
    let L' : TangentSpace I p →ₗ[ℝ] TangentSpace I q :=
      L.toLinearMap ∘ₗ LinearMap.lsmul ℝ (TangentSpace I p) t
    have hL' : LinearMap.ker L' = ⊥ := LinearMap.ker_eq_bot.2
      ((h.injective_mfderiv_riemannianExp (hU hball)).comp (smul_right_injective _ ht.ne'))
    have hfun : K.subtype ∘ c' = L' ∘ ((ℝ ∙ v)ᗮ.subtype ∘ b) := by
      ext i
      -- Both sides are `L (t • b i)`; the domain of `L` is `T_p M` read as the model fibre.
      rfl
    rw [hfun]
    exact (b.linearIndependent.map' _ (Submodule.ker_subtype _)).map' L' hL'
  have hg : mgradient I (fun x ↦ dist p x) q ≠ 0 := h.mgradient_dist_ne_zero hU
    (h.image_riemannianExp_ball_eq_ball hU ▸ mem_image_of_mem _ hball)
    (h.riemannianExp_smul_ne hU hv ht htR)
  have : Fintype ι := @Fintype.ofFinite ι (Module.Finite.finite_basis b)
  have hcard : Fintype.card ι = finrank ℝ K := by
    have := finrank_orthogonal_span_singleton_add_one (I := I) (M := M) (q := p)
      (ne_zero_of_norm_ne_zero (by rw [hv]; exact one_ne_zero) : v ≠ 0)
    have hK : finrank ℝ K + 1 = finrank ℝ E := finrank_orthogonal_span_singleton_add_one hg
    rw [← finrank_eq_card_basis b]
    omega
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge, fun i ↦ by simp [c']⟩

/-- **The logarithmic derivative of the polar Gram matrix of a geodesic sphere.** On a metric
normal ball, let `v` be a unit vector, `b` a basis of `v^⊥` and `0 < t < R`. Let `A(s)` be the
Gram matrix of the exponential Jacobi fields `d(exp_p)_(s v) (s b_i)`, the metric of the geodesic
sphere of radius `s` in polar coordinates. Then `tr (A⁻¹ A')` at `t` is twice the metric trace of
the distance Hessian on the tangent space of the geodesic sphere through `exp_p (t v)`. -/
theorem trace_inv_gram_mul_deriv_inner_mfderiv_riemannianExp (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) {ι : Type*} [Fintype ι] [DecidableEq ι] {v : TangentSpace I p}
    (hv : ‖v‖ = 1) (b : Basis ι ℝ (ℝ ∙ v)ᗮ) (ht : 0 < t) (htR : t < R) :
    ((gram ℝ fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
          (t • (b i : TangentSpace I p)))⁻¹ *
        of fun i j ↦ deriv (fun s : ℝ ↦
          ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
              (s • (b i : TangentSpace I p)),
            mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
              (s • (b j : TangentSpace I p))⟫_ℝ) t).trace =
      2 * LinearMap.BilinMap.metricTrace
        ((I.hessianForm (fun x ↦ dist p x) (riemannianExp I M p (t • v))).toLinearMap₁₂.compl₁₂
          (ℝ ∙ mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)))ᗮ.subtype
          (ℝ ∙ mgradient I (fun x ↦ dist p x)
            (riemannianExp I M p (t • v)))ᗮ.subtype) := by
  obtain ⟨c, hc⟩ := h.exists_basis_orthogonal_mgradient_dist hU hv b ht htR
  have hbv (i : ι) : ⟪v, (b i : TangentSpace I p)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).property
  -- The Gram matrix of the Jacobi fields is that of `c`, and its derivative is twice the matrix
  -- of the restricted Hessian in `c`.
  have hA : (gram ℝ fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
      (t • (b i : TangentSpace I p))) = gram ℝ c := by
    ext i j
    simp only [gram_apply, Submodule.coe_inner, hc]
  have hA' : (of fun i j ↦ deriv (fun s : ℝ ↦
        ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
            (s • (b i : TangentSpace I p)),
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
            (s • (b j : TangentSpace I p))⟫_ℝ) t) =
      (2 : ℝ) • LinearMap.BilinForm.toMatrix c
        ((I.hessianForm (fun x ↦ dist p x) (riemannianExp I M p (t • v))).toLinearMap₁₂.compl₁₂
          (ℝ ∙ mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)))ᗮ.subtype
          (ℝ ∙ mgradient I (fun x ↦ dist p x)
            (riemannianExp I M p (t • v)))ᗮ.subtype) := by
    ext i j
    rw [of_apply, (h.hasDerivAt_inner_mfderiv_riemannianExp hU hv (hbv i) (hbv j) ht htR).deriv]
    simp [LinearMap.BilinForm.toMatrix_apply, hc]
  rw [hA, hA', Matrix.mul_smul, trace_smul, smul_eq_mul,
    LinearMap.BilinMap.metricTrace_eq_trace_inv_gram_mul_toMatrix _ c]

end IsNormalDomain

/-- **The mean curvature of small geodesic spheres.** Near `p` and off `p`, the metric trace of
the Hessian of the distance `d = d(p, ·)` on the orthogonal complement of `grad d`, the tangent
space of the geodesic sphere through `q`, is `(n - 1) / d + O(1)`, where `n` is the dimension of
`M`. -/
theorem exists_abs_metricTrace_hessian_dist_sub_le (p : M) :
    ∃ r > 0, ∃ C ≥ 0, ∀ q, q ≠ p → dist p q < r →
      |LinearMap.BilinMap.metricTrace
          ((I.hessianForm (fun x ↦ dist p x) q).toLinearMap₁₂.compl₁₂
            (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ.subtype
            (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ.subtype) -
        ((finrank ℝ E : ℝ) - 1) / dist p q| ≤ C := by
  obtain ⟨r₀, hr₀, hn⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := exists_abs_hessian_dist_sub_inner_div_le (I := I) p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, finrank ℝ E * C, by positivity, fun q hne hq ↦ ?_⟩
  set K := (ℝ ∙ mgradient I (fun x ↦ dist p x) q)ᗮ
  have hq₀ : q ∈ Metric.ball p r₀ := by
    rw [mem_ball, dist_comm]
    exact hq.trans_le (min_le_left _ _)
  -- The gradient is a unit vector, so `K` has dimension `n - 1`.
  have hK : finrank ℝ K + 1 = finrank ℝ E :=
    finrank_orthogonal_span_singleton_add_one (hn.mgradient_dist_ne_zero subset_rfl hq₀ hne)
  let b := stdOrthonormalBasis ℝ K
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ b]
  have hsum :
      ((finrank ℝ E : ℝ) - 1) / dist p q = ∑ _k : Fin (finrank ℝ K), 1 / dist p q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hK]
    push_cast
    ring
  rw [hsum, ← Finset.sum_sub_distrib]
  -- Each diagonal value is `1 / d` up to the uniform error `C`.
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |_ - 1 / dist p q|
      ≤ ∑ _k : Fin (finrank ℝ K), C := Finset.sum_le_sum fun k _ ↦ by
        have hk : ⟪mgradient I (fun x ↦ dist p x) q, (b k : TangentSpace I q)⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b k).property
        have hnorm : ‖(b k : TangentSpace I q)‖ = 1 := b.orthonormal.1 k
        simpa [real_inner_self_eq_norm_sq, hnorm] using
          hC q hne (hq.trans_le (min_le_right _ _)) (b k) (b k) hk
    _ = finrank ℝ K * C := by simp
    _ ≤ finrank ℝ E * C := by
        gcongr
        exact_mod_cast (Nat.le_succ _).trans_eq hK

/-- **The trace estimate for the distance tubes about a point.** Let `n` be the dimension of
`M`. There are `r > 0` and `C` such that, for every unit vector `v ∈ T_p M`, every basis `b` of
`v^⊥` and every `0 < t < r`, the Gram matrix `A(s)` of the exponential Jacobi fields
`d(exp_p)_(s v) (s b_i)`, the metric of the geodesic sphere of radius `s` in polar coordinates,
satisfies `|tr (A⁻¹ A') - 2 (n - 1) / t| ≤ C` at `t`. -/
theorem exists_abs_trace_inv_gram_mul_deriv_inner_mfderiv_riemannianExp_sub_le (p : M)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ r > 0, ∃ C ≥ 0, ∀ v : TangentSpace I p, ‖v‖ = 1 → ∀ b : Basis ι ℝ (ℝ ∙ v)ᗮ,
      ∀ t : ℝ, 0 < t → t < r →
        |((gram ℝ fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
              (t • (b i : TangentSpace I p)))⁻¹ *
            of fun i j ↦ deriv (fun s : ℝ ↦
              ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
                  (s • (b i : TangentSpace I p)),
                mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)
                  (s • (b j : TangentSpace I p))⟫_ℝ) t).trace -
          2 * ((finrank ℝ E : ℝ) - 1) / t| ≤ C := by
  obtain ⟨r₀, hr₀, hn⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := exists_abs_metricTrace_hessian_dist_sub_le (I := I) p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, 2 * C, by positivity, fun v hv b t ht htr ↦ ?_⟩
  have htr₀ : t < r₀ := htr.trans_le (min_le_left _ _)
  have hdist : dist p (riemannianExp I M p (t • v)) = t := by
    rw [hn.dist_riemannianExp_eq_of_mem_ball subset_rfl
      (smul_mem_ball_zero_of_norm_eq_one hv ht.le htr₀), norm_smul_of_nonneg ht.le, hv, mul_one]
  have hne := hn.riemannianExp_smul_ne subset_rfl hv ht htr₀
  rw [hn.trace_inv_gram_mul_deriv_inner_mfderiv_riemannianExp subset_rfl hv b ht htr₀,
    mul_div_assoc, ← mul_sub, abs_mul, abs_two]
  have := hC _ hne (hdist.trans_lt (htr.trans_le (min_le_right _ _)))
  rw [hdist] at this
  linarith

end TauCeti.Manifold
