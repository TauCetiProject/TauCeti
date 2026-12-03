/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.EuclideanHalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.InwardUnitNormal

/-!
# Examples: the inward unit normal for a constant non-orthogonal metric

On the two-dimensional model half-space `{x⁰ ≥ 0}` consider, for `|a| < 1`, the constant metric
`g = [[1, a], [a, 1]]`, that is `g(v, w) = v₀ w₀ + a (v₀ w₁ + v₁ w₀) + v₁ w₁`
(`TauCeti.SkewHalfSpaceCheck.skewHalfSpaceMetric`,
`TauCeti.SkewHalfSpaceCheck.skewHalfSpaceMetric_inner_eq`). It is the metric induced by the linear
map `A` with `A e₀ = e₀` and `A e₁ = a e₀ + √(1 - a²) e₁`
(`TauCeti.SkewHalfSpaceCheck.skewMap`), so `g(e₀, e₁) = a`.

The inward unit normal at every boundary point is `ν_in = (e₀ - a e₁) / √(1 - a²)`
(`TauCeti.SkewHalfSpaceCheck.skewNormal`,
`TauCeti.SkewHalfSpaceCheck.inwardUnitNormal_skewHalfSpace`): `g(e₀ - a e₁, e₁) = a - a = 0`
and `g(e₀ - a e₁, e₀ - a e₁) = 1 - a²`. For `a ≠ 0` the coordinate vector `e₀` is not
orthogonal to the boundary, so a definition of the normal by the chart direction would fail: at
`a = 1/2`, `ν_in = (2/√3, -1/√3)` (`TauCeti.SkewHalfSpaceCheck.skewNormal_half`) while
`g(e₀, e₁) = 1/2` (`TauCeti.SkewHalfSpaceCheck.skewHalfSpaceMetric_inner_single`). At `a = 0` the
formula returns `e₀` (`TauCeti.SkewHalfSpaceCheck.skewNormal_zero`), which is then the correct
normal.
-/

public section

noncomputable section

open Bundle Manifold Module Real
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti.SkewHalfSpaceCheck

/-- The linear map `A v = (v₀ + a v₁, √(1 - a²) v₁)` of the plane, with `A e₀ = e₀` and
`A e₁ = a e₀ + √(1 - a²) e₁`. -/
def skewMap (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) + a • EuclideanSpace.proj 1)
      (EuclideanSpace.single 0 1) +
    ContinuousLinearMap.smulRight
      (√(1 - a ^ 2) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (EuclideanSpace.single 1 1)

/-- `(A v)₀ = v₀ + a v₁`. -/
@[simp]
theorem skewMap_apply_zero (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    skewMap a v 0 = v 0 + a * v 1 := by
  simp [skewMap]

/-- `(A v)₁ = √(1 - a²) v₁`. -/
@[simp]
theorem skewMap_apply_one (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    skewMap a v 1 = √(1 - a ^ 2) * v 1 := by
  simp [skewMap]

/-- The inner product of the images under `A` is `g(v, w) = v₀ w₀ + a (v₀ w₁ + v₁ w₀) + v₁ w₁`. -/
theorem inner_skewMap {a : ℝ} (ha : |a| < 1) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪skewMap a v, skewMap a w⟫_ℝ = v 0 * w 0 + a * (v 0 * w 1 + v 1 * w 0) + v 1 * w 1 := by
  have hs : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_nonneg a, sq_abs a])
  simp only [PiLp.inner_apply, Fin.sum_univ_two, skewMap_apply_zero, skewMap_apply_one,
    RCLike.inner_apply, conj_trivial]
  linear_combination (v 1 * w 1) * hs

/-- For `|a| < 1`, `A` is injective. -/
theorem skewMap_injective {a : ℝ} (ha : |a| < 1) : Function.Injective (skewMap a) := by
  refine (injective_iff_map_eq_zero (skewMap a)).2 fun v hv ↦ ?_
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_nonneg a, sq_abs a])
  have h0 := congrArg (· 0) hv
  have h1 := congrArg (· 1) hv
  simp only [skewMap_apply_zero, skewMap_apply_one, PiLp.zero_apply, mul_eq_zero, hs.ne',
    false_or] at h0 h1
  rw [h1, mul_zero, add_zero] at h0
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The differential of `A ∘ (𝓡∂ 2)` at every point of the half-space is `A`. -/
theorem mvfderiv_skewMap_comp (a : ℝ) (x : EuclideanHalfSpace 2) (v : TangentSpace (𝓡∂ 2) x) :
    mvfderiv (𝓡∂ 2) (skewMap a ∘ (𝓡∂ 2)) x v = skewMap a v := by
  have hx : ⇑(𝓡∂ 2) =ᶠ[nhds x] extChartAt (𝓡∂ 2) x :=
    .of_eq (extChartAt_self_eq (I := 𝓡∂ 2)).symm
  rw [(skewMap a).mvfderiv_comp_apply ((𝓡∂ 2).contMDiff.mdifferentiableAt (n := 1) one_ne_zero) v,
    mvfderiv_apply_of_eventuallyEq_extChartAt hx]

/-- The constant metric `g = [[1, a], [a, 1]]` on the two-dimensional half-space, for `|a| < 1`:
the analytic metric induced by `A ∘ (𝓡∂ 2)`. -/
def skewHalfSpaceMetric {a : ℝ} (ha : |a| < 1) :
    ContMDiffRiemannianMetric (𝓡∂ 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanHalfSpace 2 ↦ TangentSpace (𝓡∂ 2) x) :=
  inducedRiemannianMetric (n := ω) (skewMap a ∘ (𝓡∂ 2))
    ((skewMap a).contMDiff.comp (𝓡∂ 2).contMDiff) fun x v w h ↦ by
      rw [mvfderiv_skewMap_comp, mvfderiv_skewMap_comp] at h
      exact skewMap_injective ha h

/-- The metric `skewHalfSpaceMetric` is `g(v, w) = v₀ w₀ + a (v₀ w₁ + v₁ w₀) + v₁ w₁`. -/
theorem skewHalfSpaceMetric_inner_eq {a : ℝ} (ha : |a| < 1) (x : EuclideanHalfSpace 2)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    (skewHalfSpaceMetric ha).inner x v w =
      v 0 * w 0 + a * (v 0 * w 1 + v 1 * w 0) + v 1 * w 1 := by
  refine (inducedRiemannianMetric_inner (n := ω) (skewMap a ∘ (𝓡∂ 2)) _ _ x v w).trans ?_
  exact (congrArg₂ (inner ℝ) (mvfderiv_skewMap_comp a x v) (mvfderiv_skewMap_comp a x w)).trans
    (inner_skewMap ha v w)

/-- **Check: the coordinate vectors are not orthogonal.** `g(e₀, e₁) = a`. -/
theorem skewHalfSpaceMetric_inner_single {a : ℝ} (ha : |a| < 1) (x : EuclideanHalfSpace 2) :
    (skewHalfSpaceMetric ha).inner x (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = a := by
  rw [skewHalfSpaceMetric_inner_eq]
  simp

/-- The vector `(e₀ - a e₁) / √(1 - a²)`. -/
def skewNormal (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (√(1 - a ^ 2))⁻¹ • (EuclideanSpace.single 0 1 - a • EuclideanSpace.single 1 1)

/-- The `e₀` coordinate of `(e₀ - a e₁) / √(1 - a²)`. -/
@[simp]
theorem skewNormal_apply_zero (a : ℝ) : skewNormal a 0 = (√(1 - a ^ 2))⁻¹ := by
  simp [skewNormal]

/-- The `e₁` coordinate of `(e₀ - a e₁) / √(1 - a²)`. -/
@[simp]
theorem skewNormal_apply_one (a : ℝ) : skewNormal a 1 = -((√(1 - a ^ 2))⁻¹ * a) := by
  simp [skewNormal]

/-- **The inward unit normal for `g = [[1, a], [a, 1]]`.** For `|a| < 1`, the inward unit normal
of the two-dimensional half-space with the constant metric `g` at every boundary point is
`(e₀ - a e₁) / √(1 - a²)`. -/
theorem inwardUnitNormal_skewHalfSpace {a : ℝ} (ha : |a| < 1)
    (q : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    letI : RiemannianBundle (fun x : EuclideanHalfSpace 2 ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(skewHalfSpaceMetric ha).toRiemannianMetric⟩
    inwardUnitNormal q = skewNormal a := by
  let : RiemannianBundle (fun x : EuclideanHalfSpace 2 ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(skewHalfSpaceMetric ha).toRiemannianMetric⟩
  have h1 : 0 < 1 - a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 h1
  have hs2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1.le
  have hinner (x : EuclideanHalfSpace 2) (v w : EuclideanSpace ℝ (Fin 2)) :
      @inner ℝ (TangentSpace (𝓡∂ 2) x) _ v w =
        v 0 * w 0 + a * (v 0 * w 1 + v 1 * w 0) + v 1 * w 1 :=
    skewHalfSpaceMetric_inner_eq ha x v w
  refine (eq_inwardUnitNormal_iff.2 ⟨?_, isOutwardPointing_iff.2 ⟨q.property, ?_⟩,
    fun w hw ↦ ?_⟩).symm
  · refine (norm_eq_sqrt_real_inner
      (F := TangentSpace (𝓡∂ 2) (q : EuclideanHalfSpace 2)) (skewNormal a)).trans ?_
    rw [hinner, skewNormal_apply_zero, skewNormal_apply_one, Real.sqrt_eq_one]
    field_simp
    linear_combination -hs2
  · rw [extChartAt_self_eq, (𝓡∂ 2).hasMFDerivAt.mfderiv]
    change (-skewNormal a : EuclideanSpace ℝ (Fin 2)) 0 < 0
    simp [hs]
  · rw [boundaryTangentSpace_def, LinearMap.mem_range] at hw
    obtain ⟨u, rfl⟩ := hw
    have h := DFunLike.congr_fun (mfderiv_subtypeVal_boundary q) u
    have h0 (v : EuclideanSpace ℝ (Fin 2)) (hv0 : v 0 = 0) :
        @inner ℝ (TangentSpace (𝓡∂ 2) (q : EuclideanHalfSpace 2)) _ (skewNormal a) v = 0 := by
      rw [hinner, hv0, skewNormal_apply_zero, skewNormal_apply_one]
      ring
    exact h0 _ ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h).trans
      (euclideanHalfSpaceBoundaryParam_apply_zero (n := 1) u))

/-- **Check: `a = 1/2`.** The inward unit normal for `g = [[1, 1/2], [1/2, 1]]` is
`(2/√3, -1/√3)`, while `g(e₀, e₁) = 1/2 ≠ 0` (`skewHalfSpaceMetric_inner_single`). -/
theorem skewNormal_half : skewNormal (1 / 2) = !₂[2 / √3, -(1 / √3)] := by
  have h : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [skewNormal, h]
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp
    field_simp

/-- **Check: `a = 0`.** For the Euclidean metric `g = [[1, 0], [0, 1]]` the formula returns `e₀`,
the inward unit normal of `TauCeti.outwardUnitNormal_euclideanHalfSpace`. -/
theorem skewNormal_zero : skewNormal 0 = EuclideanSpace.single 0 1 := by
  simp [skewNormal]

end TauCeti.SkewHalfSpaceCheck
