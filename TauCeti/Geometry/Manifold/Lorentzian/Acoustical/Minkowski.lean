/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Acoustical
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Acoustical metrics of uniform flows

Let `E` be a finite-dimensional real inner product space, `c ≠ 0` a constant sound speed and
`v : E` a constant velocity. On an open subset `U` of `ℝ × E` the acoustical metric
`-c² dt² + |dx - v dt|²` is flat: it is the pullback of the Minkowski metric along the linear
isomorphism `(t, x) ↦ (c t, x - t v)`. For `c > 0` this map carries the material field
`B = ∂_t + v` to `c ∂_t`, so the time orientation `[B]` is the pullback of `[∂_t]`.

For a unit vector `e`, the vector `∂_t + v + c e` is null, and it is the normal of the null
hyperplanes `⟪e, x⟫ = (⟪e, v⟫ + c) t + const`, the plane sound fronts moving in the direction `e`.

At speed `c = 1` and velocity `v = 2` on the line, `∂_t` is not even causal, so that only `B`
defines the time orientation of this supersonic flow.

## Main definitions

* `TauCeti.Manifold.uniformAcousticalMetric`, `TauCeti.Manifold.uniformAcousticalTimeOrientation`:
  the acoustical metric of a uniform flow and its time orientation `[B]`.
* `TauCeti.Manifold.acousticalToMinkowski`: the linear isomorphism `(t, x) ↦ (c t, x - t v)`, whose
  underlying linear map is `TauCeti.acousticalFrame c v`.

## Main results

* `TauCeti.Manifold.minkowskiMetric_mfderiv_acousticalToMinkowski`: it is an isometry onto its
  image in Minkowski space.
* `TauCeti.Manifold.uniformAcousticalTimeOrientation_eq_pullback`: it preserves time orientations.
* `TauCeti.Manifold.uniformAcousticalMetric_apply_symm_mk_one_add_smul` and
  `TauCeti.Manifold.isNull_uniformAcousticalMetric_symm_mk_one_add_smul`: the normals of plane sound
  fronts.

## References

* W. G. Unruh, *Experimental black-hole evaporation?*, Phys. Rev. Lett. **46** (1981), 1351–1353.
* M. Visser, *Acoustic black holes: horizons, ergospheres and Hawking radiation*, Classical
  Quantum Gravity **15** (1998), 1767–1791, §2.
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear isomorphism `(t, x) ↦ (c t, x - t v)` of `ℝ × E`, for `c ≠ 0`: the acoustical frame
map `TauCeti.acousticalFrame c v` as a continuous linear equivalence. It turns the acoustical metric
of the uniform flow of sound speed `c` and velocity `v` into the Minkowski metric. -/
def acousticalToMinkowski (c : ℝ) (hc : c ≠ 0) (v : E) : (ℝ × E) ≃L[ℝ] ℝ × E :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)).skewProd (.refl ℝ E)
    (-(ContinuousLinearMap.id ℝ ℝ).smulRight v)

/-- The value of the isomorphism `acousticalToMinkowski`. -/
@[simp]
theorem acousticalToMinkowski_apply (c : ℝ) (hc : c ≠ 0) (v : E) (p : ℝ × E) :
    acousticalToMinkowski c hc v p = (c * p.1, p.2 - p.1 • v) := by
  simp [acousticalToMinkowski, ContinuousLinearEquiv.skewProd_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm, sub_eq_add_neg]

/-- The linear map underlying `acousticalToMinkowski` is the acoustical frame map. -/
@[simp]
theorem coe_acousticalToMinkowski (c : ℝ) (hc : c ≠ 0) (v : E) :
    ((acousticalToMinkowski c hc v).toLinearEquiv : ℝ × E →ₗ[ℝ] ℝ × E) = acousticalFrame c v :=
  LinearMap.ext fun p ↦
    (acousticalToMinkowski_apply c hc v p).trans (acousticalFrame_apply c v p).symm

/-- The value of the inverse of the isomorphism `acousticalToMinkowski`. -/
@[simp]
theorem acousticalToMinkowski_symm_apply (c : ℝ) (hc : c ≠ 0) (v : E) (q : ℝ × E) :
    (acousticalToMinkowski c hc v).symm q = (c⁻¹ * q.1, q.2 + (c⁻¹ * q.1) • v) := by
  simp [acousticalToMinkowski, ContinuousLinearEquiv.skewProd_symm_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply_symm, mul_comm]

variable (k : ℕ∞ω) (U : Opens (ℝ × E)) (v : E)

/-- A constant velocity field is of every class `C^k`. -/
theorem contMDiffOn_const_velocity :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent k
      (fun p : ℝ × E ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) p.2
        ((NormedSpace.fromTangentSpace p.2).symm v)) U :=
  ((contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, E) v k).comp
    contMDiff_snd).contMDiffOn

variable {k U v} {c : ℝ} (hc : c ≠ 0)

/-- The map `(t, x) ↦ (c t, x - t v)` is smooth on `U`. -/
theorem contMDiff_acousticalToMinkowski {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) n
      (fun p : U ↦ acousticalToMinkowski c hc v p) := by
  have hfst : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) n (fun p : U ↦ p.val.1) :=
    contMDiff_fst.comp contMDiff_subtypeVal
  have hsnd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n (fun p : U ↦ p.val.2) :=
    contMDiff_snd.comp contMDiff_subtypeVal
  simp only [acousticalToMinkowski_apply]
  exact (contMDiff_const.mul hfst).prodMk_space (hsnd.sub (hfst.smul contMDiff_const))

/-- The differential of `(t, x) ↦ (c t, x - t v)` is the same linear map, applied to the time and
space components of a tangent vector. -/
theorem mfderiv_acousticalToMinkowski_apply (p : U) (w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) (fun p : U ↦ acousticalToMinkowski c hc v p) p w =
      acousticalToMinkowski c hc v (openTangentSpaceModelSpaceEquiv p w) := by
  rw [mfderiv_comp_subtypeVal_prod_apply w,
    ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.coe_coe]

/-- The differential of `(t, x) ↦ (c t, x - t v)` is invertible. -/
theorem isInvertible_mfderiv_acousticalToMinkowski (p : U) :
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E)
      (fun p : U ↦ acousticalToMinkowski c hc v p) p).IsInvertible :=
  isInvertible_mfderiv_comp_subtypeVal_prod
    ⟨acousticalToMinkowski c hc v, (acousticalToMinkowski c hc v).fderiv.symm⟩

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (k : ℕ∞ω) (U : Opens (ℝ × E)) (c : ℝ) (hc : c ≠ 0) (v : E)

/-- The **acoustical metric of a uniform flow** of sound speed `c ≠ 0` and velocity `v` in a
Euclidean space `E`, on an open subset `U` of `ℝ × E`: the metric `-c² dt² + |dx - v dt|²`. -/
def uniformAcousticalMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) U k :=
  ((riemannianMetricVectorSpace E).ofLE le_top).acousticalMetric (c := fun _ ↦ c)
    (v := fun _ x ↦ (NormedSpace.fromTangentSpace x).symm v) contMDiffOn_const
    (contMDiffOn_const_velocity k U v) fun _ _ ↦ hc

/-- The time orientation `[∂_t + v]` of the acoustical metric of a uniform flow. -/
def uniformAcousticalTimeOrientation : (uniformAcousticalMetric k U c hc v).TimeOrientation :=
  ((riemannianMetricVectorSpace E).ofLE le_top).acousticalTimeOrientation (c := fun _ ↦ c)
    (v := fun _ x ↦ (NormedSpace.fromTangentSpace x).symm v) contMDiffOn_const
    (contMDiffOn_const_velocity k U v) fun _ _ ↦ hc

/-- The acoustical metric of a uniform flow is the acoustical metric over the Euclidean metric of
`E`, for constant sound speed and velocity. -/
theorem uniformAcousticalMetric_def :
    uniformAcousticalMetric k U c hc v =
      ((riemannianMetricVectorSpace E).ofLE le_top).acousticalMetric (c := fun _ ↦ c)
        (v := fun _ x ↦ (NormedSpace.fromTangentSpace x).symm v) contMDiffOn_const
        (contMDiffOn_const_velocity k U v) fun _ _ ↦ hc :=
  (rfl)

/-- The time orientation of a uniform flow is that of the acoustical metric over the Euclidean
metric of `E`, transported along `uniformAcousticalMetric_def`. -/
theorem uniformAcousticalTimeOrientation_def :
    uniformAcousticalTimeOrientation k U c hc v =
      (uniformAcousticalMetric_def k U c hc v).symm ▸
        ((riemannianMetricVectorSpace E).ofLE le_top).acousticalTimeOrientation (c := fun _ ↦ c)
          (v := fun _ x ↦ (NormedSpace.fromTangentSpace x).symm v) contMDiffOn_const
          (contMDiffOn_const_velocity k U v) fun _ _ ↦ hc :=
  (rfl)

variable {k U c v}

/-- The acoustical metric of a uniform flow pairs `(a, X)` and `(b, Y)` to
`-c² a b + ⟪X - a v, Y - b v⟫`. -/
theorem uniformAcousticalMetric_apply (p : U) (u w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    uniformAcousticalMetric k U c hc v p u w =
      LinearMap.BilinForm.acousticalForm (innerₗ E) c v (openTangentSpaceModelSpaceEquiv p u)
        (openTangentSpaceModelSpaceEquiv p w) := by
  rw [uniformAcousticalMetric, ContMDiffRiemannianMetric.acousticalMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    LinearMap.BilinForm.acousticalForm_apply, openTangentSpaceModelSpaceEquiv_apply,
    openTangentSpaceModelSpaceEquiv_apply, innerₗ_apply_apply]
  simp only [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- The acoustical metric of a uniform flow, evaluated on vectors given by their components in
`ℝ × E`, is the acoustical form. -/
@[simp]
theorem uniformAcousticalMetric_apply_symm (p : U) (u w : ℝ × E) :
    uniformAcousticalMetric k U c hc v p ((openTangentSpaceModelSpaceEquiv p).symm u)
        ((openTangentSpaceModelSpaceEquiv p).symm w) =
      LinearMap.BilinForm.acousticalForm (innerₗ E) c v u w := by
  rw [uniformAcousticalMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **The acoustical metric of a uniform flow is flat**: it is the pullback of the Minkowski metric
along the linear isomorphism `(t, x) ↦ (c t, x - t v)`. -/
theorem minkowskiMetric_mfderiv_acousticalToMinkowski (p : U)
    (u w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    minkowskiMetric E k (acousticalToMinkowski c hc v p)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) (fun p : U ↦ acousticalToMinkowski c hc v p) p u)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) (fun p : U ↦ acousticalToMinkowski c hc v p) p w) =
      uniformAcousticalMetric k U c hc v p u w := by
  rw [mfderiv_acousticalToMinkowski_apply, mfderiv_acousticalToMinkowski_apply,
    uniformAcousticalMetric_apply, LinearMap.BilinForm.acousticalForm_innerₗ]
  refine (minkowskiMetric_apply _ _ _).trans ?_
  simp only [acousticalToMinkowski_apply, LinearMap.BilinForm.comp_apply, acousticalFrame_apply]

omit [FiniteDimensional ℝ E] in
/-- The square of `X - a v` for the Euclidean metric is `‖X - a v‖²`. -/
private theorem riemannianMetricVectorSpace_inner_sub_smul_self (x : E) (a : ℝ)
    (X : TangentSpace 𝓘(ℝ, E) x) :
    (riemannianMetricVectorSpace E).inner x
        (X - a • (NormedSpace.fromTangentSpace x).symm v)
        (X - a • (NormedSpace.fromTangentSpace x).symm v) =
      ‖NormedSpace.fromTangentSpace x X - a • v‖ ^ 2 := by
  rw [riemannianMetricVectorSpace_inner, real_inner_self_eq_norm_sq, map_sub, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

/-- A vector is future-directed causal for the uniform flow exactly when its time component `a` is
positive and `‖X - a v‖ ≤ |c| a`. -/
theorem isFutureCausal_uniformAcousticalTimeOrientation_iff {p : U}
    {w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (uniformAcousticalTimeOrientation k U c hc v).IsFutureCausal w ↔
      0 < (openTangentSpaceModelSpaceEquiv p w).1 ∧
        ‖(openTangentSpaceModelSpaceEquiv p w).2 -
            (openTangentSpaceModelSpaceEquiv p w).1 • v‖ ^ 2 ≤
          (c * (openTangentSpaceModelSpaceEquiv p w).1) ^ 2 := by
  rw [openTangentSpaceModelSpaceEquiv_apply]
  refine (ContMDiffRiemannianMetric.isFutureCausal_acousticalTimeOrientation_iff ..).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner_sub_smul_self]

/-- A vector is future-directed timelike for the uniform flow exactly when its time component `a` is
positive and `‖X - a v‖ < |c| a`. -/
theorem isFutureTimelike_uniformAcousticalTimeOrientation_iff {p : U}
    {w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (uniformAcousticalTimeOrientation k U c hc v).IsFutureTimelike w ↔
      0 < (openTangentSpaceModelSpaceEquiv p w).1 ∧
        ‖(openTangentSpaceModelSpaceEquiv p w).2 -
            (openTangentSpaceModelSpaceEquiv p w).1 • v‖ ^ 2 <
          (c * (openTangentSpaceModelSpaceEquiv p w).1) ^ 2 := by
  rw [openTangentSpaceModelSpaceEquiv_apply]
  refine (ContMDiffRiemannianMetric.isFutureTimelike_acousticalTimeOrientation_iff ..).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner_sub_smul_self]

/-- **The isometry preserves time orientations**: for `c > 0`, the time orientation `[∂_t + v]` of a
uniform flow is the pullback of the time orientation `[∂_t]` of Minkowski space along
`(t, x) ↦ (c t, x - t v)`. -/
theorem uniformAcousticalTimeOrientation_eq_pullback (hc' : 0 < c) :
    uniformAcousticalTimeOrientation k U c hc v =
      (minkowskiTimeOrientation E k).pullback (contMDiff_acousticalToMinkowski hc)
        (isInvertible_mfderiv_acousticalToMinkowski hc)
        (minkowskiMetric_mfderiv_acousticalToMinkowski hc) := by
  refine (LorentzianMetric.TimeOrientation.eq_pullback_iff ..).mpr fun p w hw ↦ ?_
  obtain ⟨ha, hw⟩ := (isFutureTimelike_uniformAcousticalTimeOrientation_iff hc).mp hw
  rw [isFutureTimelike_minkowskiTimeOrientation_iff, mfderiv_acousticalToMinkowski_apply,
    acousticalToMinkowski_apply]
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hc' ha).le hw

/-- **Plane sound fronts.** The vector `∂_t + v + c e` pairs with `(a, X)` to
`c (⟪e, X⟫ - (⟪e, v⟫ + c) a)`. So it is orthogonal exactly to the vectors tangent to the hyperplanes
`⟪e, x⟫ = (⟪e, v⟫ + c) t + const`. For a unit vector `e` it is itself one of them, by
`isNull_uniformAcousticalMetric_symm_mk_one_add_smul`. -/
theorem uniformAcousticalMetric_apply_symm_mk_one_add_smul (p : U) (e : E)
    (w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    uniformAcousticalMetric k U c hc v p
        ((openTangentSpaceModelSpaceEquiv p).symm ((1, v + c • e) : ℝ × E)) w =
      c * (⟪e, (openTangentSpaceModelSpaceEquiv p w).2⟫_ℝ -
        (⟪e, v⟫_ℝ + c) * (openTangentSpaceModelSpaceEquiv p w).1) := by
  rw [uniformAcousticalMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.BilinForm.acousticalForm_apply]
  simp only [one_mul, one_smul, add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_right]
  ring

/-- The normal `∂_t + v + c e` of a plane sound front is a null vector. -/
theorem isNull_uniformAcousticalMetric_symm_mk_one_add_smul (p : U) {e : E} (he : ‖e‖ = 1) :
    (uniformAcousticalMetric k U c hc v p).toBilinForm.IsNull
      ((openTangentSpaceModelSpaceEquiv p).symm ((1, v + c • e) : ℝ × E)) := by
  rw [LinearMap.BilinForm.isNull_iff, ContinuousLinearMap.toBilinForm_apply,
    uniformAcousticalMetric_apply_symm_mk_one_add_smul, ContinuousLinearEquiv.apply_symm_apply,
    map_ne_zero_iff _ (openTangentSpaceModelSpaceEquiv p).symm.injective]
  refine ⟨?_, fun h ↦ one_ne_zero congr(Prod.fst $h)⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-! ### Checks: a supersonic flow on the line -/

/-- For `c = 1` and `v = 2` on the line, the coordinate vector `∂_t` is not causal: its square is
`3`. -/
example (p : (⊤ : Opens (ℝ × ℝ))) :
    uniformAcousticalMetric k ⊤ 1 one_ne_zero (2 : ℝ) p
        ((openTangentSpaceModelSpaceEquiv p).symm ((1, 0) : ℝ × ℝ))
        ((openTangentSpaceModelSpaceEquiv p).symm ((1, 0) : ℝ × ℝ)) = 3 := by
  rw [uniformAcousticalMetric_apply_symm]
  norm_num

/-- For `c = 1` and `v = 2` on the line, the vector `∂_t + 2 ∂_x` is future-directed timelike. -/
example (p : (⊤ : Opens (ℝ × ℝ))) :
    (uniformAcousticalTimeOrientation k ⊤ 1 one_ne_zero (2 : ℝ)).IsFutureTimelike
      ((openTangentSpaceModelSpaceEquiv p).symm ((1, 2) : ℝ × ℝ)) := by
  rw [isFutureTimelike_uniformAcousticalTimeOrientation_iff,
    ContinuousLinearEquiv.apply_symm_apply]
  norm_num

end TauCeti.Manifold
