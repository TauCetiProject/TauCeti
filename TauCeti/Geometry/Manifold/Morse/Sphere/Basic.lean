/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.InnerProductSpace.Hemisphere
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Sphere.Connected

/-!
# The height function on the unit sphere is a Morse function

The height function `x ↦ ⟪x, v⟫` on the unit sphere of an `(n + 1)`-dimensional real inner product
space, for a unit vector `v`, is the standard first example of a Morse function: it is smooth, its
only critical points are the north pole `v` and the south pole `-v`, and these are nondegenerate,
of Morse index `n` and `0` respectively. Morse homology reads the homology of the sphere off this
function, one generator in degree `0` and one in degree `n`, so it is the first test case for a
Morse complex.

The manifold structure on the sphere is Mathlib's, charted by stereographic projection. In the
chart centred at the north pole `v`, which projects from `-v`, the height function is the explicit
rational function `stereographicHeight w = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)` of the chart coordinate
`w`. Its Hessian at the origin is minus the inner product, which is what makes `v` a nondegenerate
critical point of index `n`. The chart centred at `-v` sees the negative of the same function, so
the south pole is a nondegenerate critical point of index `0`. The critical points are located
through the manifold derivative: the differential of the height function at `x` is the inner
product with `v` restricted to the tangent space `(ℝ ∙ x)ᗮ`, which vanishes exactly when `v` is a
multiple of `x`.

## Main declarations

* `TauCeti.stereographicHeight`: the height function in the stereographic chart at the north pole,
  with `TauCeti.isNondegenerateCriticalPoint_stereographicHeight_zero` and
  `TauCeti.morseIndex_stereographicHeight_zero` computing its Morse data at the origin, and
  `TauCeti.neg_stereographicHeight_le_iff` and `TauCeti.neg_stereographicHeight_eq_iff`
  describing the sublevels `{w | -stereographicHeight w ≤ a}` and levels for `-1 ≤ a < 1` of its
  negation, the height read in the chart centred at the south pole, as closed balls and spheres.
* `TauCeti.sphereCapRadius c`: for `-1 ≤ c < 1`, the radius `√(4 (1 + c) / (1 - c))` of the
  stereographic image of the cap `{x | ⟪p, x⟫ ≤ c}`, with `TauCeti.norm_le_sphereCapRadius_iff`,
  `TauCeti.sphereCapRadius_lt_norm_iff` and `TauCeti.norm_lt_sphereCapRadius_iff` comparing it with
  the norm of a chart coordinate.
* `TauCeti.sphereHeight`: the height function on the unit sphere in the direction of a unit vector.
* `TauCeti.sphereHeight_unitSphereEquiv`: a linear isometry fixing `v` preserves the height.
* `TauCeti.sphereHeight_comp_extChartAt_symm`: in the preferred chart at the north pole it is
  `stereographicHeight`.
* `TauCeti.inner_stereographic'_symm`: inverse stereographic projection from `p` sends `w` to a
  point at height `(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)` along `p`; so
  (`TauCeti.inner_stereographic'_symm_le_iff`, `TauCeti.lt_inner_stereographic'_symm_iff`,
  `TauCeti.le_inner_stereographic'_symm_iff`) the caps `{x | ⟪p, x⟫ ≤ c}` and their complements
  are read in it as balls of radius `TauCeti.sphereCapRadius c` and their complements.
* `TauCeti.stereographic_symm_image_closedBall` and `TauCeti.stereographic_symm_image_sphere`: for
  `-1 ≤ a < 1`, in the stereographic coordinates from the north pole the polar cap `{h ≤ a}` and
  the parallel `{h = a}` are a closed round ball and its boundary sphere about the origin.
* `TauCeti.interior_setOf_sphereHeight_le`: for `-1 < a < 1`, the interior of the closed polar
  cap `{h ≤ a}` is the open polar cap `{h < a}`.
* `TauCeti.mvfderiv_sphereHeight_eq_zero_iff` and `TauCeti.mfderiv_sphereHeight_eq_zero_iff`: its
  critical points are the two poles.
* `TauCeti.sphereHeight_lt_self` and `TauCeti.sphereHeight_neg_lt`: the north pole is its strict
  global maximum and the south pole its strict global minimum.
* `TauCeti.isMorse_sphereHeight`: the height function is a Morse function.
* `TauCeti.manifoldMorseIndex_sphereHeight_self` and
  `TauCeti.manifoldMorseIndex_sphereHeight_neg`: the north pole has index `n` and the south pole
  has index `0`.
* `TauCeti.criticalPoints_sphereHeight`: the critical points of the height function are the poles.
* `TauCeti.boolEquivCriticalPointsSphereHeight`: the two poles, indexed by `Bool`.
* `TauCeti.totalCriticalCount_sphereHeight`: so it has exactly two critical points.
* `TauCeti.criticalCount_sphereHeight`: it has one critical point of index `n` and one of index
  `0`.
* `TauCeti.sphereHeight_mem_Ioo_iff`: the height lies in `(-1, 1)` exactly off the poles.
* `TauCeti.range_sphereHeight`: in positive dimension the height function takes exactly the values
  in `[-1, 1]`.
* `TauCeti.isRegularValue_sphereHeight`: every value other than `±1` is a regular value.
* `TauCeti.ncard_setOf_sphereHeight_eq_zero`: the equator of the circle has two points.
* `TauCeti.infinite_setOf_sphereHeight_eq_zero`: the equator of a sphere of dimension at least `2`
  is infinite.
* `TauCeti.isConnected_setOf_sphereHeight_eq`: on a sphere of dimension at least `2` every level of
  the height function is connected.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
-/

public section

open Function Metric Module Set
open scoped ContDiff Gradient InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

/-! ### The height function in the stereographic chart -/

section Model

variable {F : Type*} [NormedAddCommGroup F]

/-- The height function of the unit sphere, read in the stereographic chart centred at the north
pole: the point with chart coordinate `w` has height `(4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)`. -/
def stereographicHeight (w : F) : ℝ :=
  (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4)

@[simp]
theorem stereographicHeight_apply (w : F) :
    stereographicHeight w = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) :=
  (rfl)

/-- The chart height function decreases with the norm of the chart coordinate. -/
theorem stereographicHeight_le_stereographicHeight {u w : F} (h : ‖u‖ ≤ ‖w‖) :
    stereographicHeight w ≤ stereographicHeight u := by
  rw [stereographicHeight_apply, stereographicHeight_apply,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg u) h 2]

/-- For `-1 ≤ a < 1`, the negated chart height `-stereographicHeight w`, which is the height read in
the chart centred at the south pole (projecting from the north pole), is at most `a` exactly on the
closed ball of radius `√(4 (1 + a) / (1 - a))`. -/
theorem neg_stereographicHeight_le_iff {a : ℝ} (ha : -1 ≤ a) (ha' : a < 1) (w : F) :
    -stereographicHeight w ≤ a ↔ ‖w‖ ≤ √(4 * (1 + a) / (1 - a)) := by
  have h1 : 0 < 1 - a := by linarith
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  rw [stereographicHeight_apply, ← neg_div, div_le_iff₀ h4, Real.le_sqrt (norm_nonneg w)
    (div_nonneg (by linarith) h1.le), le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- For `-1 ≤ a < 1`, the negated chart height `-stereographicHeight w`, which is the height read in
the chart centred at the south pole (projecting from the north pole), equals `a` exactly on the
sphere of radius `√(4 (1 + a) / (1 - a))`. -/
theorem neg_stereographicHeight_eq_iff {a : ℝ} (ha : -1 ≤ a) (ha' : a < 1) (w : F) :
    -stereographicHeight w = a ↔ ‖w‖ = √(4 * (1 + a) / (1 - a)) := by
  have h1 : 0 < 1 - a := by linarith
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  rw [stereographicHeight_apply, ← neg_div, div_eq_iff h4.ne', eq_comm (a := ‖w‖),
    Real.sqrt_eq_iff_eq_sq (div_nonneg (by linarith) h1.le) (norm_nonneg w), div_eq_iff h1.ne']
  constructor <;> intro h <;> nlinarith

/-- For `-1 ≤ c < 1`, the radius `√(4 (1 + c) / (1 - c))` of the image of the closed cap
`{x | ⟪p, x⟫ ≤ c}` of the unit sphere under stereographic projection from `p`
(`TauCeti.inner_stereographic'_symm_le_iff`). -/
def sphereCapRadius (c : ℝ) : ℝ :=
  √(4 * (1 + c) / (1 - c))

theorem sphereCapRadius_def (c : ℝ) : sphereCapRadius c = √(4 * (1 + c) / (1 - c)) :=
  (rfl)

/-- The stereographic radius of a cap is nonnegative. -/
theorem sphereCapRadius_nonneg (c : ℝ) : 0 ≤ sphereCapRadius c := by
  rw [sphereCapRadius_def]
  positivity

/-- The stereographic radius of a cap with `-1 < c < 1` is positive. -/
theorem sphereCapRadius_pos {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) : 0 < sphereCapRadius c := by
  rw [sphereCapRadius_def]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- For `-1 ≤ c < 1`, a point `w` has `‖w‖ ≤ sphereCapRadius c` exactly when
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) ≤ c`. -/
theorem norm_le_sphereCapRadius_iff {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c < 1) (w : F) :
    ‖w‖ ≤ sphereCapRadius c ↔ (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) ≤ c := by
  rw [sphereCapRadius_def, ← neg_stereographicHeight_le_iff hc₁ hc₂ w, stereographicHeight_apply,
    ← neg_div, neg_sub]

/-- For `-1 ≤ c < 1`, a point `w` has `sphereCapRadius c < ‖w‖` exactly when
`c < (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)`. -/
theorem sphereCapRadius_lt_norm_iff {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c < 1) (w : F) :
    sphereCapRadius c < ‖w‖ ↔ c < (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  rw [← not_le, norm_le_sphereCapRadius_iff hc₁ hc₂, not_le]

/-- For `c < 1`, a point `w` has `‖w‖ < sphereCapRadius c` exactly when
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) < c`. -/
theorem norm_lt_sphereCapRadius_iff {c : ℝ} (hc₂ : c < 1) (w : F) :
    ‖w‖ < sphereCapRadius c ↔ (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) < c := by
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have h1c : 0 < 1 - c := by linarith
  rw [div_lt_iff₀ h4, sphereCapRadius_def, Real.lt_sqrt (by positivity), lt_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

variable [InnerProductSpace ℝ F]

/-- The chart height function is smooth. -/
theorem contDiff_stereographicHeight {n : WithTop ℕ∞} :
    ContDiff ℝ n (stereographicHeight (F := F)) :=
  ContDiff.div (contDiff_const.sub (contDiff_norm_sq ℝ)) ((contDiff_norm_sq ℝ).add contDiff_const)
    fun _ ↦ by positivity

/-- The derivative of the chart height function. -/
theorem hasFDerivAt_stereographicHeight (w : F) :
    HasFDerivAt stereographicHeight ((-16 / (‖w‖ ^ 2 + 4) ^ 2) • innerSL ℝ w) w := by
  have hq : HasFDerivAt (fun x : F ↦ ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h4 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hg : HasDerivAt (fun s : ℝ ↦ (4 - s) / (s + 4)) (-8 / (‖w‖ ^ 2 + 4) ^ 2) (‖w‖ ^ 2) := by
    refine (((hasDerivAt_id (‖w‖ ^ 2)).const_sub 4).div ((hasDerivAt_id (‖w‖ ^ 2)).add_const 4)
      h4).congr_deriv ?_
    simp only [id]
    ring
  refine (hg.comp_hasFDerivAt w hq).congr_fderiv ?_
  ext y
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_smul, add_apply]
  ring

/-- The Fréchet derivative of the chart height function at `w` is `-16 / (‖w‖ ^ 2 + 4) ^ 2` times
the inner product with `w`. -/
theorem fderiv_stereographicHeight (w : F) :
    fderiv ℝ stereographicHeight w = (-16 / (‖w‖ ^ 2 + 4) ^ 2) • innerSL ℝ w :=
  (hasFDerivAt_stereographicHeight w).fderiv

variable [CompleteSpace F]

/-- The gradient of the chart height function. -/
theorem hasGradientAt_stereographicHeight (w : F) :
    HasGradientAt stereographicHeight ((-16 / (‖w‖ ^ 2 + 4) ^ 2) • w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_stereographicHeight w).congr_fderiv ?_
  ext y
  simp

/-- The gradient of the chart height function at `w` is `-16 / (‖w‖ ^ 2 + 4) ^ 2` times `w`. -/
theorem gradient_stereographicHeight (w : F) :
    ∇ stereographicHeight w = (-16 / (‖w‖ ^ 2 + 4) ^ 2) • w :=
  (hasGradientAt_stereographicHeight w).gradient

/-- The origin is a critical point of the chart height function. -/
@[simp]
theorem gradient_stereographicHeight_zero : ∇ stereographicHeight (0 : F) = 0 := by
  simp [gradient_stereographicHeight]

/-- The Hessian of the chart height function at the origin is minus the identity. -/
theorem hasFDerivAt_gradient_stereographicHeight_zero :
    HasFDerivAt (∇ stereographicHeight) (-ContinuousLinearMap.id ℝ F) (0 : F) := by
  have hfun : ∇ stereographicHeight = fun w : F ↦ (-16 * ((‖w‖ ^ 2 + 4) ^ 2)⁻¹) • w :=
    funext fun w ↦ by rw [gradient_stereographicHeight, div_eq_mul_inv]
  have hd : DifferentiableAt ℝ (fun w : F ↦ (‖w‖ ^ 2 + 4) ^ 2) 0 :=
    ((((contDiff_norm_sq ℝ (E := F) (n := 1)).differentiable one_ne_zero) 0).add_const 4).pow 2
  have hc : DifferentiableAt ℝ (fun w : F ↦ -16 * ((‖w‖ ^ 2 + 4) ^ 2)⁻¹) 0 :=
    (hd.inv (by norm_num)).const_mul (-16)
  rw [hfun]
  refine (hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : F))).congr_fderiv ?_
  ext y
  norm_num

/-- The Hessian operator of the chart height function at the origin is minus the identity. -/
theorem hessianOperator_stereographicHeight_zero :
    hessianOperator stereographicHeight (0 : F) = -ContinuousLinearMap.id ℝ F :=
  (ContDiffAt.hasFDerivAt_gradient contDiff_stereographicHeight.contDiffAt).unique
    hasFDerivAt_gradient_stereographicHeight_zero

omit [CompleteSpace F] in
/-- The second derivative of the chart height function at the origin is minus the inner
product. -/
theorem fderiv_fderiv_stereographicHeight_zero :
    fderiv ℝ (fderiv ℝ stereographicHeight) (0 : F) = -innerSL ℝ := by
  have hfun : fderiv ℝ stereographicHeight =
      fun w : F ↦ (-16 * ((‖w‖ ^ 2 + 4) ^ 2)⁻¹) • innerSL ℝ w :=
    funext fun w ↦ by rw [fderiv_stereographicHeight, div_eq_mul_inv]
  have hd : DifferentiableAt ℝ (fun w : F ↦ (‖w‖ ^ 2 + 4) ^ 2) 0 :=
    ((((contDiff_norm_sq ℝ (E := F) (n := 1)).differentiable one_ne_zero) 0).add_const 4).pow 2
  have hc : DifferentiableAt ℝ (fun w : F ↦ -16 * ((‖w‖ ^ 2 + 4) ^ 2)⁻¹) 0 :=
    (hd.inv (by norm_num)).const_mul (-16)
  rw [hfun]
  refine (hc.hasFDerivAt.smul (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).hasFDerivAt).fderiv.trans ?_
  ext w y
  norm_num

omit [CompleteSpace F] in
/-- The Hessian quadratic form of the chart height function at the origin is minus the squared
norm. -/
theorem hessianQuadraticForm_stereographicHeight_zero (w : F) :
    hessianQuadraticForm stereographicHeight 0 w = -‖w‖ ^ 2 := by
  simp only [hessianQuadraticForm_apply, fderiv_fderiv_stereographicHeight_zero,
    neg_apply, neg_inj]
  exact real_inner_self_eq_norm_sq w

/-- The origin is a nondegenerate critical point of the chart height function. -/
theorem isNondegenerateCriticalPoint_stereographicHeight_zero :
    IsNondegenerateCriticalPoint stereographicHeight (0 : F) := by
  rw [isNondegenerateCriticalPoint_iff_gradient, hessianOperator_stereographicHeight_zero]
  refine ⟨contDiff_stereographicHeight.contDiffAt, gradient_stereographicHeight_zero, ?_⟩
  have h : -ContinuousLinearMap.id ℝ F = (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F) := by
    ext y
    simp
  rw [h]
  exact ContinuousLinearMap.isInvertible_equiv

omit [CompleteSpace F] in
/-- The Morse index of the chart height function at the origin is the dimension of the chart
space. -/
theorem morseIndex_stereographicHeight_zero [FiniteDimensional ℝ F] :
    morseIndex stereographicHeight (0 : F) = finrank ℝ F := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [← neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank]
  intro w hw
  rw [neg_apply, hessianQuadraticForm_stereographicHeight_zero, neg_neg]
  positivity

end Model

/-! ### The height function on the sphere -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The **height function** on the unit sphere in the direction of the unit vector `v`: the inner
product with `v`. It is the standard Morse function on the sphere, with the poles `v` and `-v` as
its only critical points. -/
def sphereHeight (v x : sphere (0 : E) 1) : ℝ :=
  ⟪(x : E), (v : E)⟫

@[simp]
theorem sphereHeight_apply (v x : sphere (0 : E) 1) : sphereHeight v x = ⟪(x : E), (v : E)⟫ :=
  (rfl)

/-- The height function is the inner product with `v` composed with the inclusion of the sphere. -/
theorem sphereHeight_eq_innerSL_comp (v : sphere (0 : E) 1) :
    sphereHeight v = innerSL ℝ (v : E) ∘ ((↑) : sphere (0 : E) 1 → E) := by
  funext x
  simp [real_inner_comm]

/-- On the unit circle of `ℂ`, the height function in the direction of `1` is the real part. -/
theorem sphereHeight_one_apply (z : sphere (0 : ℂ) 1) : sphereHeight 1 z = (z : ℂ).re := by
  simp [sphereHeight_apply, Metric.unitSphere.coe_one, Complex.inner]

/-- Reversing the direction negates the height function. -/
@[simp]
theorem sphereHeight_neg (v : sphere (0 : E) 1) : sphereHeight (-v) = -sphereHeight v := by
  funext x
  simp

/-- A linear isometry fixing `v` preserves the height in the direction `v`. -/
theorem sphereHeight_unitSphereEquiv {e : E ≃ₗᵢ[ℝ] E} {v : sphere (0 : E) 1}
    (he : e (v : E) = v) (x : sphere (0 : E) 1) :
    sphereHeight v (e.unitSphereEquiv x) = sphereHeight v x := by
  rw [sphereHeight_apply, sphereHeight_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  nth_rw 1 [← he]
  exact e.inner_map_map _ _

/-- The height function is smooth. -/
theorem contMDiff_sphereHeight {m : WithTop ℕ∞} (v : sphere (0 : E) 1) :
    ContMDiff (𝓡 n) 𝓘(ℝ) m (sphereHeight v) := by
  rw [sphereHeight_eq_innerSL_comp]
  exact (innerSL ℝ (v : E)).contMDiff.comp contMDiff_coe_sphere

/-- The critical points of the height function are exactly the north and south poles. -/
@[simp]
theorem mvfderiv_sphereHeight_eq_zero_iff (v x : sphere (0 : E) 1) :
    mvfderiv (𝓡 n) (sphereHeight v) x = 0 ↔ x = v ∨ x = -v := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
    (contMDiff_coe_sphere (m := 1) (n := n) x).mdifferentiableAt one_ne_zero
  -- The differential is the inner product with `v` composed with the differential of the
  -- inclusion, whose range is `(ℝ ∙ x)ᗮ`; it vanishes exactly when `v ∈ (ℝ ∙ x)ᗮᗮ = ℝ ∙ x`.
  rw [sphereHeight_eq_innerSL_comp,
    mvfderiv_comp x (((innerSL ℝ (v : E)).contMDiffAt (n := 1)).mdifferentiableAt one_ne_zero)
      hcoe, mvfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv, eq_comm (a := x) (b := v), eq_comm (a := x) (b := -v),
    neg_eq_iff_eq_neg, ← coe_mem_span_singleton_iff one_ne_zero (x := v) (p := x),
    ← Submodule.orthogonal_orthogonal (ℝ ∙ (x : E)), ← range_mvfderiv_subtypeVal (n := n) x,
    Submodule.mem_orthogonal']
  simp only [mvfderiv, ContinuousLinearMap.comp_assoc, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h u
    simpa using congrArg (fun L ↦ L u) h
  · intro h
    ext u
    simpa using h u

/-- The critical points of the height function, stated with `mfderiv`, are the two poles. -/
@[simp]
theorem mfderiv_sphereHeight_eq_zero_iff (v x : sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) x = 0 ↔ x = v ∨ x = -v := by
  rw [← mvfderiv_eq_zero_iff, mvfderiv_sphereHeight_eq_zero_iff]

/-- The north pole is the strict global maximum of the height function. -/
theorem sphereHeight_lt_self {v x : sphere (0 : E) 1} (hx : x ≠ v) :
    sphereHeight v x < sphereHeight v v := by
  have hvn : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  simpa [real_inner_self_eq_norm_sq, hvn] using
    (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere x) hvn).2
      (Subtype.coe_injective.ne hx)

/-- The south pole is the strict global minimum of the height function. -/
theorem sphereHeight_neg_lt {v x : sphere (0 : E) 1} (hx : x ≠ -v) :
    sphereHeight v (-v) < sphereHeight v x := by
  simpa only [sphereHeight_neg, Pi.neg_apply, neg_lt_neg_iff] using
    sphereHeight_lt_self (v := -v) hx

/-- The height of the north pole is `1`. -/
theorem sphereHeight_self (v : sphere (0 : E) 1) : sphereHeight v v = 1 := by
  simp [norm_eq_of_mem_sphere]

/-- The height of the south pole is `-1`. -/
theorem sphereHeight_neg_self (v : sphere (0 : E) 1) : sphereHeight v (-v) = -1 := by
  simp [inner_neg_left, norm_eq_of_mem_sphere]

/-- The height function is at most `1`, its value at the north pole. -/
theorem sphereHeight_le_one (v x : sphere (0 : E) 1) : sphereHeight v x ≤ 1 :=
  real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere v)

/-- The height function is at least `-1`, its value at the south pole. -/
theorem neg_one_le_sphereHeight (v x : sphere (0 : E) 1) : -1 ≤ sphereHeight v x :=
  neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere v)

/-- The north pole is the only point of height `1`. -/
theorem sphereHeight_eq_one_iff {v x : sphere (0 : E) 1} : sphereHeight v x = 1 ↔ x = v := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun h ↦ h ▸ sphereHeight_self v⟩
  have hlt := sphereHeight_lt_self hx
  rw [h, sphereHeight_self] at hlt
  exact lt_irrefl _ hlt

/-- The south pole is the only point of height `-1`. -/
theorem sphereHeight_eq_neg_one_iff {v x : sphere (0 : E) 1} :
    sphereHeight v x = -1 ↔ x = -v := by
  rw [← neg_eq_iff_eq_neg, ← Pi.neg_apply, ← sphereHeight_neg, sphereHeight_eq_one_iff]

/-- The height of a point lies strictly between `-1` and `1` exactly when the point is neither
pole. -/
theorem sphereHeight_mem_Ioo_iff {v x : sphere (0 : E) 1} :
    sphereHeight v x ∈ Ioo (-1) 1 ↔ x ≠ v ∧ x ≠ -v := by
  rw [mem_Ioo, (neg_one_le_sphereHeight v x).lt_iff_ne', (sphereHeight_le_one v x).lt_iff_ne,
    Ne, Ne, sphereHeight_eq_neg_one_iff, sphereHeight_eq_one_iff, and_comm]

/-- In positive dimension the height function takes exactly the values in `[-1, 1]`. In dimension
`0` the sphere consists of the two poles, and the range is `{-1, 1}`. -/
theorem range_sphereHeight (hn : 0 < n) (v : sphere (0 : E) 1) :
    range (sphereHeight v) = Icc (-1) 1 := by
  refine (range_subset_iff.2 fun x ↦
    mem_Icc.2 ⟨neg_one_le_sphereHeight v x, sphereHeight_le_one v x⟩).antisymm fun r hr ↦ ?_
  obtain ⟨y, hy, hyr⟩ := (isConnected_sphere_of_one_le (E := E) hn).isPreconnected
    |>.intermediate_value (f := fun y : E ↦ ⟪y, (v : E)⟫) (-v).property v.property
    (continuous_id.inner continuous_const).continuousOn
    (by simpa only [← sphereHeight_apply, sphereHeight_neg_self, sphereHeight_self] using hr)
  exact ⟨⟨y, hy⟩, hyr⟩

omit [Fact (finrank ℝ E = n + 1)] in
/-- If the unit vectors `u` and `v` are orthogonal, the height function in the direction `u`
vanishes at `v`. -/
theorem sphereHeight_eq_zero_of_inner_eq_zero {u v : sphere (0 : E) 1}
    (huv : ⟪(u : E), (v : E)⟫ = 0) : sphereHeight u v = 0 := by
  rw [sphereHeight_apply, real_inner_comm, huv]

omit [Fact (finrank ℝ E = n + 1)] in
/-- A point of the sphere whose components along the orthonormal vectors `u` and `v` have squares
summing to `1` lies in the plane spanned by `u` and `v`. -/
theorem coe_eq_sphereHeight_smul_add_sphereHeight_smul {u v : sphere (0 : E) 1}
    (huv : ⟪(u : E), (v : E)⟫ = 0) {x : sphere (0 : E) 1}
    (hx : sphereHeight u x ^ 2 + sphereHeight v x ^ 2 = 1) :
    (x : E) = sphereHeight u x • (u : E) + sphereHeight v x • (v : E) := by
  have hx1 : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hx1]
  simp only [sphereHeight_apply] at hx ⊢
  simp only [inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul, inner_smul_left,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere, huv, RCLike.conj_to_real]
  linear_combination -hx

/-- In the chart centred at the north pole `v`, the height function in the direction `v` is
`stereographicHeight`. -/
theorem sphereHeight_comp_chartAt_symm (v : sphere (0 : E) 1) :
    sphereHeight v ∘ (chartAt (EuclideanSpace ℝ (Fin n)) v).symm = stereographicHeight := by
  funext w
  simp only [comp_apply, sphereHeight_apply, stereographicHeight_apply, chartAt_sphere,
    stereographic'_symm_apply]
  set u : E := ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-v))).repr.symm w : E) with hu
  have hperp : ⟪u, (v : E)⟫ = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).1
      ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
        (ne_zero_of_mem_unit_sphere (-v))).repr.symm w).property
    rw [hu]
    simpa [coe_neg_sphere, inner_neg_right] using this
  have hnorm : ‖u‖ = ‖w‖ := by
    rw [hu, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  have hv : ⟪(v : E), (v : E)⟫ = 1 := by
    simp [norm_eq_of_mem_sphere]
  have h4 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  simp only [coe_neg_sphere, inner_add_left, inner_smul_left, inner_neg_left, hperp, hv, hnorm,
    RCLike.conj_to_real]
  field_simp
  ring

/-- In the preferred extended chart at the north pole `v`, the height function in the direction
`v` is `stereographicHeight`. -/
theorem sphereHeight_comp_extChartAt_symm (v : sphere (0 : E) 1) :
    sphereHeight v ∘ (extChartAt (𝓡 n) v).symm = stereographicHeight := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, comp_id, sphereHeight_comp_chartAt_symm]

/-- Inverse stereographic projection from `p` sends `w` to the point of the sphere at height
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)` along `p`. -/
theorem inner_stereographic'_symm (p : sphere (0 : E) 1) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(p : E), ((stereographic' n p).symm w : E)⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have h := congrFun (sphereHeight_comp_extChartAt_symm (n := n) (-p)) w
  rw [comp_apply, coe_extChartAt_sphere_symm, neg_neg, sphereHeight_apply, coe_neg_sphere,
    inner_neg_right, real_inner_comm, stereographicHeight_apply] at h
  rw [← neg_neg ⟪(p : E), ((stereographic' n p).symm w : E)⟫_ℝ, h]
  ring

variable {c : ℝ}

/-- For `-1 ≤ c < 1`, the inverse stereographic projection from `p` of a chart coordinate `w` lies
in the closed cap `⟪p, x⟫ ≤ c` exactly when `w` lies in the closed ball of radius
`sphereCapRadius c`. -/
theorem inner_stereographic'_symm_le_iff (hc₁ : -1 ≤ c) (hc₂ : c < 1) (p : sphere (0 : E) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(p : E), ((stereographic' n p).symm w : E)⟫_ℝ ≤ c ↔ ‖w‖ ≤ sphereCapRadius c := by
  rw [inner_stereographic'_symm, norm_le_sphereCapRadius_iff hc₁ hc₂]

/-- For `-1 ≤ c < 1`, a point of the sphere other than `p` lies in the open cap `c < ⟪p, x⟫`
exactly when its image under stereographic projection from `p` lies outside the closed ball of
radius `sphereCapRadius c`. -/
theorem lt_inner_stereographic'_symm_iff (hc₁ : -1 ≤ c) (hc₂ : c < 1) (p : sphere (0 : E) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    c < ⟪(p : E), ((stereographic' n p).symm w : E)⟫_ℝ ↔ sphereCapRadius c < ‖w‖ := by
  rw [← not_le, inner_stereographic'_symm_le_iff hc₁ hc₂, not_le]

/-- For `c < 1`, a point of the sphere other than `p` lies in the closed cap `c ≤ ⟪p, x⟫` exactly
when its image under stereographic projection from `p` lies outside the open ball of radius
`sphereCapRadius c`. -/
theorem le_inner_stereographic'_symm_iff (hc₂ : c < 1) (p : sphere (0 : E) 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    c ≤ ⟪(p : E), ((stereographic' n p).symm w : E)⟫_ℝ ↔ sphereCapRadius c ≤ ‖w‖ := by
  rw [inner_stereographic'_symm, ← not_lt, ← not_lt, norm_lt_sphereCapRadius_iff hc₂]

omit [Fact (finrank ℝ E = n + 1)] in
/-- Under the stereographic projection from the north pole `v`, the height function in the
direction `v` is `-stereographicHeight`. -/
theorem sphereHeight_stereographic_symm_apply (v : sphere (0 : E) 1) (w : (ℝ ∙ (v : E))ᗮ) :
    sphereHeight v ((stereographic (norm_eq_of_mem_sphere v)).symm w) = -stereographicHeight w := by
  have hw : ⟪(w : E), (v : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
  have hv : ⟪(v : E), (v : E)⟫ = 1 := by simp [norm_eq_of_mem_sphere]
  have h4 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [sphereHeight_apply, stereographicHeight_apply]
  simp only [coe_stereographic_symm_apply, inner_smul_left, inner_add_left, hw, hv,
    RCLike.conj_to_real]
  field_simp
  ring

/-- The sublevel `{h ≤ a}`, for `a < 1`, misses the north pole `v`, so it lies in the source of
the stereographic projection from `v`. -/
theorem sublevel_sphereHeight_subset_source (v : sphere (0 : E) 1) {a : ℝ} (ha' : a < 1) :
    {x | sphereHeight v x ≤ a} ⊆ (stereographic (norm_eq_of_mem_sphere v)).source := by
  intro x hx hxv
  rw [mem_singleton_iff] at hxv
  simp only [mem_ofPred_eq, hxv, Subtype.coe_eta, sphereHeight_self] at hx
  linarith

/-- The stereographic projection from the north pole `v` carries the sublevel `{h ≤ a}`, for
`a < 1`, onto the sublevel `{w | -stereographicHeight w ≤ a}` of the height read in the chart. -/
theorem image_stereographic_sublevel_sphereHeight (v : sphere (0 : E) 1) {a : ℝ}
    (ha' : a < 1) : stereographic (norm_eq_of_mem_sphere v) '' {x | sphereHeight v x ≤ a} =
      {w | -stereographicHeight w ≤ a} := by
  rw [OpenPartialHomeomorph.image_eq_target_inter_inv_preimage _
    (sublevel_sphereHeight_subset_source v ha')]
  ext w
  simp only [stereographic_target, univ_inter, mem_preimage, mem_ofPred_eq,
    sphereHeight_stereographic_symm_apply]

/-- For `-1 ≤ a < 1`, the stereographic projection from the north pole `v` carries the polar cap
`{h ≤ a}` onto the closed ball of radius `√(4 (1 + a) / (1 - a))` about the origin. -/
theorem image_stereographic_sublevel_sphereHeight_eq_closedBall (v : sphere (0 : E) 1) {a : ℝ}
    (ha : -1 ≤ a) (ha' : a < 1) :
    stereographic (norm_eq_of_mem_sphere v) '' {x | sphereHeight v x ≤ a} =
      closedBall 0 √(4 * (1 + a) / (1 - a)) := by
  rw [image_stereographic_sublevel_sphereHeight v ha']
  ext w
  rw [mem_ofPred_eq, neg_stereographicHeight_le_iff ha ha' w, mem_closedBall_zero_iff]

/-- For `-1 ≤ a < 1`, the inverse of the stereographic projection from the north pole `v` carries
the closed ball of radius `√(4 (1 + a) / (1 - a))` about the origin onto the polar cap
`{h ≤ a}`. -/
theorem stereographic_symm_image_closedBall (v : sphere (0 : E) 1) {a : ℝ} (ha : -1 ≤ a)
    (ha' : a < 1) :
    (stereographic (norm_eq_of_mem_sphere v)).symm '' closedBall 0 √(4 * (1 + a) / (1 - a)) =
      {x | sphereHeight v x ≤ a} := by
  rw [← image_stereographic_sublevel_sphereHeight_eq_closedBall v ha ha']
  exact (stereographic _).toPartialEquiv.symm_image_image_of_subset_source
    (sublevel_sphereHeight_subset_source v ha')

/-- For `-1 ≤ a < 1`, the inverse of the stereographic projection from the north pole `v` carries
the sphere of radius `√(4 (1 + a) / (1 - a))` about the origin onto the parallel `{h = a}`. -/
theorem stereographic_symm_image_sphere (v : sphere (0 : E) 1) {a : ℝ} (ha : -1 ≤ a)
    (ha' : a < 1) :
    (stereographic (norm_eq_of_mem_sphere v)).symm '' sphere 0 √(4 * (1 + a) / (1 - a)) =
      {x | sphereHeight v x = a} := by
  have hs : {x | sphereHeight v x = a} ⊆ (stereographic (norm_eq_of_mem_sphere v)).source :=
    fun x hx ↦ sublevel_sphereHeight_subset_source v ha' (le_of_eq hx)
  have himage : stereographic (norm_eq_of_mem_sphere v) '' {x | sphereHeight v x = a} =
      sphere 0 √(4 * (1 + a) / (1 - a)) := by
    rw [OpenPartialHomeomorph.image_eq_target_inter_inv_preimage _ hs]
    ext w
    simp only [stereographic_target, univ_inter, mem_preimage, mem_ofPred_eq,
      sphereHeight_stereographic_symm_apply, neg_stereographicHeight_eq_iff ha ha',
      mem_sphere_zero_iff_norm]
  rw [← himage]
  exact (stereographic _).toPartialEquiv.symm_image_image_of_subset_source hs

/-- For `-1 < a < 1`, the interior of the closed polar cap `{h ≤ a}` is the open polar cap
`{h < a}`: in the stereographic coordinates from the north pole `v`, it is the interior of a closed
round ball. -/
theorem interior_setOf_sphereHeight_le (v : sphere (0 : E) 1) {a : ℝ} (ha : -1 < a)
    (ha' : a < 1) : interior {x | sphereHeight v x ≤ a} = {x | sphereHeight v x < a} := by
  have he := isOpenEmbedding_stereographic_symm (norm_eq_of_mem_sphere v)
  have hR : √(4 * (1 + a) / (1 - a)) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
  -- Both sets miss `v`, so they lie in the range of the inverse projection, which is injective.
  have hrange : {x | sphereHeight v x ≤ a} ⊆ range (stereographic (norm_eq_of_mem_sphere v)).symm :=
    fun x hx ↦ by
      rw [range_stereographic_symm (norm_eq_of_mem_sphere v) v.property]
      exact sublevel_sphereHeight_subset_source v ha' hx
  rw [← preimage_eq_preimage' (interior_subset.trans hrange)
      ((ofPred_subset_ofPred.2 fun _ ↦ le_of_lt).trans hrange),
    he.isOpenMap.preimage_interior_eq_interior_preimage he.continuous,
    ← stereographic_symm_image_closedBall v ha.le ha', he.injective.preimage_image,
    interior_closedBall _ hR]
  ext w
  simp only [mem_ball_zero_iff, mem_preimage, mem_ofPred_eq, sphereHeight_stereographic_symm_apply,
    lt_iff_le_and_ne, ne_eq, neg_stereographicHeight_le_iff ha.le ha',
    neg_stereographicHeight_eq_iff ha.le ha']

/-- For `-1 < a < 1`, the complement of the interior of the closed polar cap `{h ≤ a}` is the
opposite closed polar cap `{h' ≤ -a}`, where `h'` is the height in the direction of `-v`. -/
theorem compl_interior_setOf_sphereHeight_le (v : sphere (0 : E) 1) {a : ℝ} (ha : -1 < a)
    (ha' : a < 1) :
    (interior {x | sphereHeight v x ≤ a})ᶜ = {x | sphereHeight (-v) x ≤ -a} := by
  rw [interior_setOf_sphereHeight_le v ha ha']
  ext x
  simp

/-- The north pole is a nondegenerate critical point of the height function. -/
theorem isManifoldNondegenerateCriticalPoint_sphereHeight_self (v : sphere (0 : E) 1) :
    IsManifoldNondegenerateCriticalPoint (𝓡 n) (sphereHeight v) v := by
  rw [isManifoldNondegenerateCriticalPoint_iff, sphereHeight_comp_extChartAt_symm,
    extChartAt_sphere_apply_self]
  exact isNondegenerateCriticalPoint_stereographicHeight_zero

/-- The south pole is a nondegenerate critical point of the height function. -/
theorem isManifoldNondegenerateCriticalPoint_sphereHeight_neg (v : sphere (0 : E) 1) :
    IsManifoldNondegenerateCriticalPoint (𝓡 n) (sphereHeight v) (-v) := by
  have h := (isManifoldNondegenerateCriticalPoint_sphereHeight_self (n := n) (-v)).neg
  rwa [sphereHeight_neg, neg_neg] at h

/-- **The height function on the sphere is a Morse function.** -/
theorem isMorse_sphereHeight (v : sphere (0 : E) 1) : IsMorse (𝓡 n) (sphereHeight v) := by
  refine isMorse_iff.2 ⟨contMDiff_sphereHeight v, fun x hx ↦ ?_⟩
  have hx' : mvfderiv (𝓡 n) (sphereHeight v) x = 0 := by
    rw [((contMDiff_sphereHeight (m := 1) v x).mdifferentiableAt one_ne_zero).mvfderiv,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    -- The two sides differ only in presenting the domain as a tangent space rather than as
    -- `EuclideanSpace ℝ (Fin n)`.
    exact hx
  rcases (mvfderiv_sphereHeight_eq_zero_iff v x).1 hx' with rfl | rfl
  · exact isManifoldNondegenerateCriticalPoint_sphereHeight_self x
  · exact isManifoldNondegenerateCriticalPoint_sphereHeight_neg _

/-- The Morse index of the height function at the north pole is `n`. -/
@[simp]
theorem manifoldMorseIndex_sphereHeight_self (v : sphere (0 : E) 1) :
    manifoldMorseIndex (𝓡 n) (sphereHeight v) v = n := by
  rw [manifoldMorseIndex_def, sphereHeight_comp_extChartAt_symm, extChartAt_sphere_apply_self,
    morseIndex_stereographicHeight_zero, finrank_euclideanSpace_fin]

/-- The Morse index of the height function at the south pole is `0`. -/
@[simp]
theorem manifoldMorseIndex_sphereHeight_neg (v : sphere (0 : E) 1) :
    manifoldMorseIndex (𝓡 n) (sphereHeight v) (-v) = 0 := by
  have h := (isManifoldNondegenerateCriticalPoint_sphereHeight_self (n := n)
    (-v)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  rw [manifoldMorseIndex_sphereHeight_self, sphereHeight_neg, neg_neg,
    finrank_euclideanSpace_fin] at h
  omega

/-- The critical points of the height function on the sphere are the north pole `v` and the south
pole `-v`. -/
@[simp]
theorem criticalPoints_sphereHeight (v : sphere (0 : E) 1) :
    criticalPoints (𝓡 n) (sphereHeight v) = {v, -v} := by
  ext x
  simp

/-- A point of the sphere is a critical point of the height function exactly when it is one of
the poles `v` and `-v`. -/
theorem mem_criticalPoints_sphereHeight_iff {v x : sphere (0 : E) 1} :
    x ∈ criticalPoints (𝓡 n) (sphereHeight v) ↔ x = v ∨ x = -v := by
  rw [criticalPoints_sphereHeight, mem_insert_iff, mem_singleton_iff]

/-- A critical point of the height function is either of the two critical points at the poles. -/
theorem eq_or_eq_of_mem_criticalPoints_sphereHeight {v : sphere (0 : E) 1}
    {p q : criticalPoints (𝓡 n) (sphereHeight v)} (hp : (p : sphere (0 : E) 1) = v)
    (hq : (q : sphere (0 : E) 1) = -v) (z : criticalPoints (𝓡 n) (sphereHeight v)) :
    z = p ∨ z = q :=
  (mem_criticalPoints_sphereHeight_iff.1 z.property).imp
    (fun hz ↦ Subtype.ext (hz.trans hp.symm)) fun hz ↦ Subtype.ext (hz.trans hq.symm)

/-- The critical point of the height function at the north pole has Morse index `n`. -/
theorem manifoldMorseIndex_sphereHeight_of_coe_eq_self {v : sphere (0 : E) 1}
    {p : criticalPoints (𝓡 n) (sphereHeight v)} (hp : (p : sphere (0 : E) 1) = v) :
    manifoldMorseIndex (𝓡 n) (sphereHeight v) p = n := by
  rw [hp, manifoldMorseIndex_sphereHeight_self]

/-- The critical point of the height function at the south pole has Morse index `0`. -/
theorem manifoldMorseIndex_sphereHeight_of_coe_eq_neg {v : sphere (0 : E) 1}
    {q : criticalPoints (𝓡 n) (sphereHeight v)} (hq : (q : sphere (0 : E) 1) = -v) :
    manifoldMorseIndex (𝓡 n) (sphereHeight v) q = 0 := by
  rw [hq, manifoldMorseIndex_sphereHeight_neg]

/-- The critical points of the height function, indexed by `Bool`: `true` is the north pole `v`
and `false` the south pole `-v`. -/
def boolEquivCriticalPointsSphereHeight (v : sphere (0 : E) 1) :
    Bool ≃ criticalPoints (𝓡 n) (sphereHeight v) :=
  Equiv.ofBijective (fun b ↦ if b then ⟨v, by simp⟩ else ⟨-v, by simp⟩) <| by
    have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
    refine ⟨fun b c hbc ↦ ?_, fun x ↦ ?_⟩
    · cases b <;> cases c <;> simp_all [Subtype.ext_iff, hv.symm]
    · rcases mem_criticalPoints_sphereHeight_iff.1 x.property with h | h
      · exact ⟨true, Subtype.ext h.symm⟩
      · exact ⟨false, Subtype.ext h.symm⟩

@[simp]
theorem coe_boolEquivCriticalPointsSphereHeight_true (v : sphere (0 : E) 1) :
    (boolEquivCriticalPointsSphereHeight (n := n) v true : sphere (0 : E) 1) = v :=
  (rfl)

@[simp]
theorem coe_boolEquivCriticalPointsSphereHeight_false (v : sphere (0 : E) 1) :
    (boolEquivCriticalPointsSphereHeight (n := n) v false : sphere (0 : E) 1) = -v :=
  (rfl)

/-- The height function on the sphere has exactly two critical points, the two poles. -/
@[simp]
theorem totalCriticalCount_sphereHeight (v : sphere (0 : E) 1) :
    totalCriticalCount (𝓡 n) (sphereHeight v) = 2 := by
  rw [totalCriticalCount_def, criticalPoints_sphereHeight,
    encard_pair (ne_neg_of_mem_unit_sphere ℝ v)]

/-- The critical points of index `m` of the height function on the sphere `Sⁿ` are the north pole
`v` if `m = n` and the south pole `-v` if `m = 0`. -/
theorem sep_criticalPoints_sphereHeight_manifoldMorseIndex_eq (v : sphere (0 : E) 1) (m : ℕ) :
    {x ∈ criticalPoints (𝓡 n) (sphereHeight v) | manifoldMorseIndex (𝓡 n) (sphereHeight v) x = m} =
      (if m = n then {v} else ∅) ∪ (if m = 0 then {-v} else ∅) := by
  ext x
  rw [criticalPoints_sphereHeight, mem_sep_iff, mem_insert_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨rfl | rfl, rfl⟩ <;> simp
  · rintro (h | h) <;> split_ifs at h with hm <;> simp_all

/-- The height function on `Sⁿ` has one critical point of index `n`, the north pole, and one of
index `0`, the south pole. For `n = 0` these are the two points of `S⁰`, both of index `0`. -/
theorem criticalCount_sphereHeight (v : sphere (0 : E) 1) (j : ℕ) :
    criticalCount (𝓡 n) (sphereHeight v) j = (if j = n then 1 else 0) + if j = 0 then 1 else 0 := by
  have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  rw [criticalCount_def, sep_criticalPoints_sphereHeight_manifoldMorseIndex_eq,
    encard_union_eq (by split_ifs <;> simp [hv])]
  split_ifs <;> simp

/-- **Every level of the height except the poles is regular.** The only critical points of the
height function are the poles, where its values are `1` and `-1`. -/
theorem isRegularValue_sphereHeight (v : sphere (0 : E) 1) {c : ℝ} (hc₁ : c ≠ 1) (hc₂ : c ≠ -1) :
    IsRegularValue (𝓡 n) 𝓘(ℝ) (sphereHeight v) c := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  rw [isRegularPoint_iff_mvfderiv_ne_zero, Ne, mvfderiv_sphereHeight_eq_zero_iff]
  rintro (rfl | rfl)
  · exact hc₁ (hx.symm.trans (sphereHeight_self x))
  · exact hc₂ (hx.symm.trans (sphereHeight_neg_self v))

omit [Fact (finrank ℝ E = n + 1)] in
/-- **The equator of the circle has two points.** In a two-dimensional real inner product space,
exactly two points of the unit circle have height zero in the direction of a unit vector `v`. -/
theorem ncard_setOf_sphereHeight_eq_zero (hE : finrank ℝ E = 2) (v : sphere (0 : E) 1) :
    {x | sphereHeight v x = 0}.ncard = 2 := by
  have : Fact (finrank ℝ E = 1 + 1) := ⟨hE⟩
  -- The equator is the unit circle of the line `K = (ℝ ∙ v)ᗮ`, which is `{w, -w}` for a unit `w`.
  set K := (ℝ ∙ (v : E))ᗮ
  have hK : finrank ℝ K = 1 :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)
  have : Nontrivial K := Module.nontrivial_of_finrank_eq_succ hK
  obtain ⟨w, hw⟩ := exists_norm_eq K zero_le_one
  have hwK : ⟪(w : E), (v : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1
      w.property
  let u : sphere (0 : E) 1 := ⟨w, by simpa using hw⟩
  rw [ncard_eq_two]
  refine ⟨u, -u, ne_neg_of_mem_unit_sphere ℝ u, ?_⟩
  ext x
  simp only [mem_ofPred_eq, sphereHeight_apply, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases eq_or_eq_neg_of_norm_eq_of_finrank_eq_one hK
        (x := ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx⟩) (y := w)
        ((norm_eq_of_mem_sphere x).trans hw.symm) with h | h
    · exact Or.inl (Subtype.ext (by simpa [u] using congrArg Subtype.val h))
    · exact Or.inr (Subtype.ext (by simpa [u] using congrArg Subtype.val h))
  · rintro (rfl | rfl)
    · exact hwK
    · simp [u, hwK]

omit [Fact (finrank ℝ E = n + 1)] in
/-- **The equator is infinite in dimension at least two.** If `E` has dimension at least `3`, the
points of the unit sphere of height zero in the direction of a unit vector `v` form an infinite
set. -/
theorem infinite_setOf_sphereHeight_eq_zero (hE : 3 ≤ finrank ℝ E) (v : sphere (0 : E) 1) :
    {x | sphereHeight v x = 0}.Infinite := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by lia)
  -- The equator contains the unit sphere of the hyperplane `(ℝ ∙ v)ᗮ`, which is connected
  -- with more than one point because the hyperplane has dimension at least `2`.
  have hK : 2 ≤ finrank ℝ (ℝ ∙ (v : E))ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : E))
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere v)] at h
    omega
  have hrank : 1 < Module.rank ℝ (ℝ ∙ (v : E))ᗮ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hK
  have : Nontrivial (ℝ ∙ (v : E))ᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (two_pos.trans_le hK)
  obtain ⟨w⟩ : Nonempty (sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hS : (sphere (0 : (ℝ ∙ (v : E))ᗮ) 1).Infinite :=
    (isPreconnected_sphere hrank 0 1).infinite_of_nontrivial
      ⟨w, w.property, ↑(-w), (-w).property, Subtype.coe_injective.ne
          (ne_neg_of_mem_unit_sphere ℝ w)⟩
  have := hS.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun y : sphere (0 : (ℝ ∙ (v : E))ᗮ) 1 ↦ (⟨((y : (ℝ ∙ (v : E))ᗮ) : E),
      mem_sphere_zero_iff_norm.2 ((Submodule.norm_coe _).trans
        (mem_sphere_zero_iff_norm.1 y.property))⟩ : sphere (0 : E) 1))
    (fun y z h ↦ Subtype.ext (Subtype.ext congr(($h).val))) fun y ↦ ?_
  rw [mem_ofPred_eq, sphereHeight_apply]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (y : (ℝ ∙ (v : E))ᗮ).property

/-- **The levels of the height are connected in dimension at least two.** On the unit sphere
`Sⁿ` with `n ≥ 2`, every level `h = c` with `-1 ≤ c ≤ 1` is connected: it is a pole when
`c = ±1`, and otherwise the round sphere of radius `√(1 - c²)` centred at `c v` in the hyperplane
`h = c`. On the circle the levels strictly between the poles have two points. -/
theorem isConnected_setOf_sphereHeight_eq (hn : 2 ≤ n) (v : sphere (0 : E) 1) {c : ℝ}
    (hc : c ∈ Icc (-1) 1) : IsConnected {x | sphereHeight v x = c} := by
  -- The unit sphere of `(ℝ ∙ v)ᗮ` is connected, since its dimension is `n ≥ 2`, and the level
  -- `h = c` is its image under the latitude map at height `c`.
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hrank : 1 < Module.rank ℝ (ℝ ∙ (v : E))ᗮ := by
    rw [← Module.finrank_eq_rank,
      Submodule.finrank_orthogonal_span_singleton (n := n) (ne_zero_of_mem_unit_sphere v)]
    exact_mod_cast hn
  have hconn := isConnected_sphere hrank (0 : (ℝ ∙ (v : E))ᗮ) zero_le_one
  have := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨u₀, hu₀⟩ := hconn.nonempty
  have hlevel : {x | sphereHeight v x = c} = range fun u ↦ latitude v u c := by
    ext x
    simp only [mem_ofPred_eq, mem_range, sphereHeight_apply]
    constructor
    · rintro rfl
      obtain ⟨u, t, ht, rfl⟩ := exists_latitude_eq v ⟨u₀, hu₀⟩ x
      exact ⟨u, by rw [inner_latitude, projIcc_of_mem _ ht]⟩
    · rintro ⟨u, rfl⟩
      rw [inner_latitude, projIcc_of_mem _ hc]
  exact hlevel ▸ isConnected_range (continuous_latitude v continuous_id continuous_const)

end Sphere

end TauCeti

end
