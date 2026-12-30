/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Foliation
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Minkowski
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.IntegralCurve
import TauCeti.Geometry.Manifold.VectorField.Regularity
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Null generators of null planes and light cones

The null hypersurfaces of Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, given by the
levels of `t - ⟪e, x⟫`, for a unit vector `e`, and by the levels of `t - ‖x‖` on `x ≠ 0`, that is,
the light cones without their vertices. The Levi-Civita connection is the Fréchet derivative
(`TauCeti.Manifold.leviCivita_minkowskiMetric_eq_fderiv`), and affine lines are geodesics
(`TauCeti.Manifold.isGeodesicOn_add_smul_minkowskiMetric`).

* The lines `s ↦ p + s (1, e)` are integral curves of the null normal `(1, e)` of the null planes.
  On the null plane parametrized by `x ↦ (⟪e, x⟫ + c, x)`, the leaves of the generator foliation are
  the lines `s ↦ x + s e` of `E`.
* The rays `s ↦ (c, 0) + s (1, e)`, for `s > 0` and `‖e‖ = 1`, are integral curves of the null
  normal `L = (1, x / ‖x‖)`, defined for `x ≠ 0`, of the light cone with vertex `(c, 0)`, and
  `∇_L L = 0` there.
* The geodesic property depends on the choice of the null normal. The null normal
  `L = (1 + t²) (1, e)` of the null planes, for `‖e‖ = 1`, has `∇_L L = 2t L`. The curve
  `s ↦ tan s (1, e)`, `|s| < π / 2`, is an integral curve of `L`. It is a pregeodesic and not a
  geodesic.

## Main results

* `TauCeti.Manifold.isMIntegralCurveOn_neg_gradient_fst_sub_inner`: generators of null planes.
* `TauCeti.Manifold.leaf_generatorFoliation_inner_add_const_prodMk`: the generator foliation of a
  null plane.
* `TauCeti.Manifold.isMIntegralCurveOn_neg_gradient_fst_sub_norm` and
  `TauCeti.Manifold.leviCivita_minkowskiMetric_one_inv_norm_smul_eq_zero`: generators of light
  cones.
* `TauCeti.Manifold.leviCivita_minkowskiMetric_one_add_sq_smul_eq_smul`,
  `TauCeti.Manifold.isPregeodesicOn_tan_smul_minkowskiMetric` and
  `TauCeti.Manifold.not_isGeodesicOn_tan_smul_minkowskiMetric`: a null normal which is not geodesic.
-/

public section

noncomputable section

open Set CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-! ### Null planes -/

/-- **Generators of null planes.** For a unit vector `e` the line `s ↦ p + s (1, e)` is an integral
curve of the null normal `-grad (t - ⟪e, x⟫) = (1, e)` of the null planes. -/
theorem isMIntegralCurveOn_neg_gradient_fst_sub_inner (e : E) (p : ℝ × E) :
    IsMIntegralCurveOn (fun s : ℝ ↦ p + s • ((1, e) : ℝ × E))
      (fun q ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) q) univ := by
  refine isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦ ?_
  have h : (1 : ℝ) • ((1, e) : ℝ × E) = -(minkowskiMetric E k).val.gradient
      (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (p + t • ((1, e) : ℝ × E)) := by
    rw [neg_gradient_fst_sub_inner, one_smul]
  exact (((hasDerivAt_id' t).smul_const _).const_add p).congr_deriv h |>.hasDerivWithinAt

/-- The generators of the null planes stay in a level of `t - ⟪e, x⟫`. -/
example {e : E} (he : ‖e‖ = 1) (p : ℝ × E) (s : ℝ) :
    (p + s • ((1, e) : ℝ × E)).1 - ⟪e, (p + s • ((1, e) : ℝ × E)).2⟫_ℝ = p.1 - ⟪e, p.2⟫_ℝ := by
  simp [inner_add_right, inner_smul_right, he]

omit [FiniteDimensional ℝ E] in
/-- The parametrization `x ↦ (⟪e, x⟫ + c, x)` of a null plane is smooth. -/
theorem contMDiff_inner_add_const_prodMk {n : ℕ∞ω} (e : E) (c : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) n fun x : E ↦ (⟪e, x⟫_ℝ + c, x) :=
  contMDiff_iff_contDiff.2 (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).prodMk
    contDiff_id)

/-- **Null planes are null hypersurfaces.** For a unit vector `e` the null plane
`{t = ⟪e, x⟫ + c}`, parametrized by `x ↦ (⟪e, x⟫ + c, x)`, is a null hypersurface of Minkowski
space. -/
theorem isNullHypersurface_inner_add_const_prodMk {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    (minkowskiMetric E k).val.IsNullHypersurface 𝓘(ℝ, E) fun x : E ↦ (⟪e, x⟫_ℝ + c, x) :=
  (isOpticalFunctionOn_fst_sub_inner he).isNullHypersurface (fun _ ↦ mem_univ _)
    (fun _ ↦ .of_forall fun _ ↦ by simp)
    (ContMDiff.isImmersion_of_leftInverse (g := Prod.snd)
      (contMDiff_inner_add_const_prodMk e c) le_rfl
      (fun _ ↦ mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd) fun _ ↦ rfl)
    (by simp [add_comm])

/-- **The generator foliation of a null plane.** For a unit vector `e`, the leaf through `x` of the
generator foliation of the null plane parametrized by `x ↦ (⟪e, x⟫ + c, x)` is the line through `x`
with direction `e`, which corresponds to the null line with direction `(1, e)`. -/
theorem leaf_generatorFoliation_inner_add_const_prodMk {n : ℕ∞ω} (hn : 1 ≤ n) (hnk : n ≤ k) {e : E}
    (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    ((isNullHypersurface_inner_add_const_prodMk (k := k) he c).generatorFoliation
      (contMDiff_inner_add_const_prodMk e c) hn hnk).leaf x = range fun s : ℝ ↦ x + s • e := by
  have hF := isNullHypersurface_inner_add_const_prodMk (k := k) he c
  have hL : (minkowskiMetric E k).val.IsNormalOn 𝓘(ℝ, E) (fun x : E ↦ (⟪e, x⟫_ℝ + c, x))
      (fun x ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ)
        (⟪e, x⟫_ℝ + c, x)) univ :=
    (isOpticalFunctionOn_fst_sub_inner he).isNormalOn_neg_gradient hF.continuous.continuousOn
      (fun _ _ ↦ mem_univ _) fun _ _ ↦ .of_forall fun _ ↦ by simp
  -- The constant field `e` is the tangent field of the null normal `(1, e)`.
  have hd (y : E) : HasFDerivAt (fun x : E ↦ (⟪e, x⟫_ℝ + c, x))
      ((innerSL ℝ e).prod (.id ℝ E)) y :=
    ((innerSL ℝ e).hasFDerivAt.add_const c).prodMk (hasFDerivAt_id y)
  have he1 : ((innerSL ℝ e).prod (.id ℝ E)) e = ((1, e) : ℝ × E) := by simp [he]
  have hX (y : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (fun x : E ↦ (⟪e, x⟫_ℝ + c, x)) y e =
      -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (⟪e, y⟫_ℝ + c, y) := by
    rw [neg_gradient_fst_sub_inner, (hd y).hasMFDerivAt.mfderiv]
    exact he1
  refine (Foliation.leaf_eq_image_flowOf (v := fun _ : E ↦ e)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) (fun y ↦ ?_)
    (fun _ ↦ norm_ne_zero_iff.1 (he ▸ one_ne_zero)) x).trans ?_
  · rw [hL.generatorFoliation_distribution_eq_span hF _ hn hnk (mem_univ y) (hX y)]
    exact Submodule.mem_span_singleton_self _
  · have huniv : {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) fun _ : E ↦ e} = univ :=
      eq_univ_of_forall fun t ↦ (isCompleteVectorField_const e).mem_flowDomain t x
    simp only [huniv, image_univ, flowOf_const]

/-! ### Light cones -/

/-- **Generators of light cones.** For a unit vector `e` the ray `s ↦ (c, 0) + s (1, e)`, `s > 0`,
is an integral curve of the null normal `-grad (t - ‖x‖) = (1, x / ‖x‖)`, on `x ≠ 0`, of the light
cones. -/
theorem isMIntegralCurveOn_neg_gradient_fst_sub_norm {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    IsMIntegralCurveOn (fun s : ℝ ↦ ((c, 0) : ℝ × E) + s • ((1, e) : ℝ × E))
      (fun q ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) q) (Ioi 0) := by
  refine isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t (ht : 0 < t) ↦ ?_
  have hx : (((c, 0) : ℝ × E) + t • ((1, e) : ℝ × E)).2 = t • e := by simp
  have hn : ‖t • e‖⁻¹ • t • e = e := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']
  have hx0 : t • e ≠ 0 := smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (he ▸ one_ne_zero))
  have h : (1 : ℝ) • ((1, e) : ℝ × E) = -(minkowskiMetric E k).val.gradient
      (fun q : ℝ × E ↦ q.1 - ‖q.2‖) ((c, 0) + t • ((1, e) : ℝ × E)) := by
    rw [neg_gradient_fst_sub_norm (hx ▸ hx0), hx, hn, one_smul]
  exact (((hasDerivAt_id' t).smul_const _).const_add (c, 0)).congr_deriv h |>.hasDerivWithinAt

/-- The generators of the light cone with vertex `(c, 0)` stay in it. -/
example {e : E} (he : ‖e‖ = 1) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (((c, 0) : ℝ × E) + s • ((1, e) : ℝ × E)).1 -
      ‖(((c, 0) : ℝ × E) + s • ((1, e) : ℝ × E)).2‖ = c := by
  simp [norm_smul, he, abs_of_pos hs]

/-- The generators of the light cones are geodesics by the general theorem on optical functions, in
agreement with `isGeodesicOn_add_smul_minkowskiMetric`. -/
example (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : 1 ≤ k) {e : E}
    (he : ‖e‖ = 1) (c : ℝ) :
    cov.IsGeodesicOn (fun s : ℝ ↦ ((c, 0) : ℝ × E) + s • ((1, e) : ℝ × E)) (Ioi 0) :=
  isOpticalFunctionOn_fst_sub_norm.isGeodesicOn_of_isMIntegralCurveOn hcov hk
    (contDiff_fst.contDiffOn.sub fun q hq ↦
      ((contDiffAt_norm ℝ hq).comp q contDiffAt_snd).contDiffWithinAt).contMDiffOn
    (isMIntegralCurveOn_neg_gradient_fst_sub_norm he c) isOpen_Ioi.uniqueDiffOn fun s hs ↦ by
      have : e ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
      simpa [(show (0 : ℝ) < s from hs).ne'] using this

/-- The null normal `L = (1, x / ‖x‖)` of the light cones without their vertices satisfies
`∇_L L = 0` at every point with `x ≠ 0`. -/
theorem leviCivita_minkowskiMetric_one_inv_norm_smul_eq_zero
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) {p : ℝ × E} (hp : p.2 ≠ 0) :
    cov (fun q ↦ ((1, ‖q.2‖⁻¹ • q.2) : ℝ × E)) p ((1, ‖p.2‖⁻¹ • p.2) : ℝ × E) = 0 := by
  let W : ℝ × E → ℝ × E := fun q ↦ (1, ‖q.2‖⁻¹ • q.2)
  have hn : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  have hW : DifferentiableAt ℝ W p := by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × E ↦ ‖q.2‖) p := differentiableAt_snd.norm ℝ hp
    exact (differentiableAt_const _).prodMk ((h1.inv hn.ne').smul differentiableAt_snd)
  refine (leviCivita_minkowskiMetric_eq_fderiv hcov (V := W) hW _).trans
    (?_ : fderiv ℝ W p (W p) = 0)
  -- `W` is constant along the line through `p` with direction `W p`.
  have hline : HasDerivAt (fun t : ℝ ↦ W (p + t • W p)) (fderiv ℝ W p (W p)) 0 :=
    hW.hasFDerivAt.hasLineDerivAt (W p)
  refine HasDerivAt.unique hline ((hasDerivAt_const (0 : ℝ) (W p)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hn)] with t ht
  have hc : 0 < 1 + t * ‖p.2‖⁻¹ := by
    have := mul_lt_mul_of_pos_right ht (inv_pos.mpr hn)
    rw [neg_mul, mul_inv_cancel₀ hn.ne'] at this
    linarith
  have hx : (p + t • W p).2 = (1 + t * ‖p.2‖⁻¹) • p.2 := by simp [W, add_smul, mul_smul]
  refine Prod.ext rfl ?_
  -- The second component of `W q` is `‖q.2‖⁻¹ • q.2` by definition of the local function `W`.
  change ‖(p + t • W p).2‖⁻¹ • (p + t • W p).2 = ‖p.2‖⁻¹ • p.2
  rw [hx, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

/-! ### A null normal which is not geodesic -/

/-- **A null normal which is not geodesic.** The field `L = (1 + t²) (1, e)` satisfies
`∇_L L = κ L` with `κ = 2t`, for every `e`. When `‖e‖ = 1` it is a null normal of the null planes
(`isNormalOn_one_add_sq_smul`). -/
theorem leviCivita_minkowskiMetric_one_add_sq_smul_eq_smul
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (e : E) (p : ℝ × E) :
    cov (fun q ↦ (1 + q.1 ^ 2) • ((1, e) : ℝ × E)) p ((1 + p.1 ^ 2) • ((1, e) : ℝ × E)) =
      (2 * p.1) • ((1 + p.1 ^ 2) • ((1, e) : ℝ × E)) := by
  have h1 : HasFDerivAt (Prod.fst : ℝ × E → ℝ) (ContinuousLinearMap.fst ℝ ℝ E) p :=
    hasFDerivAt_fst
  have hW : HasFDerivAt (fun q : ℝ × E ↦ (1 + q.1 ^ 2) • ((1, e) : ℝ × E)) _ p :=
    ((h1.pow 2).const_add 1).smul_const ((1, e) : ℝ × E)
  have key : fderiv ℝ (fun q : ℝ × E ↦ (1 + q.1 ^ 2) • ((1, e) : ℝ × E)) p
      ((1 + p.1 ^ 2) • ((1, e) : ℝ × E)) = (2 * p.1) • ((1 + p.1 ^ 2) • ((1, e) : ℝ × E)) := by
    rw [hW.fderiv, ContinuousLinearMap.smulRight_apply, smul_smul]
    simp
  exact (leviCivita_minkowskiMetric_eq_fderiv hcov hW.differentiableAt _).trans key

/-- For a unit vector `e` the field `(1 + t²) (1, e)` is a normal of every continuous map into the
null planes, that is, along which `t - ⟪e, x⟫` is locally constant. -/
theorem isNormalOn_one_add_sq_smul {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
    {F : S → ℝ × E} (hF : Continuous F) {e : E} (he : ‖e‖ = 1)
    (hconst : ∀ y, ∀ᶠ z in nhds y, (F z).1 - ⟪e, (F z).2⟫_ℝ = (F y).1 - ⟪e, (F y).2⟫_ℝ) :
    (minkowskiMetric E k).val.IsNormalOn J F
      (fun y ↦ (1 + (F y).1 ^ 2) • ((1, e) : ℝ × E)) univ := by
  have h := ((isOpticalFunctionOn_fst_sub_inner (k := k) he).isNormalOn_neg_gradient (J := J)
    (s := univ) hF.continuousOn (fun _ _ ↦ mem_univ _) fun y _ ↦ hconst y).smul
      (c := fun y ↦ 1 + (F y).1 ^ 2) (by fun_prop) fun y _ ↦ by positivity
  have hL (y : S) : (1 + (F y).1 ^ 2) • ((1, e) : ℝ × E) = (1 + (F y).1 ^ 2) •
      -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (F y) :=
    -- The scalar multiplications on `ℝ × E` and on the tangent space at `F y` agree by definition.
    congrArg ((1 + (F y).1 ^ 2) • ·) (neg_gradient_fst_sub_inner e (F y)).symm
  exact (funext hL : _ = _) ▸ h

omit [FiniteDimensional ℝ E] in
/-- The curve `s ↦ tan s (1, e)` is an integral curve of the field `(1 + t²) (1, e)`, which is a
null normal of the null planes when `‖e‖ = 1`. -/
theorem isMIntegralCurveOn_tan_smul (e : E) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × E)) (fun s : ℝ ↦ Real.tan s • ((1, e) : ℝ × E))
      (fun q ↦ (1 + q.1 ^ 2) • ((1, e) : ℝ × E)) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  refine isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t ht ↦ ?_
  have hc : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
  have key : (1 / Real.cos t ^ 2) • ((1, e) : ℝ × E) =
      (1 + (Real.tan t • ((1, e) : ℝ × E)).1 ^ 2) • ((1, e) : ℝ × E) := by
    rw [one_div, ← Real.inv_one_add_tan_sq hc, inv_inv, Prod.smul_fst, smul_eq_mul, mul_one]
  exact ((Real.hasDerivAt_tan hc).smul_const ((1, e) : ℝ × E)).congr_deriv key |>.hasDerivWithinAt

/-- The integral curve `s ↦ tan s (1, e)` of the field `(1 + t²) (1, e)` is a pregeodesic. When
`‖e‖ = 1` it is a null generator of a null plane. -/
theorem isPregeodesicOn_tan_smul_minkowskiMetric
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (e : E) :
    cov.IsPregeodesicOn (fun s : ℝ ↦ Real.tan s • ((1, e) : ℝ × E))
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  refine isPregeodesicOn_of_isMIntegralCurveOn (κ := fun q ↦ 2 * q.1)
    (isMIntegralCurveOn_tan_smul e) isOpen_Ioo.uniqueDiffOn
    (fun t _ ↦ contMDiffAt_vectorSpace_iff_contDiffAt.2
      ((contDiff_const.add (contDiff_fst.pow 2)).smul contDiff_const).contDiffAt) (fun t _ h ↦ ?_)
    (fun t ht ↦ ?_) fun t _ ↦ leviCivita_minkowskiMetric_one_add_sq_smul_eq_smul hcov e _
  · -- The tangent space of `ℝ × E` at a point is `ℝ × E` by definition.
    have h' : (1 + (Real.tan t • ((1, e) : ℝ × E)).1 ^ 2) • ((1, e) : ℝ × E) = 0 := h
    have h1 := congrArg Prod.fst h'
    simp only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero] at h1
    exact (by positivity : 0 < 1 + Real.tan t ^ 2).ne' h1
  · have := (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo ht).ne').continuousWithinAt
      (s := Ioo (-(Real.pi / 2)) (Real.pi / 2))
    simpa [Function.comp_def] using this.const_mul 2

/-- The integral curve `s ↦ tan s (1, e)` of the field `(1 + t²) (1, e)` is not a geodesic. When
`‖e‖ = 1` it is a null generator of a null plane. -/
theorem not_isGeodesicOn_tan_smul_minkowskiMetric
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (e : E) :
    ¬ cov.IsGeodesicOn (fun s : ℝ ↦ Real.tan s • ((1, e) : ℝ × E))
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun h ↦ by
  have hπ := Real.pi_pos
  have hmem : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h0 := h.accelerationWithin_eq_zero _ hmem
  rw [accelerationWithin_of_isMIntegralCurveOn (isMIntegralCurveOn_tan_smul e)
      isOpen_Ioo.uniqueDiffOn hmem
      (mdifferentiableAt_vectorSpace_iff_differentiableAt.2
        (((differentiableAt_const _).add (differentiableAt_fst.pow 2)).smul_const _)),
    leviCivita_minkowskiMetric_one_add_sq_smul_eq_smul hcov] at h0
  -- The tangent space of `ℝ × E` at a point is `ℝ × E` by definition.
  have h' : (2 * (Real.tan (Real.pi / 4) • ((1, e) : ℝ × E)).1) •
      (1 + (Real.tan (Real.pi / 4) • ((1, e) : ℝ × E)).1 ^ 2) • ((1, e) : ℝ × E) = 0 := h0
  have h1 := congrArg Prod.fst h'
  simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
  norm_num [Real.tan_pi_div_four] at h1

end TauCeti.Manifold
