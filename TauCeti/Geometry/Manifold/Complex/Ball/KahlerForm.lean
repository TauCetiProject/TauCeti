/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Geometry.Manifold.Complex.Ball.Basic
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Kahler
import TauCeti.Analysis.Complex.NegLogOneSubNormSq

/-!
# The invariant Kähler form of the complex unit ball

Let `E` be a complex inner product space, with open unit ball `B`
(`TauCeti.ComplexUnitBall E`). The function `-log (1 - ‖x‖²)` is strictly plurisubharmonic on `B`,
with Levi form

`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`,

so it is a Kähler potential of the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)`, that is
`ω_x(v, w) = 2 Im h_x(v, w)`. At the origin `ω` is `i Σ dx_j ∧ dxbar_j`. Its Riemannian metric
`g_x(v, w) = ω_x(v, i w) = 2 Re h_x(v, w)` is the metric of complex hyperbolic space with
holomorphic sectional curvature `-2`; at the origin it is twice the Euclidean metric.

The determinant of `h` in an orthonormal basis of `ℂⁿ` is `(1 - ‖x‖²)^(-(n + 1))`, so the Ricci form
`-i∂∂bar log det h` is `-(n + 1) ω`: the metric is Kähler–Einstein with negative constant.

## Main definitions

* `TauCeti.ComplexUnitBall.kahlerPotential`: the function `-log (1 - ‖x‖²)` on the ball.
* `TauCeti.ComplexUnitBall.kahlerForm`: the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)`.
* `TauCeti.ComplexUnitBall.riemannianMetric`: its Riemannian metric, which is installed as the
  metric of the tangent bundle of the ball.
* `TauCeti.ComplexUnitBall.map`: the map of balls induced by a linear isometry.

## Main results

* `TauCeti.ComplexUnitBall.eval₂_kahlerForm`, `TauCeti.ComplexUnitBall.inner_def`: the closed forms
  of `ω` and `g`.
* `TauCeti.ComplexUnitBall.isKahler_kahlerForm`, `TauCeti.ComplexUnitBall.isKahlerMetric`: `ω` is a
  Kähler form, in particular closed, and `g` is a Kähler metric with fundamental form `ω`.
* `TauCeti.ComplexUnitBall.ddbarForm_neg_log_det`: the Ricci form of `ω` is `-(n + 1) ω`.
* `TauCeti.ComplexUnitBall.mpullback_map_kahlerForm`: the restriction of `ω` to a sub-ball through
  the origin is the Kähler form of the sub-ball.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Complex
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexUnitBall

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Kähler potential `-log (1 - ‖x‖²)` of the open unit ball. -/
def kahlerPotential (x : ComplexUnitBall E) : ℝ :=
  -Real.log (1 - ‖(x : E)‖ ^ 2)

omit [InnerProductSpace ℂ E] in
theorem kahlerPotential_def (x : ComplexUnitBall E) :
    kahlerPotential x = -Real.log (1 - ‖(x : E)‖ ^ 2) :=
  (rfl)

/-- The Kähler potential of the ball is smooth. -/
theorem contMDiff_kahlerPotential :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (kahlerPotential : ComplexUnitBall E → ℝ) :=
  contMDiff_comp_coe (f := fun x : E ↦ -Real.log (1 - ‖x‖ ^ 2)) fun _ hx ↦
    contDiffAt_neg_log_one_sub_norm_sq ℂ contDiffAt_id hx

/-- **The Levi form of the Kähler potential of the ball**:
`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`. -/
theorem manifoldLeviForm_kahlerPotential (x : ComplexUnitBall E) (v w : E) :
    manifoldLeviForm E kahlerPotential x v w =
      inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2 := by
  rw [← leviForm_neg_log_one_sub_norm_sq_apply x.norm_coe_lt_one, ← manifoldLeviForm_comp_coe]
  rfl

/-- On the diagonal the Levi form of the Kähler potential of the ball is the real number
`‖v‖² / (1 - ‖x‖²) + ‖⟪x, v⟫‖² / (1 - ‖x‖²)²`. -/
theorem re_manifoldLeviForm_kahlerPotential_self (x : ComplexUnitBall E) (v : E) :
    (manifoldLeviForm E kahlerPotential x v v).re =
      ‖v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) + ‖inner ℂ (x : E) v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) ^ 2 := by
  have h : inner ℂ v (x : E) * inner ℂ (x : E) v = ((‖inner ℂ (x : E) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v (x : E), conj_mul', ofReal_pow]
  have h0 : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have h1 : (1 - ‖(x : E)‖ ^ 2 : ℂ) = ((1 - ‖(x : E)‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [manifoldLeviForm_kahlerPotential, h, h0, h1, ← ofReal_pow, ← ofReal_div, ← ofReal_div,
    ← ofReal_add, ofReal_re]

/-- The function `-log (1 - ‖x‖²)` is strictly plurisubharmonic on the ball. -/
theorem isManifoldStrictlyPlurisubharmonicAt_kahlerPotential (x : ComplexUnitBall E) :
    IsManifoldStrictlyPlurisubharmonicAt E kahlerPotential x := by
  refine isManifoldStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦ ?_
  have := x.one_sub_norm_sq_pos
  rw [re_manifoldLeviForm_kahlerPotential_self]
  positivity

/-- **The invariant Kähler form** `ω = -i∂∂bar log (1 - ‖x‖²)` of the open unit ball. -/
def kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E) :=
  ddbarSmoothForm kahlerPotential contMDiff_kahlerPotential

/-- The Kähler form of the ball is `i∂∂bar` of the Kähler potential `-log (1 - ‖x‖²)`. -/
theorem kahlerForm_def :
    (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E)) =
      ddbarSmoothForm kahlerPotential contMDiff_kahlerPotential :=
  (rfl)

/-- The rough form underlying the Kähler form of the ball is `i∂∂bar` of the potential. -/
theorem val_kahlerForm :
    (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E)).val = ddbarForm E kahlerPotential :=
  val_ddbarSmoothForm contMDiff_kahlerPotential

/-- **The Kähler form of the ball in closed form**:
`ω_x(v, w) = 2 Im (⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²)`. -/
theorem eval₂_kahlerForm (x : ComplexUnitBall E) (v w : E) :
    kahlerForm.eval₂ x v w =
      2 * (inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).im := by
  rw [← manifoldLeviForm_kahlerPotential]
  exact eval₂_ddbarSmoothForm contMDiff_kahlerPotential x v w

/-- At the origin the Kähler form of the ball is `ω₀(v, w) = 2 Im ⟪v, w⟫`, which is
`i Σ dx_j ∧ dxbar_j` in orthonormal coordinates. -/
theorem eval₂_kahlerForm_zero (v w : E) :
    kahlerForm.eval₂ (0 : ComplexUnitBall E) v w = 2 * (inner ℂ v w).im := by
  rw [eval₂_kahlerForm]
  simp

/-- **The Kähler form of the ball is closed.** -/
theorem isClosed_kahlerForm :
    (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E)).IsClosed :=
  isClosed_ddbarSmoothForm contMDiff_kahlerPotential

section Metric

variable [FiniteDimensional ℂ E]

/-- **`ω = -i∂∂bar log (1 - ‖x‖²)` is a Kähler form** on the open unit ball. -/
theorem isKahler_kahlerForm :
    (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E)).IsKahler
      (ofComplexManifold E (ComplexUnitBall E)) :=
  (isKahler_ddbarSmoothForm_iff contMDiff_kahlerPotential).2
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential

/-- **The complex hyperbolic metric** of the open unit ball: the Riemannian metric
`g(v, w) = ω(v, i w)` of the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  potentialMetric kahlerPotential contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential

/-- **The complex hyperbolic metric in closed form**:
`g_x(v, w) = 2 Re (⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²)`. -/
theorem riemannianMetric_inner (x : ComplexUnitBall E) (v w : E) :
    riemannianMetric.inner x v w =
      2 * (inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).re := by
  rw [← manifoldLeviForm_kahlerPotential]
  exact potentialMetric_inner contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential x v w

/-- **The complex hyperbolic metric is a Kähler metric.** -/
theorem isKahlerMetric : IsKahlerMetric (riemannianMetric (E := E)) :=
  isKahlerMetric_potentialMetric contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential

/-- The fundamental form of the complex hyperbolic metric is the Kähler form `ω`. -/
theorem fundamentalForm_riemannianMetric :
    (riemannianMetric (E := E)).fundamentalForm isKahlerMetric.inner_I_smul = kahlerForm :=
  fundamentalForm_potentialMetric contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential _

/-- The open unit ball carries the complex hyperbolic metric. -/
instance instRiemannianBundle :
    RiemannianBundle (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The complex hyperbolic metric is smooth. -/
instance instIsContMDiffRiemannianBundle : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
    (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The complex hyperbolic metric is continuous, as the Riemannian volume construction requires. -/
instance instIsContinuousRiemannianBundle : IsContinuousRiemannianBundle E
    (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The inner product of two tangent vectors `v` and `w` at a point `x` of the ball, in closed
form. -/
theorem inner_def (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ v w =
      2 * (inner ℂ (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ, E) x w) /
          (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ (tangentSpaceCastModel 𝓘(ℝ, E) x v) (x : E) *
          inner ℂ (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x w) /
            (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).re :=
  -- The `RiemannianBundle` instance is `riemannianMetric`, and `tangentSpaceCastModel` is the
  -- identity of the model space, by definition.
  riemannianMetric_inner x v w

/-- The squared norm of a tangent vector `v` at a point `x` of the ball is
`2 (‖v‖² / (1 - ‖x‖²) + ‖⟪x, v⟫‖² / (1 - ‖x‖²)²)`. -/
theorem norm_sq_def (x : ComplexUnitBall E) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖v‖ ^ 2 = 2 * (‖tangentSpaceCastModel 𝓘(ℝ, E) x v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) +
      ‖inner ℂ (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x v)‖ ^ 2 /
        (1 - ‖(x : E)‖ ^ 2) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, ← manifoldLeviForm_kahlerPotential,
    re_manifoldLeviForm_kahlerPotential_self]

end Metric

/-! ### The Ricci form -/

/-- The determinant of the Levi form of the Kähler potential, in an orthonormal basis of `E`, is
`(1 - ‖x‖²)^(-(n + 1))`. -/
theorem det_toMatrix₂_manifoldLeviForm_kahlerPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (x : ComplexUnitBall E) :
    (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det =
      (((1 - ‖(x : E)‖ ^ 2) ^ (Fintype.card ι + 1))⁻¹ : ℝ) := by
  have h : manifoldLeviForm E kahlerPotential x =
      leviForm (fun z : E ↦ -Real.log (1 - ‖z‖ ^ 2)) (x : E) :=
    manifoldLeviForm_comp_coe (fun z : E ↦ -Real.log (1 - ‖z‖ ^ 2)) x
  rw [h, det_toMatrix₂_leviForm_neg_log_one_sub_norm_sq b x.norm_coe_lt_one]
  push_cast
  rfl

/-- **The Ricci form of the ball is `-(n + 1) ω`**, where `n = dim_ℂ E`. The Ricci form of a Kähler
metric is `-i∂∂bar log det h`, where `det h` is the determinant of the matrix of its Hermitian form
in holomorphic coordinates; here the coordinates are those of an orthonormal basis of `E`. In
particular the complex hyperbolic metric is Kähler–Einstein. -/
theorem ddbarForm_neg_log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) :
    ddbarForm E (fun x : ComplexUnitBall E ↦ -Real.log
        (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det.re) =
      -((Fintype.card ι + 1 : ℝ) •
        (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E)).val) := by
  have h : (fun x : ComplexUnitBall E ↦ -Real.log
      (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det.re) =
      -((Fintype.card ι + 1 : ℝ) • kahlerPotential) := by
    funext x
    rw [det_toMatrix₂_manifoldLeviForm_kahlerPotential, ofReal_re, Real.log_inv, Real.log_pow]
    simp [kahlerPotential_def]
  rw [h, ddbarForm_neg, ddbarForm_smul, val_kahlerForm]

/-! ### Sub-balls -/

section Map

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The map of unit balls induced by a linear isometry `L : E → F`. For an inclusion of a subspace
it is the inclusion of a sub-ball through the origin. -/
def map (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) : ComplexUnitBall F :=
  mk (L x) (by rw [L.norm_map]; exact x.norm_coe_lt_one)

@[simp]
theorem coe_map (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) : (map L x : F) = L x :=
  coe_mk _ _

/-- The map of balls induced by a linear isometry is smooth. -/
theorem contMDiff_map (L : E →ₗᵢ[ℂ] F) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (map L) := by
  rw [← contMDiff_coe_comp_iff, show coe ∘ map L = fun x : ComplexUnitBall E ↦ L x from
    funext (coe_map L)]
  exact contMDiff_comp_coe (f := L) fun _ _ ↦
    (L.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt

/-- **The restriction of the Kähler form to a sub-ball**: for a linear isometry `L : E → F`, the
pullback of the Kähler form of the ball of `F` along the induced map of balls is the Kähler form of
the ball of `E`. -/
theorem mpullback_map_kahlerForm (L : E →ₗᵢ[ℂ] F) :
    SmoothForm.mpullback (map L) (contMDiff_map L) kahlerForm = kahlerForm := by
  have hd (x : ComplexUnitBall E) (v : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (map L) x v = L v :=
    mfderiv_apply (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (coe_map L) v
  have hω (x : ComplexUnitBall E) (v w : E) :
      kahlerForm.eval₂ (map L x) (L v) (L w) = kahlerForm.eval₂ x v w := by
    rw [eval₂_kahlerForm, eval₂_kahlerForm]
    simp only [coe_map, L.norm_map, L.inner_map_map]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, hd x v, hd x w]
  exact hω x v w

end Map

end TauCeti.ComplexUnitBall
