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
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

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

The determinant of `h` in an orthonormal basis of `ℂⁿ` is `(1 - ‖x‖²)^(-(n + 1))`, so
`-i∂∂bar log det h = -(n + 1) ω`. By the standard coordinate formula for the Ricci form of a Kähler
metric, this says that the Ricci form of `ω` is `-(n + 1) ω`. The curvature of `g`, and with it the
identification of `-i∂∂bar log det h` with the Ricci form and the Kähler–Einstein property, is in
`TauCeti.Geometry.Manifold.Complex.Ball.Curvature`.

## Main definitions

* `TauCeti.ComplexUnitBall.kahlerPotential`: the function `-log (1 - ‖x‖²)` on the ball.
* `TauCeti.ComplexUnitBall.kahlerForm`: the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)`.
* `TauCeti.ComplexUnitBall.riemannianMetric`: its Riemannian metric, which is installed as the
  metric of the tangent bundle of the ball.

## Main results

* `TauCeti.ComplexUnitBall.eval₂_kahlerForm_eq_manifoldLeviForm`,
  `TauCeti.ComplexUnitBall.riemannianMetric_inner_eq_manifoldLeviForm`: `ω = 2 Im h` and
  `g = 2 Re h`, for the Levi form `h` of the potential.
* `TauCeti.ComplexUnitBall.eval₂_kahlerForm`, `TauCeti.ComplexUnitBall.inner_def`: the closed forms
  of `ω` and `g`.
* `TauCeti.ComplexUnitBall.eval₂_kahlerForm_zero`,
  `TauCeti.ComplexUnitBall.riemannianMetric_inner_zero`: `ω` and `g` at the origin, where `g` is
  twice the Euclidean metric.
* `TauCeti.ComplexUnitBall.eval₂_kahlerForm_eq_inner`,
  `TauCeti.ComplexUnitBall.eval₂_kahlerForm_sq_le`: `ω(v, w) = g(i v, w)`, and
  `ω(v, w)² ≤ ‖v‖² ‖w‖² - g(v, w)²`.
* `TauCeti.ComplexUnitBall.isKahler_kahlerForm`,
  `TauCeti.ComplexUnitBall.isKahlerMetric_riemannianMetric`: `ω` is a Kähler form, in particular
  closed, and `g` is a Kähler metric with fundamental form `ω`.
* `TauCeti.ComplexUnitBall.ddbarSmoothForm_neg_log_det`: `-i∂∂bar log det h = -(n + 1) ω`, for `h`
  the matrix of the Levi form of the potential in an orthonormal basis.
* `TauCeti.ComplexUnitBall.mpullback_map_kahlerForm`, `TauCeti.ComplexUnitBall.inner_mfderiv_map`:
  the restrictions of `ω` and `g` to a sub-ball through the origin are the Kähler form and the
  metric of the sub-ball.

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

omit [InnerProductSpace ℂ E] in
/-- The Levi form of the Kähler potential of the ball at `x` is the Levi form of
`z ↦ -log (1 - ‖z‖²)` on `E` at `x`. -/
theorem manifoldLeviForm_kahlerPotential_eq_leviForm [NormedSpace ℂ E] (x : ComplexUnitBall E) :
    manifoldLeviForm E kahlerPotential x =
      leviForm (fun z : E ↦ -Real.log (1 - ‖z‖ ^ 2)) (x : E) := by
  rw [← manifoldLeviForm_comp_coe]
  exact congrArg (manifoldLeviForm E · x) (funext kahlerPotential_def)

/-- **The Levi form of the Kähler potential of the ball**:
`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`. -/
theorem manifoldLeviForm_kahlerPotential_apply (x : ComplexUnitBall E) (v w : E) :
    manifoldLeviForm E kahlerPotential x v w =
      inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2 := by
  rw [manifoldLeviForm_kahlerPotential_eq_leviForm,
    leviForm_neg_log_one_sub_norm_sq_apply x.norm_coe_lt_one]

/-- On the diagonal the Levi form of the Kähler potential of the ball is the real number
`‖v‖² / (1 - ‖x‖²) + ‖⟪x, v⟫‖² / (1 - ‖x‖²)²`. -/
theorem re_manifoldLeviForm_kahlerPotential_self (x : ComplexUnitBall E) (v : E) :
    (manifoldLeviForm E kahlerPotential x v v).re =
      ‖v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) + ‖inner ℂ (x : E) v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) ^ 2 := by
  have h : inner ℂ v (x : E) * inner ℂ (x : E) v = ((‖inner ℂ (x : E) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v (x : E), conj_mul', ofReal_pow]
  have h0 : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have h1 : (1 - ‖(x : E)‖ ^ 2 : ℂ) = ((1 - ‖(x : E)‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [manifoldLeviForm_kahlerPotential_apply, h, h0, h1]
  norm_cast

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

/-- `ω_x(v, w) = 2 Im h_x(v, w)`, for the Levi form `h` of the Kähler potential. -/
theorem eval₂_kahlerForm_eq_manifoldLeviForm (x : ComplexUnitBall E) (v w : E) :
    kahlerForm.eval₂ x v w = 2 * (manifoldLeviForm E kahlerPotential x v w).im :=
  eval₂_ddbarSmoothForm contMDiff_kahlerPotential x v w

/-- **The Kähler form of the ball in closed form**:
`ω_x(v, w) = 2 Im (⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²)`. -/
theorem eval₂_kahlerForm (x : ComplexUnitBall E) (v w : E) :
    kahlerForm.eval₂ x v w =
      2 * (inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).im := by
  rw [eval₂_kahlerForm_eq_manifoldLeviForm, manifoldLeviForm_kahlerPotential_apply]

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

/-- `g_x(v, w) = 2 Re h_x(v, w)`, for the Levi form `h` of the Kähler potential. -/
theorem riemannianMetric_inner_eq_manifoldLeviForm (x : ComplexUnitBall E) (v w : E) :
    riemannianMetric.inner x v w = 2 * (manifoldLeviForm E kahlerPotential x v w).re :=
  potentialMetric_inner contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential x v w

/-- **The complex hyperbolic metric in closed form**:
`g_x(v, w) = 2 Re (⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²)`. -/
theorem riemannianMetric_inner (x : ComplexUnitBall E) (v w : E) :
    riemannianMetric.inner x v w =
      2 * (inner ℂ v w / (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ v (x : E) * inner ℂ (x : E) w / (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).re := by
  rw [riemannianMetric_inner_eq_manifoldLeviForm, manifoldLeviForm_kahlerPotential_apply]

/-- At the origin the complex hyperbolic metric is twice the Euclidean metric:
`g₀(v, w) = 2 Re ⟪v, w⟫`. -/
theorem riemannianMetric_inner_zero (v w : E) :
    riemannianMetric.inner (0 : ComplexUnitBall E) v w = 2 * (inner ℂ v w).re := by
  rw [riemannianMetric_inner]
  simp

/-- **The complex hyperbolic metric is a Kähler metric.** -/
theorem isKahlerMetric_riemannianMetric : IsKahlerMetric (riemannianMetric (E := E)) :=
  isKahlerMetric_potentialMetric contMDiff_kahlerPotential
    isManifoldStrictlyPlurisubharmonicAt_kahlerPotential

/-- The fundamental form of the complex hyperbolic metric is the Kähler form `ω`. -/
theorem fundamentalForm_riemannianMetric :
    (riemannianMetric (E := E)).fundamentalForm isKahlerMetric_riemannianMetric.inner_I_smul =
      kahlerForm :=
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

/-- The complex hyperbolic metric is `C¹`. Its Levi-Civita connection and its geodesics need this
regularity, and instance search does not find it from the smooth case. -/
instance instIsContMDiffRiemannianBundleOne : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
    (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  .of_le (n := ∞) (by simp)

/-- The complex hyperbolic metric is continuous, as the Riemannian volume construction requires. -/
instance instIsContinuousRiemannianBundle : IsContinuousRiemannianBundle E
    (fun x : ComplexUnitBall E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The inner product of tangent vectors of the ball is that of the complex hyperbolic metric
`TauCeti.ComplexUnitBall.riemannianMetric`. -/
theorem inner_eq_riemannianMetric_inner (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ v w = riemannianMetric.inner x v w :=
  -- `instRiemannianBundle` is built from `riemannianMetric`, so this holds by definition.
  (rfl)

/-- The inner product of two tangent vectors `v` and `w` at a point `x` of the ball, in closed
form. -/
theorem inner_def (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ v w =
      2 * (inner ℂ (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ, E) x w) /
          (1 - ‖(x : E)‖ ^ 2 : ℂ) +
        inner ℂ (tangentSpaceCastModel 𝓘(ℝ, E) x v) (x : E) *
          inner ℂ (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x w) /
            (1 - ‖(x : E)‖ ^ 2 : ℂ) ^ 2).re :=
  -- `riemannianMetric_inner` is stated for vectors of the model space; `tangentSpaceCastModel` is
  -- the identity of that space by definition.
  (inner_eq_riemannianMetric_inner x v w).trans (riemannianMetric_inner x v w)

/-- The squared norm of a tangent vector `v` at a point `x` of the ball is
`2 (‖v‖² / (1 - ‖x‖²) + ‖⟪x, v⟫‖² / (1 - ‖x‖²)²)`. -/
theorem norm_sq_def (x : ComplexUnitBall E) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖v‖ ^ 2 = 2 * (‖tangentSpaceCastModel 𝓘(ℝ, E) x v‖ ^ 2 / (1 - ‖(x : E)‖ ^ 2) +
      ‖inner ℂ (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x v)‖ ^ 2 /
        (1 - ‖(x : E)‖ ^ 2) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_riemannianMetric_inner,
    ← re_manifoldLeviForm_kahlerPotential_self]
  -- As in `inner_def`, `tangentSpaceCastModel` is the identity of the model space by definition.
  exact riemannianMetric_inner_eq_manifoldLeviForm x v v

/-- The norm of a tangent vector at the origin is `√2` times its Euclidean norm. -/
theorem norm_tangentSpace_zero (w : TangentSpace 𝓘(ℝ, E) (0 : ComplexUnitBall E)) :
    ‖w‖ = √2 * ‖tangentSpaceCastModel 𝓘(ℝ, E) (0 : ComplexUnitBall E) w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_def, mul_pow,
    Real.sq_sqrt zero_le_two]
  simp

/-- Multiplication by `i` on the tangent spaces of the ball preserves the complex hyperbolic
metric. -/
@[simp]
theorem inner_ofComplexManifold_apply (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (ofComplexManifold E (ComplexUnitBall E) x v)
      (ofComplexManifold E (ComplexUnitBall E) x w) = inner ℝ v w := by
  simp only [inner_eq_riemannianMetric_inner]
  exact riemannianMetric.inner_ofComplexManifold_apply isKahlerMetric_riemannianMetric.inner_I_smul
    x v w

/-- The Kähler form of the ball is `ω(v, w) = g(i v, w)`. -/
theorem eval₂_kahlerForm_eq_inner (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    kahlerForm.eval₂ x v w = inner ℝ (ofComplexManifold E (ComplexUnitBall E) x v) w := by
  rw [← fundamentalForm_riemannianMetric, inner_eq_riemannianMetric_inner]
  exact riemannianMetric.eval₂_fundamentalForm _ x v w

/-- **The Kähler form is bounded by the area**: `ω(u, v)² ≤ ‖u‖² ‖v‖² - g(u, v)²`. -/
theorem eval₂_kahlerForm_sq_le (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    kahlerForm.eval₂ x u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  have h := AlmostComplexStructure.inner_sq_add_inner_sq_le
    (J := (ofComplexManifold E (ComplexUnitBall E)).almostComplexStructureAt x)
    (fun a b ↦ by simp only [almostComplexStructureAt_apply, inner_ofComplexManifold_apply]) v u
  rw [almostComplexStructureAt_apply, real_inner_comm, ← eval₂_kahlerForm_eq_inner,
    real_inner_comm] at h
  linarith

end Metric

/-! ### The Ricci form -/

/-- The determinant of the Levi form of the Kähler potential, in an orthonormal basis of `E`, is
`(1 - ‖x‖²)^(-(n + 1))`. -/
theorem det_toMatrix₂_manifoldLeviForm_kahlerPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (x : ComplexUnitBall E) :
    (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det =
      (((1 - ‖(x : E)‖ ^ 2) ^ (Fintype.card ι + 1))⁻¹ : ℝ) := by
  rw [manifoldLeviForm_kahlerPotential_eq_leviForm,
    det_toMatrix₂_leviForm_neg_log_one_sub_norm_sq b x.norm_coe_lt_one]
  norm_cast

/-- The function `-log det h` is `-(n + 1)` times the Kähler potential, where `n = dim_ℂ E` and `h`
is the matrix of the Levi form of the potential in an orthonormal basis of `E`. -/
theorem neg_log_det_eq_neg_smul_kahlerPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) :
    (fun x : ComplexUnitBall E ↦ -Real.log
      (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det.re) =
      -((Fintype.card ι + 1 : ℝ) • kahlerPotential) := by
  funext x
  rw [det_toMatrix₂_manifoldLeviForm_kahlerPotential, ofReal_re, Real.log_inv, Real.log_pow]
  simp [kahlerPotential_def]

/-- The function `-log det h` is smooth, where `h` is the matrix of the Levi form of the Kähler
potential in an orthonormal basis of `E`. -/
theorem contMDiff_neg_log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x : ComplexUnitBall E ↦ -Real.log
      (LinearMap.toMatrix₂ b.toBasis b.toBasis (manifoldLeviForm E kahlerPotential x)).det.re := by
  rw [neg_log_det_eq_neg_smul_kahlerPotential]
  exact ((contDiff_const_smul (Fintype.card ι + 1 : ℝ)).comp_contMDiff
    contMDiff_kahlerPotential).neg

/-- **`-i∂∂bar log det h = -(n + 1) ω`**, where `n = dim_ℂ E` and `h` is the matrix of the Levi form
of the Kähler potential in an orthonormal basis of `E`. By the standard coordinate formula
`Ric = -i∂∂bar log det h` for the Ricci form of a Kähler metric in holomorphic coordinates, this
expresses that the Ricci form of the ball is `-(n + 1) ω`. For the Ricci curvature of the
Levi-Civita connection this is
`TauCeti.ComplexUnitBall.ricciTensor_ofComplexManifold_eq_eval₂_ddbarSmoothForm`. -/
theorem ddbarSmoothForm_neg_log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) :
    ddbarSmoothForm _ (contMDiff_neg_log_det b) = -((Fintype.card ι + 1 : ℝ) • kahlerForm) := by
  have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((Fintype.card ι + 1 : ℝ) • (kahlerPotential : ComplexUnitBall E → ℝ)) :=
    (contDiff_const_smul (Fintype.card ι + 1 : ℝ)).comp_contMDiff contMDiff_kahlerPotential
  rw [ddbarSmoothForm_congr _ (neg_log_det_eq_neg_smul_kahlerPotential b), ddbarSmoothForm_neg hu,
    ddbarSmoothForm_smul, kahlerForm_def]

/-! ### Sub-balls -/

section Map

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The Levi form of the Kähler potential of the ball is preserved by the map of balls induced by a
linear isometry. -/
private theorem manifoldLeviForm_map (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) (v w : E) :
    manifoldLeviForm F kahlerPotential (map L x) (L v) (L w) =
      manifoldLeviForm E kahlerPotential x v w := by
  simp only [manifoldLeviForm_kahlerPotential_apply, coe_map, L.norm_map, L.inner_map_map]

/-- **The restriction of the Kähler form to a sub-ball**: for a linear isometry `L : E → F`, the
pullback of the Kähler form of the ball of `F` along the induced map of balls is the Kähler form of
the ball of `E`. -/
theorem mpullback_map_kahlerForm (L : E →ₗᵢ[ℂ] F) :
    SmoothForm.mpullback (map L) (contMDiff_map L) kahlerForm = kahlerForm := by
  have hω (x : ComplexUnitBall E) (v w : E) :
      kahlerForm.eval₂ (map L x) (L v) (L w) = kahlerForm.eval₂ x v w := by
    simp only [eval₂_kahlerForm_eq_manifoldLeviForm, manifoldLeviForm_map]
  -- `TangentSpace 𝓘(ℝ, E) x` is the model space `E` only by definition. The Levi forms are
  -- rewritten for vectors of `E` in `hω`, and the final `exact` identifies the two types.
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, mfderiv_map_apply L x v, mfderiv_map_apply L x w]
  exact hω x v w

/-- **The restriction of the complex hyperbolic metric to a sub-ball**: for a linear isometry
`L : E → F`, the differential of the induced map of balls preserves inner products, so the ball of
`E` is isometrically immersed in the ball of `F`. -/
theorem inner_mfderiv_map [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (L : E →ₗᵢ[ℂ] F)
    (x : ComplexUnitBall E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (map L) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (map L) x w) =
      inner ℝ v w := by
  have h (v w : E) :
      riemannianMetric.inner (map L x) (L v) (L w) = riemannianMetric.inner x v w := by
    simp only [riemannianMetric_inner_eq_manifoldLeviForm, manifoldLeviForm_map]
  rw [inner_eq_riemannianMetric_inner, inner_eq_riemannianMetric_inner,
    mfderiv_map_apply L x v, mfderiv_map_apply L x w]
  -- `h` is stated for vectors of the model space, which `TangentSpace` is by definition.
  exact h v w

end Map

end TauCeti.ComplexUnitBall
