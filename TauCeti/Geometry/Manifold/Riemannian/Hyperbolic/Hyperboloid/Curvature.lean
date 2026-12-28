/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The hyperboloid has constant curvature `-1`

Let `h` be the hyperbolic metric `TauCeti.Manifold.hyperboloidGraphMetric` on a finite-dimensional
inner product space `E`, induced from Minkowski space `ℝ × E` on the graph of `L(x) = √(1 + ‖x‖²)`,

`h_x(v, w) = ⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`.

Its Levi-Civita connection is `∇_v W = D_v W - h(v, W) P`, where `D` is the derivative in `E` and
`P(x) = x` is the position field. In particular, for a constant vector field `w`,

`∇_v w = -h(v, w) P` and `∇_v P = v - (⟪x, v⟫ / (1 + ‖x‖²)) P`.

So `h` has constant curvature `-1`. The gradient of the height function `L` is `L P`, and
`∇_v (grad L) = L v`: the Hessian of `L` is `L h`.

## Main results

* `TauCeti.Manifold.leviCivita_hyperboloidGraphMetric`: the Levi-Civita connection on differentiable
  vector fields, with the special cases `TauCeti.Manifold.leviCivita_hyperboloidGraphMetric_const`
  and `TauCeti.Manifold.leviCivita_hyperboloidGraphMetric_id`.
* `TauCeti.Manifold.curvatureTensor_hyperboloidGraphMetric`: the curvature of any smooth Levi-Civita
  connection, for `h` of any class `C^k`.
* `TauCeti.Manifold.isConstantCurvatureTensor_hyperboloidGraphMetric`: the smooth metric `h` has
  constant curvature `-1`.
* `TauCeti.Manifold.gradient_sqrt_one_add_norm_sq_hyperboloidGraphMetric` and
  `TauCeti.Manifold.leviCivita_gradient_sqrt_one_add_norm_sq_hyperboloidGraphMetric`: the gradient
  and the Hessian of the height function.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the hyperboloid model).
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- The coefficient of the hyperbolic metric at `x`, on elements of `E`. -/
private noncomputable def coeff (x v w : E) : ℝ :=
  ⟪v, w⟫_ℝ - ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2)

private theorem hyperboloidGraphMetric_inner_eq_coeff (x v w : E) :
    (hyperboloidGraphMetric E k).inner x v w = coeff x v w := by
  -- `v` and `w` are vectors of `E`, which are tangent vectors at `x` only by unfolding
  -- `TangentSpace`, so `hyperboloidGraphMetric_inner` is applied by `trans` and not by rewriting.
  refine (hyperboloidGraphMetric_inner x v w).trans ?_
  rw [NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x v,
    NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x w, coeff]

private theorem metric_apply (x v w : E) :
    (hyperboloidGraphMetric E k).toNondegenerateMetric x v w = coeff x v w :=
  (ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ x v w).trans
    (hyperboloidGraphMetric_inner_eq_coeff x v w)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the pairing of a vector field with a constant one. -/
private theorem fderiv_coeff_apply {W : E → E} {x : E} (hW : DifferentiableAt ℝ W x) (w u : E) :
    fderiv ℝ (fun y : E ↦ coeff y (W y) w) x u =
      coeff x (fderiv ℝ W x u) w - (⟪u, W x⟫_ℝ * ⟪x, w⟫_ℝ + ⟪x, W x⟫_ℝ * ⟪u, w⟫_ℝ) /
        (1 + ‖x‖ ^ 2) + 2 * ⟪x, W x⟫_ℝ * ⟪x, w⟫_ℝ * ⟪x, u⟫_ℝ / (1 + ‖x‖ ^ 2) ^ 2 := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have hw := hasFDerivAt_const (𝕜 := ℝ) w x
  have h := (hW.hasFDerivAt.inner ℝ hw).sub ((((hasFDerivAt_id x).inner ℝ hW.hasFDerivAt).mul
    ((hasFDerivAt_id x).inner ℝ hw)).mul (hasFDerivAt_inv_add_norm_sq hL))
  rw [(h.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [coeff, div_eq_mul_inv])).fderiv]
  simp [coeff]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem coeff_comm (x v w : E) : coeff x v w = coeff x w v := by
  rw [coeff, coeff, real_inner_comm, mul_comm ⟪x, v⟫_ℝ]

omit [FiniteDimensional ℝ E] in
private theorem coeff_self_right (x v : E) : coeff x v x = ⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  rw [coeff, real_inner_self_eq_norm_sq, real_inner_comm]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem coeff_sub_left (x a b z : E) :
    coeff x (a - b) z = coeff x a z - coeff x b z := by
  simp only [coeff, inner_sub_left, inner_sub_right]
  ring

omit [FiniteDimensional ℝ E] in
private theorem coeff_smul_right (x v w : E) (c : ℝ) : coeff x v (c • w) = c * coeff x v w := by
  simp only [coeff, real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_coeff {W : E → E} {x : E} (hW : DifferentiableAt ℝ W x) (w : E) :
    DifferentiableAt ℝ (fun y : E ↦ coeff y (W y) w) x := by
  have hw := differentiableAt_const (𝕜 := ℝ) (x := x) w
  simp only [coeff, div_eq_mul_inv]
  exact (hW.inner ℝ hw).fun_sub (((differentiableAt_fun_id.inner ℝ hW).fun_mul
    (differentiableAt_fun_id.inner ℝ hw)).fun_mul
      (hasFDerivAt_inv_add_norm_sq (by positivity)).differentiableAt)

private theorem eq_of_forall_coeff {x a b : E} (h : ∀ z, coeff x a z = coeff x b z) : a = b := by
  refine sub_eq_zero.mp (((hyperboloidGraphMetric E ∞).toNondegenerateMetric.nondegenerate x).1 _
    fun z ↦ ?_)
  -- `a - b` is formed in `E`, which is the tangent space only by unfolding `TangentSpace`, so the
  -- pairing with it is evaluated by `trans` and not by rewriting.
  refine (ContinuousLinearMap.toBilinForm_apply _ _ _).trans ((metric_apply x (a - b) z).trans ?_)
  exact (coeff_sub_left x a b z).trans (sub_eq_zero.mpr (h z))

/-- The Koszul formula of the hyperbolic metric, for vector fields given as maps `E → E`. -/
private theorem two_coeff_eq
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    {X Y Z : E → E} {x : E} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) :
    2 * coeff x (cov Y x (X x)) (Z x) =
      fderiv ℝ (fun y ↦ coeff y (Y y) (Z y)) x (X x) +
          fderiv ℝ (fun y ↦ coeff y (Z y) (X y)) x (Y x) -
          fderiv ℝ (fun y ↦ coeff y (X y) (Y y)) x (Z x) +
          coeff x (lieBracket ℝ X Y x) (Z x) - coeff x (lieBracket ℝ X Z x) (Y x) -
        coeff x (lieBracket ℝ Y Z x) (X x) := by
  have h := hcov.two_apply_eq_koszul
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (V := X).mpr hX)
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (V := Y).mpr hY)
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (V := Z).mpr hZ)
  have hm (V W : E → E) : (fun y ↦ (hyperboloidGraphMetric E k).toNondegenerateMetric y (V y)
      (W y)) = fun y ↦ coeff y (V y) (W y) := funext fun y ↦ metric_apply y _ _
  -- `hK` is `koszul_apply` with the manifold derivatives and brackets replaced by the flat ones.
  -- The fields are generalized to sections of the tangent bundle, because the `simp only` lemmas
  -- are stated for sections and do not match maps `E → E` without unfolding `TangentSpace`.
  have hK (X Y Z : Π y : E, TangentSpace 𝓘(ℝ, E) y) :
      (hyperboloidGraphMetric E k).toNondegenerateMetric.koszul X Y Z x = _ :=
    ContMDiffNondegenerateMetric.koszul_apply _ X Y Z x
  simp only [mvfderiv_eq_fderiv_apply, mlieBracket_eq_lieBracket] at hK
  have h' := h.trans (hK X Y Z)
  rw [← hm, ← hm, ← hm, ← metric_apply (k := k), ← metric_apply (k := k),
    ← metric_apply (k := k)]
  -- This step identifies the tangent space at `x`, where `h'` is stated, with `E`.
  exact (congrArg (2 * ·) (metric_apply (k := k) x _ _).symm).trans h'

/-- **The Levi-Civita connection of the hyperboloid**: for the hyperbolic metric `h` on the graph, a
differentiable vector field `W` has covariant derivative `∇_v W = D_v W - h(v, W) x` at `x`. -/
theorem leviCivita_hyperboloidGraphMetric
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    {W : E → E} {x : E} (hW : DifferentiableAt ℝ W x) (v : E) :
    cov W x v = (fderiv ℝ W x v - (hyperboloidGraphMetric E k).inner x v (W x) • x : E) := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  rw [hyperboloidGraphMetric_inner_eq_coeff]
  -- Both sides are compared in `E`, which is the tangent space at `x` by definition.
  refine eq_of_forall_coeff (x := x) fun z ↦ ?_
  have h := two_coeff_eq hcov (X := fun _ ↦ v) (Y := W) (Z := fun _ ↦ z)
    (differentiableAt_const _) hW (differentiableAt_const _)
  have hcomm : (fun y ↦ coeff y v (W y)) = fun y ↦ coeff y (W y) v :=
    funext fun y ↦ coeff_comm _ _ _
  rw [hcomm, fderiv_coeff_apply hW, fderiv_coeff_apply hW,
    fderiv_coeff_apply (differentiableAt_const z)] at h
  refine mul_left_cancel₀ two_ne_zero (h.trans ?_)
  simp [lieBracket_eq, coeff, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm]
  field_simp
  ring

/-- For the hyperbolic metric `h` on the graph, a constant vector field `w` has covariant derivative
`∇_v w = -h(v, w) x` at `x`. -/
theorem leviCivita_hyperboloidGraphMetric_const
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (w x v : E) :
    cov (fun _ ↦ w) x v = ((-(hyperboloidGraphMetric E k).inner x v w) • x : E) := by
  rw [leviCivita_hyperboloidGraphMetric hcov (differentiableAt_const w), fderiv_const_apply,
    zero_apply, zero_sub, neg_smul]

/-- For the hyperbolic metric on the graph, the position field `P(x) = x` has covariant derivative
`∇_v P = v - (⟪x, v⟫ / (1 + ‖x‖²)) x` at `x`. -/
theorem leviCivita_hyperboloidGraphMetric_id
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x v : E) :
    cov (fun y ↦ y) x v = (v - (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) • x : E) := by
  rw [leviCivita_hyperboloidGraphMetric hcov differentiableAt_fun_id, fderiv_fun_id,
    ContinuousLinearMap.id_apply, hyperboloidGraphMetric_inner_eq_coeff, coeff_self_right]

/-- The covariant derivative of a function multiple `f P` of the position field `P(x) = x`. -/
private theorem leviCivita_fun_smul_id
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    cov (fun y ↦ (f y • y : E)) x v =
      ((fderiv ℝ f x v - f x * (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2))) • x + f x • v : E) := by
  rw [leviCivita_hyperboloidGraphMetric hcov (hf.fun_smul differentiableAt_fun_id),
    hyperboloidGraphMetric_inner_eq_coeff, coeff_smul_right, coeff_self_right,
    fderiv_fun_smul hf differentiableAt_fun_id, fderiv_fun_id]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  -- The equation is typed in the tangent space at `x`, which unfolds to `E`; `module` needs to see
  -- the vector space operations of `E`, in which both sides are written.
  change @Eq E _ _
  module

/-- The second covariant derivative `∇_a ∇_b w` of a constant field `w`, for constant fields `a` and
`b`. The coefficient of `x` is symmetric in `a` and `b`. -/
private theorem leviCivita_leviCivita_const
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x a b w : E) :
    cov (fun y ↦ cov (fun _ ↦ w) y b) x a =
      (((⟪a, b⟫_ℝ * ⟪x, w⟫_ℝ + ⟪x, b⟫_ℝ * ⟪a, w⟫_ℝ + ⟪x, a⟫_ℝ * ⟪b, w⟫_ℝ) / (1 + ‖x‖ ^ 2) -
        3 * ⟪x, a⟫_ℝ * ⟪x, b⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) ^ 2) • x - coeff x b w • a : E) := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have hb : (fun y ↦ cov (fun _ ↦ w) y b) = fun y ↦ (-coeff y b w • y : E) := funext fun y ↦ by
    rw [leviCivita_hyperboloidGraphMetric_const hcov, hyperboloidGraphMetric_inner_eq_coeff]
  have hd := (differentiableAt_coeff (differentiableAt_const (x := x) b) w).fun_neg
  rw [hb, leviCivita_fun_smul_id hcov hd, fderiv_fun_neg, neg_apply,
    fderiv_coeff_apply (differentiableAt_const b), fderiv_const_apply, zero_apply, neg_smul,
    ← sub_eq_add_neg]
  congr 2
  simp only [coeff, inner_zero_left, inner_zero_right]
  field_simp
  ring

/-- **The hyperboloid has constant curvature `-1`**: `R(u, v) w = -(h(v, w) u - h(u, w) v)` for the
hyperbolic metric `h` on the graph. -/
theorem curvatureTensor_hyperboloidGraphMetric [ContMDiffCovariantDerivative cov ∞]
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : E) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    cov.curvatureTensor x u v w =
      (-1 : ℝ) • ((hyperboloidGraphMetric E k).inner x v w • u -
        (hyperboloidGraphMetric E k).inner x u w • v) := by
  -- `key` is the statement for vectors of `E`, which is the tangent space at `x` by definition: the
  -- lemmas on constant fields take vectors of `E`.
  have key (u v w : E) : cov.curvatureTensor x u v w =
      ((-1 : ℝ) • ((hyperboloidGraphMetric E k).inner x v w • u -
        (hyperboloidGraphMetric E k).inner x u w • v) : E) := by
    have hs (w : E) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) y w) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    -- The constant fields are maps `E → E`, which are sections of the tangent bundle only by
    -- unfolding `TangentSpace`, so `curvatureOperator_apply` cannot be used to rewrite.
    refine ((cov.curvatureTensor_apply x (hs u) (hs v) (hs w)).trans
      (cov.curvatureOperator_apply _ _ _ _)).trans ?_
    rw [mlieBracket_const_model_space, map_zero, sub_zero, leviCivita_leviCivita_const hcov,
      leviCivita_leviCivita_const hcov, hyperboloidGraphMetric_inner_eq_coeff,
      hyperboloidGraphMetric_inner_eq_coeff, real_inner_comm u v]
    -- As above, `module` needs to see the vector space operations of `E`.
    change @Eq E (_ - _) _
    module
  exact key u v w

/-- The hyperbolic metric on the graph of the hyperboloid has the constant-curvature tensor with
parameter `-1`. -/
theorem isConstantCurvatureTensor_hyperboloidGraphMetric :
    (hyperboloidGraphMetric E).IsConstantCurvatureTensor (-1) := by
  rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
  let _ : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(hyperboloidGraphMetric E).toRiemannianMetric⟩
  intro x u v w
  have hcov : (hyperboloidGraphMetric E).toNondegenerateMetric.IsLeviCivitaConnection
      (leviCivitaConnection 𝓘(ℝ, E) E) :=
    (hyperboloidGraphMetric E).leviCivitaConnection_def (by simp) ▸
      (hyperboloidGraphMetric E).isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection
        (by simp)
  rw [curvatureTensor_hyperboloidGraphMetric hcov,
    ContMDiffRiemannianMetric.inner_riemannianBundle,
    ContMDiffRiemannianMetric.inner_riemannianBundle]

/-- For the hyperbolic metric on the graph, the gradient of the height function
`L(x) = √(1 + ‖x‖²)` is `L P`, with `P(x) = x` the position field. -/
theorem gradient_sqrt_one_add_norm_sq_hyperboloidGraphMetric (x : E) :
    (hyperboloidGraphMetric E k).toNondegenerateMetric.gradient (fun y : E ↦ √(1 + ‖y‖ ^ 2)) x =
      (√(1 + ‖x‖ ^ 2) • x : E) := by
  have hL : 0 < 1 + ‖x‖ ^ 2 := by positivity
  -- `key` takes `w` in `E`, the type of the vectors in `metric_apply`; a vector of the tangent
  -- space at `x` is one only by unfolding `TangentSpace`, which rewriting does not do.
  have key (w : E) :
      (hyperboloidGraphMetric E k).toNondegenerateMetric x (√(1 + ‖x‖ ^ 2) • x : E) w =
        fderiv ℝ (fun y : E ↦ √(1 + ‖y‖ ^ 2)) x w := by
    rw [metric_apply, coeff_comm, coeff_smul_right, coeff_self_right,
      (hasFDerivAt_sqrt_add_norm_sq hL.ne').fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hL.le]
  exact ((eq_gradient_iff _).mpr fun w ↦
    (key w).trans (mvfderiv_eq_fderiv_apply _ x w).symm).symm

/-- **The Hessian of the height function** `L(x) = √(1 + ‖x‖²)` for the hyperbolic metric `h` on the
graph is `L h`: `∇_v (grad L) = L v`. -/
theorem leviCivita_gradient_sqrt_one_add_norm_sq_hyperboloidGraphMetric
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    cov ((hyperboloidGraphMetric E k).toNondegenerateMetric.gradient
      fun y : E ↦ √(1 + ‖y‖ ^ 2)) x v = √(1 + ‖x‖ ^ 2) • v := by
  have hL : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd := hasFDerivAt_sqrt_add_norm_sq (b := 1) (x := x) hL.ne'
  have hc (v : E) : (√(1 + ‖x‖ ^ 2))⁻¹ * ⟪x, v⟫_ℝ -
      √(1 + ‖x‖ ^ 2) * (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) = 0 := by
    field_simp
    rw [Real.sq_sqrt hL.le]
    ring
  -- `key` is the statement for a vector of `E`, which is the tangent space at `x` by definition, as
  -- `leviCivita_fun_smul_id` takes it.
  have key (v : E) : cov ((hyperboloidGraphMetric E k).toNondegenerateMetric.gradient
      fun y : E ↦ √(1 + ‖y‖ ^ 2)) x v = (√(1 + ‖x‖ ^ 2) • v : E) := by
    rw [funext (gradient_sqrt_one_add_norm_sq_hyperboloidGraphMetric (E := E) (k := k)),
      leviCivita_fun_smul_id hcov hd.differentiableAt, hd.fderiv, smul_apply, innerSL_apply_apply,
      smul_eq_mul, hc v, zero_smul, zero_add]
  exact key v

end TauCeti.Manifold
