/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The hyperboloid has constant curvature `-1`

Let `h` be the hyperbolic metric `TauCeti.Manifold.hyperboloidGraphMetric` on a finite-dimensional
inner product space `E`, induced from Minkowski space `ℝ × E` on the graph of `L(x) = √(1 + ‖x‖²)`,

`h_x(v, w) = ⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`.

Its Levi-Civita connection differentiates constant vector fields `w` and the position field
`P(x) = x` by

`∇_v w = -h(v, w) P` and `∇_v P = v - (⟪x, v⟫ / (1 + ‖x‖²)) P`.

So `h` has constant curvature `-1`. The gradient of the height function `L` is `L P`, and
`∇_v (grad L) = L v`: the Hessian of `L` is `L h`.

## Main results

* `TauCeti.Manifold.leviCivita_hyperboloidGraphMetric_const` and
  `TauCeti.Manifold.leviCivita_hyperboloidGraphMetric_id`: the two derivatives above.
* `TauCeti.Manifold.curvatureTensor_hyperboloidGraphMetric`: constant curvature `-1`.
* `TauCeti.Manifold.gradient_sqrt_hyperboloidGraphMetric` and
  `TauCeti.Manifold.leviCivita_gradient_sqrt_hyperboloidGraphMetric`: the gradient and the Hessian
  of the height function.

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

private theorem metric_apply (x v w : E) :
    (hyperboloidGraphMetric E k).toNondegenerateMetric x v w = coeff x v w :=
  (ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ x v w).trans
    (hyperboloidGraphMetric_inner x v w)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the pairing of two constant fields. -/
private theorem hasFDerivAt_coeff (v w x : E) :
    HasFDerivAt (fun y : E ↦ coeff y v w)
      (((2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) -
        (⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2)) • innerSL ℝ v - (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) • innerSL ℝ w) x := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h (v : E) : HasFDerivAt (fun y : E ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y ↦ real_inner_comm _ _)
  have hn : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h' := (((h v).mul (h w)).mul ((hasDerivAt_inv hL).comp_hasFDerivAt x hn)).const_sub ⟪v, w⟫_ℝ
  refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext u
    simp
    field_simp
    ring
  · simp [coeff, div_eq_mul_inv]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the pairing of the position field with a constant field. -/
private theorem hasFDerivAt_coeff_self (w x : E) :
    HasFDerivAt (fun y : E ↦ coeff y y w)
      ((1 / (1 + ‖x‖ ^ 2)) • innerSL ℝ w - (2 * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h (v : E) : HasFDerivAt (fun y : E ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun y ↦ real_inner_comm _ _)
  have hn : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h' := (h w).mul ((hasDerivAt_inv hL).comp_hasFDerivAt x hn)
  refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext u
    simp
    field_simp
    ring
  · have hy : (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
    simp [coeff]
    field_simp
    ring

omit [FiniteDimensional ℝ E] in
private theorem coeff_comm (x v w : E) : coeff x v w = coeff x w v := by
  rw [coeff, coeff, real_inner_comm, mul_comm ⟪x, v⟫_ℝ]

private theorem eq_of_forall_coeff {x a b : E} (h : ∀ z, coeff x a z = coeff x b z) : a = b := by
  refine sub_eq_zero.mp (((hyperboloidGraphMetric E ∞).toNondegenerateMetric.nondegenerate x).1 _
    fun z ↦ ?_)
  refine (ContinuousLinearMap.toBilinForm_apply _ _ _).trans ((metric_apply x (a - b) z).trans ?_)
  have key (z : E) : coeff x (a - b) z = coeff x a z - coeff x b z := by
    simp only [coeff, inner_sub_left, inner_sub_right]
    ring
  exact (key z).trans (sub_eq_zero.mpr (h z))

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_field {X : E → E} {x : E} (hX : DifferentiableAt ℝ X x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) y (X y)) x :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hX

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
  have h := hcov.two_apply_eq_koszul (mdifferentiableAt_field hX) (mdifferentiableAt_field hY)
    (mdifferentiableAt_field hZ)
  have hm (V W : E → E) : (fun y ↦ (hyperboloidGraphMetric E k).toNondegenerateMetric y (V y)
      (W y)) = fun y ↦ coeff y (V y) (W y) := funext fun y ↦ metric_apply y _ _
  have hK (X Y Z : Π y : E, TangentSpace 𝓘(ℝ, E) y) :
      (hyperboloidGraphMetric E k).toNondegenerateMetric.koszul X Y Z x = _ :=
    ContMDiffNondegenerateMetric.koszul_apply _ X Y Z x
  simp only [mvfderiv_eq_fderiv_apply, mlieBracket_eq_lieBracket] at hK
  have h' := h.trans (hK X Y Z)
  rw [← hm, ← hm, ← hm, ← metric_apply (k := k), ← metric_apply (k := k),
    ← metric_apply (k := k)]
  exact (congrArg (2 * ·) (metric_apply (k := k) x _ _).symm).trans h'

omit [FiniteDimensional ℝ E] in
private theorem lieBracket_const (v w x : E) : lieBracket ℝ (fun _ ↦ v) (fun _ ↦ w) x = 0 := by
  simp [lieBracket]

/-- For the hyperbolic metric `h` on the graph, a constant vector field `w` has covariant derivative
`∇_v w = -h(v, w) x` at `x`. -/
theorem leviCivita_hyperboloidGraphMetric_const
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (w x v : E) :
    cov (fun _ ↦ w) x v = ((-(hyperboloidGraphMetric E k).inner x v w) • x : E) := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have hg : (hyperboloidGraphMetric E k).inner x v w = coeff x v w :=
    hyperboloidGraphMetric_inner x v w
  rw [hg]
  refine eq_of_forall_coeff (x := x) fun z ↦ ?_
  have h := two_coeff_eq hcov (X := fun _ ↦ v) (Y := fun _ ↦ w) (Z := fun _ ↦ z)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _) (x := x)
  rw [lieBracket_const, lieBracket_const, lieBracket_const, (hasFDerivAt_coeff _ _ _).fderiv,
    (hasFDerivAt_coeff _ _ _).fderiv, (hasFDerivAt_coeff _ _ _).fderiv] at h
  refine mul_left_cancel₀ two_ne_zero (h.trans ?_)
  simp [coeff, inner_smul_left, inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- For the hyperbolic metric on the graph, the position field `P(x) = x` has covariant derivative
`∇_v P = v - (⟪x, v⟫ / (1 + ‖x‖²)) x` at `x`. -/
theorem leviCivita_hyperboloidGraphMetric_id
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x v : E) :
    cov (fun y ↦ y) x v = (v - (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) • x : E) := by
  have hL : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  refine eq_of_forall_coeff (x := x) fun z ↦ ?_
  have h := two_coeff_eq hcov (X := fun _ ↦ v) (Y := fun y ↦ y) (Z := fun _ ↦ z)
    (differentiableAt_const _) differentiableAt_id (differentiableAt_const _) (x := x)
  have h1 : lieBracket ℝ (fun _ ↦ v) (fun y ↦ y) x = v := by simp [lieBracket]
  have h2 : lieBracket ℝ (fun y ↦ y) (fun _ ↦ z) x = -z := by simp [lieBracket]
  have h3 : (fun y ↦ coeff y v y) = fun y ↦ coeff y y v := funext fun y ↦ coeff_comm _ _ _
  rw [h1, h2, h3, lieBracket_const, (hasFDerivAt_coeff_self _ _).fderiv,
    (hasFDerivAt_coeff _ _ _).fderiv, (hasFDerivAt_coeff_self _ _).fderiv] at h
  refine mul_left_cancel₀ two_ne_zero (h.trans ?_)
  simp [coeff, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_comm]
  field_simp
  ring

private theorem hyperboloidGraphMetric_inner_eq_coeff (x v w : E) :
    (hyperboloidGraphMetric E k).inner x v w = coeff x v w :=
  hyperboloidGraphMetric_inner x v w

/-- The covariant derivative of a multiple of the position field. -/
private theorem leviCivita_smul_id
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    {a : E → ℝ} {a' : E →L[ℝ] ℝ} {x : E} (ha : HasFDerivAt a a' x) (v : E) :
    cov (fun y ↦ (a y • y : E)) x v =
      (a' v • x + a x • (v - (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) • x) : E) := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz (σ := fun y : E ↦ y) (g := a) (x := x)
    (mdifferentiableAt_field differentiableAt_id) ha.differentiableAt.mdifferentiableAt
  have h' := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ A v) h
  have hd : mvfderiv 𝓘(ℝ, E) a x v = a' v :=
    (mvfderiv_eq_fderiv_apply a x v).trans (congrArg (fun A : E →L[ℝ] ℝ ↦ A v) ha.fderiv)
  refine h'.trans (Eq.trans ?_ (add_comm _ _))
  exact congrArg₂ (fun (b c : E) ↦ a x • b + c) (leviCivita_hyperboloidGraphMetric_id hcov x v)
    (congrArg (fun r : ℝ ↦ r • x) hd)

/-- **The hyperboloid has constant curvature `-1`**: `R(u, v) w = -(h(v, w) u - h(u, w) v)` for the
hyperbolic metric `h` on the graph. -/
theorem curvatureTensor_hyperboloidGraphMetric [ContMDiffCovariantDerivative cov ∞]
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : E) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    cov.curvatureTensor x u v w =
      (-1 : ℝ) • ((hyperboloidGraphMetric E k).inner x v w • u -
        (hyperboloidGraphMetric E k).inner x u w • v) := by
  have key (u v w : E) : cov.curvatureTensor x u v w =
      ((-1 : ℝ) • (coeff x v w • u - coeff x u w • v) : E) := by
    have hs (w : E) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) y w) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hvw (v : E) : (fun y ↦ cov (fun _ ↦ w) y v) = fun y ↦ (-coeff y v w • y : E) :=
      funext fun y ↦ by
        rw [leviCivita_hyperboloidGraphMetric_const hcov, hyperboloidGraphMetric_inner_eq_coeff]
    have h := (cov.curvatureTensor_apply x (hs u) (hs v) (hs w)).trans
      (cov.curvatureOperator_apply _ _ _ _)
    -- `∇_a ∇_b w = ∇_a (-h(b, w) P)` for constant fields `a`, `b`.
    have h2 (a b : E) := (congrArg (fun σ : Π y : E, TangentSpace 𝓘(ℝ, E) y ↦ cov σ x a)
      (hvw b)).trans (leviCivita_smul_id hcov (hasFDerivAt_coeff b w x).neg a)
    have h3 : cov (fun _ ↦ w) x (mlieBracket 𝓘(ℝ, E) (fun _ ↦ u) (fun _ ↦ v) x) = (0 : E) :=
      (congrArg _ ((congrFun (mlieBracket_eq_lieBracket (V := fun _ ↦ u) (W := fun _ ↦ v))
        x).trans (lieBracket_const u v x))).trans (map_zero _)
    refine h.trans ((congrArg₂ (fun a b : E ↦ a - b)
      (congrArg₂ (fun a b : E ↦ a - b) (h2 u v) (h2 v u)) h3).trans ?_)
    simp only [neg_apply, Pi.neg_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      coeff, real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]
    match_scalars
    · field_simp
      ring
    · ring
    · ring
  exact (key u v w).trans (congrArg₂ (fun a b : ℝ ↦ ((-1 : ℝ) • (a • u - b • v) : E))
    (hyperboloidGraphMetric_inner_eq_coeff x v w).symm
    (hyperboloidGraphMetric_inner_eq_coeff x u w).symm)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the height function `x ↦ √(1 + ‖x‖²)`. -/
private theorem hasFDerivAt_height (x : E) :
    HasFDerivAt (fun y : E ↦ √(1 + ‖y‖ ^ 2)) ((1 / √(1 + ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hn : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  refine (hn.sqrt (by positivity)).congr_fderiv ?_
  ext u
  simp
  ring

/-- For the hyperbolic metric on the graph, the gradient of the height function
`L(x) = √(1 + ‖x‖²)` is `L P`, with `P(x) = x` the position field. -/
theorem gradient_sqrt_hyperboloidGraphMetric (x : E) :
    (hyperboloidGraphMetric E k).toNondegenerateMetric.gradient (fun y : E ↦ √(1 + ‖y‖ ^ 2)) x =
      (√(1 + ‖x‖ ^ 2) • x : E) := by
  have hL : 0 < 1 + ‖x‖ ^ 2 := by positivity
  refine ((eq_gradient_iff _).mpr fun w ↦ ?_).symm
  refine (metric_apply x _ w).trans (Eq.trans ?_ ((mvfderiv_eq_fderiv_apply _ x w).trans
    (congrArg (fun A : E →L[ℝ] ℝ ↦ A w) (hasFDerivAt_height x).fderiv)).symm)
  have hs := Real.sq_sqrt hL.le
  have hs0 := (Real.sqrt_pos.mpr hL).ne'
  have key (w : E) : coeff x (√(1 + ‖x‖ ^ 2) • x) w = 1 / √(1 + ‖x‖ ^ 2) * ⟪x, w⟫_ℝ := by
    simp only [coeff, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    linear_combination ⟪x, w⟫_ℝ * hs
  exact key w

/-- **The Hessian of the height function** `L(x) = √(1 + ‖x‖²)` for the hyperbolic metric `h` on the
graph is `L h`: `∇_v (grad L) = L v`. -/
theorem leviCivita_gradient_sqrt_hyperboloidGraphMetric
    (hcov : (hyperboloidGraphMetric E k).toNondegenerateMetric.IsLeviCivitaConnection cov)
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    cov ((hyperboloidGraphMetric E k).toNondegenerateMetric.gradient
      fun y : E ↦ √(1 + ‖y‖ ^ 2)) x v = √(1 + ‖x‖ ^ 2) • v := by
  have hL : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs := Real.sq_sqrt hL.le
  have hs0 := (Real.sqrt_pos.mpr hL).ne'
  have hgrad := funext (gradient_sqrt_hyperboloidGraphMetric (E := E) (k := k))
  have key (v : E) : ((1 / √(1 + ‖x‖ ^ 2)) • innerSL ℝ x) v • x +
      √(1 + ‖x‖ ^ 2) • (v - (⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)) • x) = √(1 + ‖x‖ ^ 2) • v := by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    match_scalars
    · field_simp
      linear_combination -⟪x, v⟫_ℝ * hs
    · ring
  exact (congrArg (fun σ : Π y : E, TangentSpace 𝓘(ℝ, E) y ↦ cov σ x v) hgrad).trans
    ((leviCivita_smul_id hcov (hasFDerivAt_height x) v).trans (key v))

end TauCeti.Manifold
