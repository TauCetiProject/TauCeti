/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProjectiveBall
public import TauCeti.Geometry.Manifold.Complex.Ball.KahlerForm
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.KahlerPotential

/-!
# `U(1, n)` acts on the complex unit ball by holomorphic isometries

The group `U(1, q)` acts on the open unit ball of `EuclideanSpace ℂ q` by the fractional linear
maps `Matrix.GeneralLinearGroup.ballMap`. The action is holomorphic and transitive, and it
preserves the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)` of the ball
(`TauCeti.ComplexUnitBall.kahlerForm`), and hence its Riemannian metric. This makes the unit ball a
homogeneous Kähler manifold, the ball model of complex hyperbolic space.

## Main definitions

* `TauCeti.ComplexUnitBall.instMulAction`: the action of `U(1, q)` on the ball.
* `TauCeti.ComplexUnitBall.unitaryToIsom`: the homomorphism from `U(1, q)` to the group of
  Riemannian isometries of the ball.

## Main results

* `TauCeti.ComplexUnitBall.instContMDiffConstSMul`: the action is by holomorphic maps.
* `TauCeti.ComplexUnitBall.instIsPretransitive`: the action is transitive.
* `TauCeti.ComplexUnitBall.homeomorphBall_smul`: it corresponds to the action of `PU(1, q)` on the
  subtype `Metric.ball 0 1`.
* `TauCeti.ComplexUnitBall.mpullback_smul_kahlerForm`: the Kähler form is `U(1, q)`-invariant.
* `TauCeti.ComplexUnitBall.inner_mfderiv_smul`: the metric is `U(1, q)`-invariant.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- An element `g` of `U(1, q)` sends a point `x` of the open unit ball to `ballMap g x`. -/
instance instSMul :
    SMul (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  smul g x := mk (ballMap g x) ((norm_ballMap_lt_one_iff g.property
    (ballMapDenom_ne_zero g.property x.norm_coe_lt_one.le)).2 x.norm_coe_lt_one)

/-- The action of `U(1, q)` on the ball is by fractional linear maps. -/
@[simp]
theorem coe_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    ((g • x : ComplexUnitBall (EuclideanSpace ℂ q)) : EuclideanSpace ℂ q) = ballMap g x :=
  coe_mk _ _

/-- `U(1, q)` acts on the open unit ball by fractional linear maps. -/
instance instMulAction :
    MulAction (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  one_smul x := ext (by rw [coe_smul, Subgroup.coe_one, ballMap_one])
  mul_smul g h x := ext <| by
    rw [coe_smul, coe_smul, coe_smul, Subgroup.coe_mul,
      ballMap_mul_of_mem h.property x.norm_coe_lt_one.le]

/-- The homeomorphism `homeomorphBall` carries the action of `g ∈ U(1, q)` on the manifold
`ComplexUnitBall` to the action of the class of `g` in `PU(1, q)` on the ball. -/
@[simp]
theorem homeomorphBall_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    homeomorphBall _ (g • x) =
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) • homeomorphBall _ x :=
  Subtype.ext <| by
    rw [coe_homeomorphBall, coe_smul, ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball,
      coe_homeomorphBall]

/-- **`U(1, q)` acts transitively on the ball.** -/
instance instIsPretransitive : MulAction.IsPretransitive (indefiniteUnitaryGroup (Fin 1) q ℂ)
    (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  (MulAction.isPretransitive_iff_base 0).2 fun x ↦ by
    obtain ⟨g, hg⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq x.norm_coe_lt_one
    exact ⟨g, ext (by rw [coe_smul, coe_zero, hg])⟩

/-- Each element of `U(1, q)` acts on the ball by an analytic map, over every scalar field of `ℂ`;
over `ℂ` itself this says that the action is holomorphic. -/
instance instContMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {n : ℕ∞ω} : ContMDiffConstSMul 𝓘(𝕜, EuclideanSpace ℂ q) n
      (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  contMDiff_const_smul g := by
    rw [← contMDiff_coe_comp_iff, show coe ∘ (g • ·) =
      fun x : ComplexUnitBall (EuclideanSpace ℂ q) ↦ ballMap (g : Matrix.GeneralLinearGroup _ ℂ) x
      from funext (coe_smul g)]
    exact contMDiff_comp_coe fun x hx ↦
      (contDiffAt_ballMap (ballMapDenom_ne_zero g.property hx.le)).restrict_scalars 𝕜

/-- The differential of the action of `g ∈ U(1, q)` on the ball is the derivative of its fractional
linear map, over every scalar field of `ℂ`. -/
@[simp]
theorem mfderiv_smul_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v : EuclideanSpace ℂ q) :
    mfderiv 𝓘(𝕜, EuclideanSpace ℂ q) 𝓘(𝕜, EuclideanSpace ℂ q)
        (g • · : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q))
        x v =
      fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v :=
  mfderiv_apply ((differentiableAt_ballMap (ballMapDenom_ne_zero g.property
    x.norm_coe_lt_one.le)).hasFDerivAt.restrictScalars 𝕜) (coe_smul g) v

/-- The Levi form of the Kähler potential of the ball is `U(1, q)`-invariant. -/
private theorem manifoldLeviForm_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : EuclideanSpace ℂ q) :
    manifoldLeviForm (EuclideanSpace ℂ q) kahlerPotential (g • x)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) =
      manifoldLeviForm (EuclideanSpace ℂ q) kahlerPotential x v w := by
  rw [manifoldLeviForm_kahlerPotential_eq_leviForm, manifoldLeviForm_kahlerPotential_eq_leviForm,
    coe_smul]
  exact leviForm_neg_log_one_sub_norm_sq_ballMap g.property x.norm_coe_lt_one v w

/-- **The Kähler form of the ball is `U(1, q)`-invariant**: `g^* ω = ω` for `g ∈ U(1, q)`. -/
theorem mpullback_smul_kahlerForm (g : indefiniteUnitaryGroup (Fin 1) q ℂ) :
    SmoothForm.mpullback
        (g • · : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q))
        (contMDiff_const_smul g) kahlerForm = kahlerForm := by
  have h (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : EuclideanSpace ℂ q) :
      kahlerForm.eval₂ (g • x) (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) = kahlerForm.eval₂ x v w := by
    simp only [eval₂_kahlerForm_eq_manifoldLeviForm, manifoldLeviForm_smul]
  -- `TangentSpace 𝓘(ℝ, E) x` is the model space `E` only by definition. The Levi forms are
  -- rewritten for vectors of `E` in `h`, and the final `exact` identifies the two types.
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, mfderiv_smul_apply g x v, mfderiv_smul_apply g x w]
  exact h x v w

/-- **The complex hyperbolic metric is `U(1, q)`-invariant**: the differential of the action of
`g ∈ U(1, q)` on the ball preserves inner products. -/
theorem inner_mfderiv_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x) :
    inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (g • ·) x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (g • ·) x w) = inner ℝ v w := by
  have h (v w : EuclideanSpace ℂ q) :
      riemannianMetric.inner (g • x)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) =
      riemannianMetric.inner x v w := by
    simp only [riemannianMetric_inner_eq_manifoldLeviForm, manifoldLeviForm_smul]
  rw [inner_eq_riemannianMetric_inner, inner_eq_riemannianMetric_inner,
    mfderiv_smul_apply g x v, mfderiv_smul_apply g x w]
  -- `h` is stated for vectors of the model space, which `TangentSpace` is by definition.
  exact h v w

/-- The action of `U(1, q)` on the ball, as a homomorphism to the group of Riemannian isometries of
the complex hyperbolic metric. -/
def unitaryToIsom : indefiniteUnitaryGroup (Fin 1) q ℂ →*
    Isom 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  RiemannianIsometry.constSMulHom inner_mfderiv_smul

/-- The isometry given by `g ∈ U(1, q)` sends `x` to `g • x`. -/
@[simp]
theorem unitaryToIsom_apply (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) : unitaryToIsom g x = g • x := by
  rw [unitaryToIsom, RiemannianIsometry.constSMulHom_apply, RiemannianIsometry.constSMul_apply]

end TauCeti.ComplexUnitBall
