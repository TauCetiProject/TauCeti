/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The hyperbolic cosine of the distance to a base point

On the upper half-space model `{(x, t) | 0 < t}` of `E × ℝ` with the hyperbolic metric
`g = (‖dx‖² + dt²) / t²`, consider

`u(x, t) = (‖x‖² + t² + 1) / (2 t)`,

the hyperbolic cosine of the distance to the base point `(0, 1)`
(`TauCeti.UpperHalfSpace.coshDistBase_eq_cosh_dist`). This file proves that `u` satisfies

* `Hess u = u · g` (`TauCeti.UpperHalfSpace.hessian_coshDistBase`),
* `u ≥ 1` (`TauCeti.UpperHalfSpace.one_le_coshDistBase`), and
* `|du|² = u² - 1` (`TauCeti.UpperHalfSpace.norm_mgradient_coshDistBase_sq`),

so that the gradient of `u` vanishes exactly at the base point
(`TauCeti.UpperHalfSpace.mgradient_coshDistBase_eq_zero_iff`), and for `R ≠ 0` the value
`cosh R` is a regular value of `u` with `|du| = sinh |R|` on its level set
(`TauCeti.UpperHalfSpace.norm_mgradient_coshDistBase_of_eq_cosh`). These identities show that the
hyperbolic balls `{u ≤ cosh R}` are strictly convex regular domains.

The Hessian is computed on constant coordinate fields from the Levi-Civita connection
`TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply`.

## Main definitions

* `TauCeti.UpperHalfSpace.coshDistBase`: the function `u(x, t) = (‖x‖² + t² + 1) / (2 t)`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Bundle Manifold TauCeti.Manifold CovariantDerivative Real
open scoped ContDiff Manifold InnerProductSpace Gradient

noncomputable section

namespace TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- The function `u(x, t) = (‖x‖² + t² + 1) / (2 t)` on the upper half-space, written with the
Euclidean norm `‖(x, t)‖² = ‖x‖² + t²` of `E × ℝ`. It is the hyperbolic cosine of the distance to
the base point `(0, 1)` (`TauCeti.UpperHalfSpace.coshDistBase_eq_cosh_dist`). -/
def coshDistBase (y : UpperHalfSpace E) : ℝ :=
  (‖(y : P)‖ ^ 2 + 1) / (2 * height y)

/-- Unfolding lemma for `TauCeti.UpperHalfSpace.coshDistBase`. -/
theorem coshDistBase_def (y : UpperHalfSpace E) :
    coshDistBase y = (‖(y : P)‖ ^ 2 + 1) / (2 * height y) := by
  rw [coshDistBase]

/-- `u(x, t) = (‖x‖² + t² + 1) / (2 t)`. -/
theorem coshDistBase_eq (y : UpperHalfSpace E) :
    coshDistBase y = (‖(y : P).fst‖ ^ 2 + height y ^ 2 + 1) / (2 * height y) := by
  rw [coshDistBase_def, WithLp.prod_norm_sq_eq_of_L2, snd_coe, Real.norm_eq_abs, sq_abs]

/-- The defining relation `2 t u = ‖(x, t)‖² + 1`. -/
theorem two_mul_height_mul_coshDistBase (y : UpperHalfSpace E) :
    2 * height y * coshDistBase y = ‖(y : P)‖ ^ 2 + 1 := by
  rw [coshDistBase_def]
  field_simp [(height_pos y).ne']

variable [InnerProductSpace ℝ E]

/-- `u` is the hyperbolic cosine of the distance to the base point `(0, 1)`. -/
theorem coshDistBase_eq_cosh_dist (y : UpperHalfSpace E) :
    coshDistBase y = cosh (dist y basePoint) := by
  rw [cosh_dist, height_basePoint, coe_basePoint, dist_eq_norm, coshDistBase_def]
  have hy := height_pos y
  have hn : ‖(y : P) - WithLp.toLp 2 (0, 1)‖ ^ 2 = ‖(y : P)‖ ^ 2 - 2 * height y + 1 := by
    rw [@norm_sub_sq_real, ← snd_coe]
    simp [WithLp.prod_inner_apply]
  rw [hn]
  field_simp
  ring

/-- `u ≥ 1`. -/
theorem one_le_coshDistBase (y : UpperHalfSpace E) : 1 ≤ coshDistBase y := by
  rw [coshDistBase_eq_cosh_dist]
  exact one_le_cosh _

/-- `u > 0`. -/
theorem coshDistBase_pos (y : UpperHalfSpace E) : 0 < coshDistBase y :=
  one_pos.trans_le (one_le_coshDistBase y)

/-- `u = 1` at the base point. -/
@[simp] theorem coshDistBase_basePoint : coshDistBase (basePoint : UpperHalfSpace E) = 1 := by
  simp [coshDistBase_eq_cosh_dist]

/-! ### Calculus of the model function on `E × ℝ` -/

/-- The model function `p ↦ (‖p‖² + 1) / (2 p.snd)` on `E × ℝ`. -/
private def model (p : P) : ℝ := (‖p‖ ^ 2 + 1) / (2 * p.snd)

omit [InnerProductSpace ℝ E] in
private theorem coshDistBase_eq_model (y : UpperHalfSpace E) : coshDistBase y = model (coe y) := by
  rw [coshDistBase_def, model, snd_coe]

omit [InnerProductSpace ℝ E] in
private theorem coshDistBase_eq_model_comp :
    (coshDistBase : UpperHalfSpace E → ℝ) = model ∘ coe :=
  funext coshDistBase_eq_model

omit [InnerProductSpace ℝ E] in
private theorem snd_coe_ne_zero (x : UpperHalfSpace E) : (coe x).snd ≠ 0 := by
  rw [snd_coe]
  exact (height_pos x).ne'

/-- The derivative of the model function. -/
private def modelDeriv (p : P) : P →L[ℝ] ℝ :=
  (p.snd)⁻¹ • (innerSL ℝ p - model p • WithLp.sndL 2 ℝ E ℝ)

private theorem modelDeriv_apply (p a : P) :
    modelDeriv p a = (inner ℝ p a - model p * a.snd) / p.snd := by
  simp [modelDeriv, div_eq_inv_mul]

private theorem hasFDerivAt_inv_snd {p : P} (hp : p.snd ≠ 0) :
    HasFDerivAt (fun q : P ↦ (q.snd)⁻¹) (-(p.snd ^ 2)⁻¹ • WithLp.sndL 2 ℝ E ℝ) p :=
  (hasDerivAt_inv hp).comp_hasFDerivAt p (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt

private theorem hasFDerivAt_model {p : P} (hp : p.snd ≠ 0) :
    HasFDerivAt model (modelDeriv p) p := by
  have hc : HasFDerivAt (fun q : P ↦ (‖q‖ ^ 2 + 1) / 2) ((2 : ℝ)⁻¹ • 2 • innerSL ℝ p) p := by
    simpa [div_eq_mul_inv, mul_comm] using
      (((hasFDerivAt_id p).norm_sq).add_const 1).mul_const (2 : ℝ)⁻¹
  have h := hc.mul (hasFDerivAt_inv_snd hp)
  convert h using 1
  · funext q
    simp only [model, Pi.mul_apply]
    ring
  · ext a
    simp only [modelDeriv, model, smul_apply, sub_apply, coe_innerSL_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
      WithLp.sndL_apply, smul_eq_mul, add_apply, neg_mul, mul_neg, smul_add, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
    ring

private theorem contDiffAt_model {p : P} (hp : p.snd ≠ 0) : ContDiffAt ℝ ω model p :=
  ((contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const).div
    (contDiffAt_const.mul (WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt) (mul_ne_zero two_ne_zero hp)

/-- The directional derivative `p ↦ du_p(w)` of the model function. -/
private theorem hasFDerivAt_modelDeriv_apply {p : P} (hp : p.snd ≠ 0) (w : P) :
    HasFDerivAt (fun q : P ↦ modelDeriv q w)
      ((p.snd)⁻¹ • (innerSL ℝ w - w.snd • modelDeriv p) -
        ((p.snd ^ 2)⁻¹ * (inner ℝ p w - model p * w.snd)) • WithLp.sndL 2 ℝ E ℝ) p := by
  have h1 : HasFDerivAt (fun q : P ↦ inner ℝ q w) (innerSL ℝ w) p := by
    have := (innerSL ℝ w).hasFDerivAt (x := p)
    convert this using 1
    funext q
    simp only [innerSL_apply_apply]
    exact real_inner_comm _ _
  have hnum : HasFDerivAt (fun q : P ↦ inner ℝ q w - model q * w.snd)
      (innerSL ℝ w - w.snd • modelDeriv p) p := by
    convert h1.sub ((hasFDerivAt_model hp).mul_const w.snd) using 1
  have h := (hasFDerivAt_inv_snd hp).mul hnum
  convert h using 1
  · funext q
    rw [Pi.mul_apply, modelDeriv_apply, div_eq_inv_mul]
  · ext a
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply,
      conj_trivial, sub_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, WithLp.sndL_apply,
      add_apply, neg_mul, mul_neg]
    ring

/-- The model-space identity behind `Hess u = u g`: the derivative of `p ↦ du_p(b)` in the
direction `a`, minus `du_p` of the Levi-Civita connection term `∇_a b`, is `u ⟪a, b⟫ / t²`. -/
private theorem modelDeriv_hessian {p : P} (hp : p.snd ≠ 0) (a b : P) :
    ((p.snd)⁻¹ • (innerSL ℝ b - b.snd • modelDeriv p) -
          ((p.snd ^ 2)⁻¹ * (inner ℝ p b - model p * b.snd)) • WithLp.sndL 2 ℝ E ℝ) a -
        modelDeriv p ((p.snd)⁻¹ • (inner ℝ a b • WithLp.toLp 2 (0, 1) - a.snd • b - b.snd • a)) =
      model p * (inner ℝ a b / p.snd ^ 2) := by
  have he : inner ℝ p (WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P) = p.snd := by
    simp [WithLp.prod_inner_apply]
  simp only [modelDeriv_apply, sub_apply, smul_apply, coe_innerSL_apply, smul_eq_mul,
    WithLp.sndL_apply, WithLp.smul_snd, WithLp.sub_snd, WithLp.toLp_snd, mul_one,
    real_inner_smul_right, inner_sub_right, he]
  rw [real_inner_comm b a]
  field_simp
  ring

/-! ### Reading manifold derivatives in the model -/

/-- The differential of `u` read in the model: `du(a) = (⟪(x, t), a⟫ - u aₜ) / t`. -/
theorem mvfderiv_coshDistBase_apply (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J coshDistBase x v =
      (inner ℝ (x : P) (tangentSpaceCastModel J x v) -
        coshDistBase x * (tangentSpaceCastModel J x v).snd) / height x := by
  have hx := snd_coe_ne_zero x
  conv_lhs => rw [← (tangentSpaceCastModel J x).symm_apply_apply v, coshDistBase_eq_model_comp]
  rw [mvfderiv_comp_coe_apply (hasFDerivAt_model hx).differentiableAt,
    (hasFDerivAt_model hx).fderiv, modelDeriv_apply, snd_coe, coshDistBase_eq_model]

/-- The differential of `u` on the tangent vector with model reading `c` is the derivative of the
model function. -/
private theorem mvfderiv_coshDistBase_symm_apply (x : UpperHalfSpace E) (c : P) :
    mvfderiv J coshDistBase x ((tangentSpaceCastModel J x).symm c) = modelDeriv (coe x) c := by
  have hx := snd_coe_ne_zero x
  rw [coshDistBase_eq_model_comp, mvfderiv_comp_coe_apply (hasFDerivAt_model hx).differentiableAt,
    (hasFDerivAt_model hx).fderiv]

/-- `u` is analytic on the upper half-space. -/
theorem contMDiff_coshDistBase : ContMDiff J 𝓘(ℝ) ω (coshDistBase : UpperHalfSpace E → ℝ) := by
  intro x
  have hx := snd_coe_ne_zero x
  rw [coshDistBase_eq_model_comp]
  exact (contDiffAt_model hx).contMDiffAt.comp x (contMDiff_coe x)

/-! ### The gradient and `|du|² = u² - 1` -/

variable [FiniteDimensional ℝ E]

/-- The hyperbolic gradient of `u` is `t ((x, t) - u eₜ)` in the model, where `eₜ` is the vertical
unit vector. -/
theorem mgradient_coshDistBase (x : UpperHalfSpace E) :
    mgradient J coshDistBase x =
      (tangentSpaceCastModel J x).symm
        (height x • ((x : P) - coshDistBase x • WithLp.toLp 2 (0, 1))) := by
  symm
  rw [eq_mgradient_iff]
  intro v
  rw [inner_def, mvfderiv_coshDistBase_apply, ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have h : inner ℝ (WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P) (tangentSpaceCastModel J x v) =
      (tangentSpaceCastModel J x v).snd := by
    simp [WithLp.prod_inner_apply]
  rw [h]
  field_simp [(height_pos x).ne']

/-- `|du|² = u² - 1` for the hyperbolic metric. -/
theorem norm_mgradient_coshDistBase_sq (x : UpperHalfSpace E) :
    ‖mgradient J coshDistBase x‖ ^ 2 = coshDistBase x ^ 2 - 1 := by
  have h1 : inner ℝ (x : P) (WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P) = height x := by
    rw [← snd_coe]
    simp [WithLp.prod_inner_apply]
  have h2 : ‖(WithLp.toLp 2 ((0 : E), (1 : ℝ)) : P)‖ = 1 := by simp
  have key : ‖(x : P) - coshDistBase x • WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ ^ 2 =
      coshDistBase x ^ 2 - 1 := by
    rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, h1, h2, Real.norm_eq_abs, mul_one,
      sq_abs]
    linarith [two_mul_height_mul_coshDistBase x]
  rw [mgradient_coshDistBase, norm_def, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (height_pos x), mul_div_cancel_left₀ _ (height_pos x).ne', key]

/-- The gradient of `u` vanishes exactly at the base point `(0, 1)`. -/
theorem mgradient_coshDistBase_eq_zero_iff (x : UpperHalfSpace E) :
    mgradient J coshDistBase x = 0 ↔ x = basePoint := by
  constructor
  · intro h
    have h0 := norm_mgradient_coshDistBase_sq x
    rw [h, norm_zero] at h0
    have hu : coshDistBase x = 1 := by nlinarith [one_le_coshDistBase x]
    rw [coshDistBase_eq_cosh_dist] at hu
    by_contra hne
    exact (one_lt_cosh.2 (dist_ne_zero.2 hne)).ne' hu
  · rintro rfl
    have h := norm_mgradient_coshDistBase_sq (basePoint : UpperHalfSpace E)
    rw [coshDistBase_basePoint] at h
    simpa using h

/-- On the level set `{u = cosh R}` the gradient of `u` has length `sinh |R|`; for `R ≠ 0` it is
nonzero, so `cosh R` is a regular value of `u`. -/
theorem norm_mgradient_coshDistBase_of_eq_cosh {x : UpperHalfSpace E} {R : ℝ}
    (h : coshDistBase x = cosh R) :
    ‖mgradient J coshDistBase x‖ = sinh |R| := by
  have hs : 0 ≤ sinh |R| := sinh_nonneg_iff.2 (abs_nonneg R)
  rw [← sq_eq_sq₀ (norm_nonneg _) hs, norm_mgradient_coshDistBase_sq, h, ← cosh_abs,
    cosh_sq]
  ring

/-- For `R ≠ 0`, the gradient of `u` does not vanish on the level set `{u = cosh R}`. -/
theorem mgradient_coshDistBase_ne_zero_of_eq_cosh {x : UpperHalfSpace E} {R : ℝ} (hR : R ≠ 0)
    (h : coshDistBase x = cosh R) :
    mgradient J coshDistBase x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_mgradient_coshDistBase_of_eq_cosh h]
  exact (sinh_pos_iff.2 (abs_pos.2 hR)).ne'

/-! ### `Hess u = u g` -/

/-- The Hessian of `u` for the hyperbolic metric is `u` times the metric: `Hess u = u g`. -/
theorem hessian_coshDistBase (x : UpperHalfSpace E) (v w : TangentSpace J x) :
    hessian J coshDistBase x v w = coshDistBase x * inner ℝ v w := by
  set a := tangentSpaceCastModel J x v
  set b := tangentSpaceCastModel J x w
  have hv : v = constantField a x := by simp [a]
  have hw : w = constantField b x := by simp [b]
  have hx := snd_coe_ne_zero x
  have hW : MDifferentiableAt J ((J).prod J)
      (fun y ↦ (⟨y, constantField b y⟩ : TangentBundle J (UpperHalfSpace E))) x :=
    (contMDiff_constantField b x).mdifferentiableAt (by simp)
  rw [hv, hw, hessian_apply_eq_mvfderiv_sub x
    ((contMDiff_coshDistBase x).of_le (by simp)) (constantField a) (constantField b) hW]
  -- The first term: the derivative of `y ↦ du_y(b)`.
  have hfun : (fun y ↦ mvfderiv J coshDistBase y (constantField b y)) =
      (fun q : P ↦ modelDeriv q b) ∘ coe := by
    funext y
    rw [constantField_apply, mvfderiv_coshDistBase_symm_apply, Function.comp_apply]
  rw [hfun, constantField_apply, mvfderiv_comp_coe_apply
    (hasFDerivAt_modelDeriv_apply hx b).differentiableAt,
    (hasFDerivAt_modelDeriv_apply hx b).fderiv]
  -- The second term: `du(∇_a b)` with the Levi-Civita connection of constant fields.
  have hcov : leviCivitaConnection J (UpperHalfSpace E) (constantField b) x
      ((tangentSpaceCastModel J x).symm a) =
      (tangentSpaceCastModel J x).symm
        ((height x)⁻¹ • (inner ℝ a b • WithLp.toLp 2 (0, 1) - a.snd • b - b.snd • a)) := by
    apply (tangentSpaceCastModel J x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, leviCivitaConnection_const_apply]
  rw [hcov, mvfderiv_coshDistBase_symm_apply, inner_def, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    coshDistBase_eq_model, ← snd_coe]
  exact modelDeriv_hessian hx a b

/-! ### Checks at explicit points -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- At `(0, 2)`, `u = cosh (log 2)`, which is `5/4` (`Real.cosh_log`). -/
theorem coshDistBase_zero_two :
    coshDistBase (mk (WithLp.toLp 2 ((0 : E), (2 : ℝ))) (by simp)) = cosh (log 2) := by
  rw [coshDistBase_eq, coe_mk, height_mk, cosh_log two_pos]
  norm_num

/-- At `(0, 2)`, `|du| = sinh (log 2)`, which is `3/4` (`Real.sinh_log`). -/
theorem norm_mgradient_coshDistBase_zero_two :
    ‖mgradient J coshDistBase (mk (WithLp.toLp 2 ((0 : E), (2 : ℝ))) (by simp))‖ =
      sinh (log 2) := by
  rw [norm_mgradient_coshDistBase_of_eq_cosh coshDistBase_zero_two,
    abs_of_pos (log_pos one_lt_two)]

end TauCeti.UpperHalfSpace
