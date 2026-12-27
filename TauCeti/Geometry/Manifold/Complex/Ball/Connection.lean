/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Ball.KahlerForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The Levi-Civita connection of the complex unit ball

This file computes the Levi-Civita connection `∇` of the complex hyperbolic metric of the open unit
ball (`TauCeti.ComplexUnitBall.riemannianMetric`) on the vector fields which are constant in the
coordinates of the ambient space `E`:

`∇_u v = (⟪x, u⟫ • v + ⟪x, v⟫ • u) / (1 - ‖x‖²)` at the point `x`.

The right-hand side is complex linear in `u` and in `v`, as it is for the Levi-Civita connection of
a Kähler metric in holomorphic coordinates. In particular `∇` commutes with multiplication by
complex functions up to the derivative of the function
(`TauCeti.ComplexUnitBall.leviCivitaConnection_smul_constantField_apply`), which is how the
curvature is computed from this formula.

The formula is derived from the Koszul formula.

## Main definitions

* `TauCeti.ComplexUnitBall.constantField`: the vector field on the ball with a constant value in
  `E`.

## Main results

* `TauCeti.ComplexUnitBall.constantField_add`, `TauCeti.ComplexUnitBall.constantField_smul`: the
  field is real linear in its value.
* `TauCeti.ComplexUnitBall.contMDiff_constantField`,
  `TauCeti.ComplexUnitBall.mlieBracket_constantField`: constant fields are smooth and commute.
* `TauCeti.ComplexUnitBall.inner_constantField`,
  `TauCeti.ComplexUnitBall.eval₂_kahlerForm_constantField`: the metric and the Kähler form on
  constant fields.
* `TauCeti.ComplexUnitBall.leviCivitaConnection_constantField_apply`: the formula for `∇_u v`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Complex CovariantDerivative Manifold VectorField
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### Constant vector fields -/

section ConstantField

omit [InnerProductSpace ℂ E]
variable [NormedSpace ℝ E]

/-- The vector field on the ball with constant value `v` in the ambient space `E`. -/
def constantField (v : E) (x : ComplexUnitBall E) : TangentSpace 𝓘(ℝ, E) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E) x).symm v

theorem constantField_def (v : E) (x : ComplexUnitBall E) :
    constantField v x = (tangentSpaceCastModel 𝓘(ℝ, E) x).symm v :=
  (rfl)

/-- A constant vector field, read in `E`, is constant. -/
@[simp]
theorem tangentSpaceCastModel_constantField (v : E) (x : ComplexUnitBall E) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (constantField v x) = v :=
  ContinuousLinearEquiv.apply_symm_apply _ v

/-- Every tangent vector of the ball is the value of a constant vector field. -/
@[simp]
theorem constantField_tangentSpaceCastModel (x : ComplexUnitBall E) (v : TangentSpace 𝓘(ℝ, E) x) :
    constantField (tangentSpaceCastModel 𝓘(ℝ, E) x v) x = v :=
  ContinuousLinearEquiv.symm_apply_apply _ v

/-- The value of a constant vector field is additive in the constant. -/
@[simp]
theorem constantField_add (v w : E) (x : ComplexUnitBall E) :
    constantField (v + w) x = constantField v x + constantField w x :=
  map_add _ v w

/-- The value of a constant vector field is homogeneous in the constant. -/
@[simp]
theorem constantField_smul (c : ℝ) (v : E) (x : ComplexUnitBall E) :
    constantField (c • v) x = c • constantField v x :=
  map_smul _ c v

/-- The constant vector field with value `0` vanishes. -/
@[simp]
theorem constantField_zero (x : ComplexUnitBall E) : constantField (0 : E) x = 0 :=
  map_zero _

@[simp]
theorem constantField_neg (v : E) (x : ComplexUnitBall E) :
    constantField (-v) x = -constantField v x :=
  map_neg _ v

@[simp]
theorem constantField_sub (v w : E) (x : ComplexUnitBall E) :
    constantField (v - w) x = constantField v x - constantField w x :=
  map_sub _ v w

/-- The differential of the inclusion of the ball in `E`, as the invertible map which the pullback
of vector fields needs. -/
private theorem mfderiv_coe_eq (x : ComplexUnitBall E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (coe : ComplexUnitBall E → E) x =
      ((tangentSpaceCastModel 𝓘(ℝ, E) x).trans
        (NormedSpace.fromTangentSpace (x : E)).symm).toContinuousLinearMap := by
  ext v
  -- Both identifications of tangent vectors with the model space are the identity.
  exact mfderiv_coe_apply x v

/-- The constant vector fields on the ball are restrictions of those of `E`. -/
private theorem mpullback_coe_const (v : E) :
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) coe (fun _ : E ↦ v : ∀ y : E, TangentSpace 𝓘(ℝ, E) y) =
      constantField v := by
  let A : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ v
  -- Name the dependent field to keep the pullback well typed during rewriting.
  change VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) coe A = constantField v
  funext x
  rw [VectorField.mpullback_apply, mfderiv_coe_eq, ContinuousLinearMap.inverse_equiv]
  -- The two identifications of tangent spaces with `E` are the identity.
  rfl

/-- Constant vector fields on the ball are smooth. -/
theorem contMDiff_constantField [CompleteSpace E] (v : E) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ (⟨y, constantField v y⟩ : TangentBundle 𝓘(ℝ, E) (ComplexUnitBall E))) := by
  rw [← mpullback_coe_const]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField (contMDiff_coe (n := ∞))
      (fun x ↦ by
        rw [mfderiv_coe_eq]
        exact ContinuousLinearMap.isInvertible_equiv) (by simp)

/-- Constant vector fields on the ball are differentiable. -/
theorem mdifferentiableAt_constantField [CompleteSpace E] (v : E) (x : ComplexUnitBall E) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y ↦ (⟨y, constantField v y⟩ : TangentBundle 𝓘(ℝ, E) (ComplexUnitBall E))) x :=
  (contMDiff_constantField v x).mdifferentiableAt (by simp)

/-- Constant vector fields on the ball commute. -/
@[simp]
theorem mlieBracket_constantField [CompleteSpace E] (u v : E) (x : ComplexUnitBall E) :
    mlieBracket 𝓘(ℝ, E) (constantField u) (constantField v) x = 0 := by
  rw [← mpullback_coe_const, ← mpullback_coe_const]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (f := coe)
    (V := fun _ : E ↦ u) (W := fun _ : E ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_coe (n := 2) x) (by simp)
  rw [← h]
  simp only [VectorField.mpullback, mlieBracket_const_model_space, map_zero]

/-- The derivative along a constant vector field of the restriction to the ball of a function on
`E`. -/
theorem mvfderiv_comp_coe_constantField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : ComplexUnitBall E} (hf : HasFDerivAt f L (x : E)) (u : E) :
    mvfderiv 𝓘(ℝ, E) (fun y : ComplexUnitBall E ↦ f y) x (constantField u x) = L u :=
  -- `constantField u x` is `u`, as the identifications of tangent spaces are the identity.
  mfderiv_comp_coe_apply hf u

end ConstantField

/-! ### The connection -/

/-- The derivative of `(1 - ‖x‖²)⁻¹`, as a complex-valued function, in the direction `u` is
`(⟪x, u⟫ + ⟪u, x⟫) / (1 - ‖x‖²)²`. -/
theorem exists_hasFDerivAt_inv_one_sub_norm_sq (x : ComplexUnitBall E) :
    ∃ L : E →L[ℝ] ℂ, HasFDerivAt (fun y : E ↦ (1 - ‖y‖ ^ 2 : ℂ)⁻¹) L (x : E) ∧
      ∀ u, L u = (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 := by
  have hn (y : E) : (inner ℂ y y : ℂ) = (‖y‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K y
  have h0 : (1 - inner ℂ (x : E) (x : E) : ℂ) ≠ 0 := by
    rw [hn]
    exact_mod_cast x.one_sub_norm_sq_pos.ne'
  have h := (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp (x : E)
    (((hasFDerivAt_id (𝕜 := ℝ) (x : E)).inner ℂ (hasFDerivAt_id (𝕜 := ℝ) (x : E))).const_sub 1)
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_), fun u ↦ ?_⟩
  · simp only [Function.comp_apply, id_eq, hn]
  · simp only [id_eq, hn, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    generalize (1 - (‖(x : E)‖ : ℂ) ^ 2)⁻¹ = c
    ring

variable [FiniteDimensional ℂ E]

local notation "∇" => leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)

/-- The inner product of two constant vector fields is `2 Re h(v, w)`, for the Levi form `h` of the
Kähler potential. -/
theorem inner_constantField (x : ComplexUnitBall E) (v w : E) :
    inner ℝ (constantField v x) (constantField w x) =
      2 * (manifoldLeviForm E kahlerPotential x v w).re :=
  -- `constantField v x` is `v`, as `tangentSpaceCastModel` is the identity of the model space.
  (inner_eq_riemannianMetric_inner x _ _).trans (riemannianMetric_inner_eq_manifoldLeviForm x v w)

omit [FiniteDimensional ℂ E] in
/-- The Kähler form on two constant vector fields is `2 Im h(v, w)`, for the Levi form `h` of the
Kähler potential. -/
theorem eval₂_kahlerForm_constantField (x : ComplexUnitBall E) (v w : E) :
    kahlerForm.eval₂ x (constantField v x) (constantField w x) =
      2 * (manifoldLeviForm E kahlerPotential x v w).im :=
  -- `constantField v x` is `v`, as `tangentSpaceCastModel` is the identity of the model space.
  eval₂_kahlerForm_eq_manifoldLeviForm x v w

omit [FiniteDimensional ℂ E] in
/-- Multiplication by `i` on the tangent spaces sends the constant vector field `v` to `i v`. -/
@[simp]
theorem ofComplexManifold_constantField (x : ComplexUnitBall E) (v : E) :
    SmoothAlmostComplexStructure.ofComplexManifold E (ComplexUnitBall E) x (constantField v x) =
      constantField (I • v) x :=
  -- `constantField v x` is `v`, as `tangentSpaceCastModel` is the identity of the model space.
  SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace x (constantField v x)

omit [FiniteDimensional ℂ E] in
/-- The derivative of the function whose real part is half the inner product of two constant vector
fields. -/
private theorem exists_hasFDerivAt_levi (x : ComplexUnitBall E) (v w : E) :
    ∃ L : E →L[ℝ] ℂ, HasFDerivAt (fun y : E ↦ inner ℂ v w * (1 - ‖y‖ ^ 2 : ℂ)⁻¹ +
        inner ℂ v y * inner ℂ y w * (1 - ‖y‖ ^ 2 : ℂ)⁻¹ ^ 2) L (x : E) ∧
      ∀ u, L u =
        inner ℂ v w * (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 +
        (inner ℂ v u * inner ℂ (x : E) w + inner ℂ v (x : E) * inner ℂ u w) *
          (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 +
        2 * inner ℂ v (x : E) * inner ℂ (x : E) w * (inner ℂ (x : E) u + inner ℂ u (x : E)) *
          (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 3 := by
  obtain ⟨L, hL, hLu⟩ := exists_hasFDerivAt_inv_one_sub_norm_sq x
  refine ⟨_, (hL.const_mul (inner ℂ v w)).add
    ((((hasFDerivAt_const v (x : E)).inner ℂ (hasFDerivAt_id (𝕜 := ℝ) (x : E))).mul
      ((hasFDerivAt_id (𝕜 := ℝ) (x : E)).inner ℂ (hasFDerivAt_const w (x : E)))).mul
        (hL.pow 2)), fun u ↦ ?_⟩
  simp only [hLu, id_eq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    inner_zero_left, inner_zero_right, Pi.mul_apply, smul_eq_mul, nsmul_eq_mul]
  generalize (1 - (‖(x : E)‖ : ℂ) ^ 2)⁻¹ = c
  ring

/-- The derivative of the inner product of two constant vector fields. -/
private theorem mvfderiv_inner_constantField (u v w : E) (x : ComplexUnitBall E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ inner ℝ (constantField v y) (constantField w y)) x
        (constantField u x) =
      2 * (inner ℂ v w * (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 +
        (inner ℂ v u * inner ℂ (x : E) w + inner ℂ v (x : E) * inner ℂ u w) *
          (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 +
        2 * inner ℂ v (x : E) * inner ℂ (x : E) w * (inner ℂ (x : E) u + inner ℂ u (x : E)) *
          (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 3).re := by
  obtain ⟨L, hL, hLu⟩ := exists_hasFDerivAt_levi x v w
  have h := (Complex.reCLM.hasFDerivAt.comp (x : E) hL).const_mul 2
  have heq : (fun y ↦ inner ℝ (constantField v y) (constantField w y)) =
      fun y : ComplexUnitBall E ↦ 2 * (inner ℂ v w * (1 - ‖(y : E)‖ ^ 2 : ℂ)⁻¹ +
        inner ℂ v (y : E) * inner ℂ (y : E) w * (1 - ‖(y : E)‖ ^ 2 : ℂ)⁻¹ ^ 2).re := by
    funext y
    rw [inner_def]
    simp only [tangentSpaceCastModel_constantField, div_eq_mul_inv, inv_pow]
  rw [heq]
  refine (mvfderiv_comp_coe_constantField h u).trans ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply, reCLM_apply, hLu,
    smul_eq_mul]

/-- **The Levi-Civita connection of the complex unit ball** on constant vector fields:
`∇_u v = (⟪x, u⟫ • v + ⟪x, v⟫ • u) / (1 - ‖x‖²)` at the point `x`. -/
@[simp]
theorem leviCivitaConnection_constantField_apply (x : ComplexUnitBall E) (u v : E) :
    ∇ (constantField v) x (constantField u x) =
      constantField ((1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ •
        (inner ℂ (x : E) u • v + inner ℂ (x : E) v • u)) x := by
  apply ext_inner_right ℝ
  intro w'
  obtain ⟨w, rfl⟩ : ∃ w, constantField w x = w' := ⟨_, constantField_tangentSpaceCastModel x w'⟩
  have h := two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, E)) (M := ComplexUnitBall E)
    (mdifferentiableAt_constantField u x) (mdifferentiableAt_constantField v x)
    (mdifferentiableAt_constantField w x)
  rw [TauCeti.Manifold.koszul_apply] at h
  simp only [mlieBracket_constantField, inner_zero_left, mvfderiv_inner_constantField] at h
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) (h.trans ?_)
  rw [inner_def]
  have hc : conj (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ = (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ := by simp
  simp only [tangentSpaceCastModel_constantField, inner_smul_left, inner_add_left, hc,
    div_eq_mul_inv, ← inv_pow, inner_conj_symm]
  generalize (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ = c at hc ⊢
  -- Compare the real parts `(z + conj z) / 2` as polynomials in the inner products and `c`.
  apply ofReal_injective
  push_cast
  simp only [re_eq_add_conj, map_add, map_mul, map_pow, hc, inner_conj_symm, map_ofNat]
  ring

omit [FiniteDimensional ℂ E] in
/-- A constant vector field multiplied by a complex-valued function is the sum of two constant
vector fields multiplied by real-valued functions. -/
private theorem smul_constantField_eq (a : E → ℂ) (w : E) :
    (fun y : ComplexUnitBall E ↦ constantField (a y • w) y) =
      (fun y : ComplexUnitBall E ↦ (a y).re) • constantField w +
        (fun y : ComplexUnitBall E ↦ (a y).im) • constantField (I • w) := by
  funext y
  simp only [Pi.add_apply, Pi.smul_apply', ← constantField_smul, ← constantField_add]
  congr 1
  nth_rw 1 [← re_add_im (a y)]
  rw [add_smul, mul_smul, coe_smul, coe_smul]

/-- A constant vector field multiplied by a differentiable complex-valued function is
differentiable. -/
theorem mdifferentiableAt_smul_constantField {a : E → ℂ} {L : E →L[ℝ] ℂ} {x : ComplexUnitBall E}
    (ha : HasFDerivAt a L (x : E)) (w : E) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y ↦ (⟨y, constantField (a y • w) y⟩ : TangentBundle 𝓘(ℝ, E) (ComplexUnitBall E))) x := by
  have hre := mdifferentiableAt_comp_coe
    (Complex.reCLM.hasFDerivAt.comp (x : E) ha).differentiableAt
  have him := mdifferentiableAt_comp_coe
    (Complex.imCLM.hasFDerivAt.comp (x : E) ha).differentiableAt
  have h := mdifferentiableAt_add_section
    (hre.smul_section (mdifferentiableAt_constantField w x))
    (him.smul_section (mdifferentiableAt_constantField (I • w) x))
  convert h using 3 with y
  exact congrFun (smul_constantField_eq a w) y

/-- **The Leibniz rule for complex coefficients**: if `a` is a complex-valued function on `E` with
derivative `L` at `x`, then `∇_u (a • w) = L u • w + a x • ∇_u w` at `x`. -/
theorem leviCivitaConnection_smul_constantField_apply {a : E → ℂ} {L : E →L[ℝ] ℂ}
    {x : ComplexUnitBall E} (ha : HasFDerivAt a L (x : E)) (u w : E) :
    ∇ (fun y ↦ constantField (a y • w) y) x (constantField u x) =
      constantField (L u • w + (a x * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹) •
        (inner ℂ (x : E) u • w + inner ℂ (x : E) w • u)) x := by
  have hre : HasFDerivAt (fun y ↦ (a y).re) (Complex.reCLM ∘L L) (x : E) :=
    Complex.reCLM.hasFDerivAt.comp (x : E) ha
  have him : HasFDerivAt (fun y ↦ (a y).im) (Complex.imCLM ∘L L) (x : E) :=
    Complex.imCLM.hasFDerivAt.comp (x : E) ha
  have hdre := mdifferentiableAt_comp_coe hre.differentiableAt
  have hdim := mdifferentiableAt_comp_coe him.differentiableAt
  have hw := mdifferentiableAt_constantField w x
  have hIw := mdifferentiableAt_constantField (I • w) x
  have hcov := (∇).isCovariantDerivativeOnUniv
  rw [smul_constantField_eq, hcov.add (hdre.smul_section hw) (hdim.smul_section hIw),
    hcov.leibniz hw hdre, hcov.leibniz hIw hdim]
  have h1 := mvfderiv_comp_coe_constantField hre u
  have h2 := mvfderiv_comp_coe_constantField him u
  simp only [reCLM_apply, imCLM_apply, ContinuousLinearMap.comp_apply] at h1 h2
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, h1, h2, leviCivitaConnection_constantField_apply]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [map_add, map_smul, tangentSpaceCastModel_constantField, ← coe_smul (E := E),
    inner_smul_right]
  conv_rhs => rw [← re_add_im (a x), ← re_add_im (L u)]
  module

end TauCeti.ComplexUnitBall
