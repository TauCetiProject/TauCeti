/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.InvariantVectorField.Smooth
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The complexified enveloping algebra acting on complex smooth functions of a Lie group

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`. The complex-valued smooth
functions on `G` carry two commuting actions of the enveloping algebra `U(ℂ ⊗ 𝔤)`, the derivatives
of the left and right regular representations:

* `R(X) f (g) = d/dt|₀ f (g exp(tX))`, extended to `TauCeti.rightEnvelopingAction`;
* `L(X) f (g) = d/dt|₀ f (exp(-tX) g)`, extended to `TauCeti.leftEnvelopingAction`.

With the left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` (`TauCeti.smoothLeftDeriv`), the
second one is `L(X) = -L_X`; the sign makes it a homomorphism of Lie algebras. On monomials the
actions are the iterated invariant derivatives of
`TauCeti.Geometry.Lie.InvariantVectorField.Deriv`, up to sign.

The action `TauCeti.envelopingAction` on scalar functions is defined through Mathlib's
left-invariant derivations of real-valued functions. The present actions are on complex-valued
functions, on both sides, and are stated for the tangent space at the identity.

## Main definitions

* `TauCeti.leftEnvelopingAction`, `TauCeti.rightEnvelopingAction`: the actions of `U(ℂ ⊗ 𝔤)`.

## Main results

* `TauCeti.commute_leftEnvelopingAction_rightEnvelopingAction`: the two actions commute.
* `TauCeti.coe_leftEnvelopingAction_prod`, `TauCeti.coe_rightEnvelopingAction_prod`: the action of
  a monomial.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- The commutator Lie ring on `Module.End` is not a global instance in Mathlib, which registers it
-- locally in the same way for `LieModule.toEnd`.
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I G) in
/-- The derivative of the left regular representation, `X ↦ -L_X`, as a homomorphism of Lie
algebras. -/
private def leftDerivLieHom :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun X := -smoothLeftDeriv X
  map_add' X Y := by rw [smoothLeftDeriv_add, neg_add]
  map_smul' c X := by rw [smoothLeftDeriv_smul, RingHom.id_apply, smul_neg]
  map_lie' {X Y} := LinearMap.ext fun f ↦ by
    simp [LieRing.of_associative_ring_bracket, smoothLeftDeriv_lie]

private theorem leftDerivLieHom_apply (X : GroupLieAlgebra I G) :
    leftDerivLieHom I G X = -smoothLeftDeriv X :=
  (rfl)

variable (I G) in
/-- The derivative of the right regular representation, `X ↦ R_X`, as a homomorphism of Lie
algebras. -/
private def rightDerivLieHom :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun X := smoothRightDeriv X
  map_add' := smoothRightDeriv_add
  map_smul' := smoothRightDeriv_smul
  map_lie' {X Y} := LinearMap.ext fun f ↦ by
    simp [LieRing.of_associative_ring_bracket, smoothRightDeriv_lie]

private theorem rightDerivLieHom_apply (X : GroupLieAlgebra I G) :
    rightDerivLieHom I G X = smoothRightDeriv X :=
  (rfl)

variable (I G) in
/-- **The left action of `U(ℂ ⊗ 𝔤)`** on complex smooth functions, extending the derivative
`X ↦ -L_X` of the left regular representation `f ↦ f (y⁻¹ ·)`. -/
def leftEnvelopingAction :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  UniversalEnvelopingAlgebra.lift ℂ ((leftDerivLieHom I G).liftBaseChange ℂ)

variable (I G) in
/-- **The right action of `U(ℂ ⊗ 𝔤)`** on complex smooth functions, extending the derivative
`X ↦ R_X` of the right regular representation `f ↦ f (· y)`. -/
def rightEnvelopingAction :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  UniversalEnvelopingAlgebra.lift ℂ ((rightDerivLieHom I G).liftBaseChange ℂ)

/-- The left action of a generator `c ⊗ X` is `-c L_X`. -/
theorem leftEnvelopingAction_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    leftEnvelopingAction I G (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      -(c • smoothLeftDeriv X) := by
  rw [leftEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul,
    leftDerivLieHom_apply, smul_neg]

/-- The right action of a generator `c ⊗ X` is `c R_X`. -/
theorem rightEnvelopingAction_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    rightEnvelopingAction I G (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      c • smoothRightDeriv X := by
  rw [rightEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul,
    rightDerivLieHom_apply]

/-- An operator commutes with the action of `U(ℂ ⊗ 𝔤)` by an algebra homomorphism `ρ` if it commutes
with the action of the generators `c ⊗ X`. -/
private theorem commute_of_forall_commute_ι_tmul
    (ρ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) {T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ∀ (c : ℂ) (X : GroupLieAlgebra I G),
      Commute (ρ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))) T)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) : Commute (ρ u) T := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    induction x with
    | tmul c X => exact h c X
    | add x y hx hy => simpa only [map_add] using hx.add_left hy
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes c T
  | add u v hu hv => simpa only [map_add] using hu.add_left hv
  | mul u v hu hv => simpa only [map_mul] using hu.mul_left hv

/-- **The left and right actions of `U(ℂ ⊗ 𝔤)` commute.** -/
theorem commute_leftEnvelopingAction_rightEnvelopingAction
    (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Commute (leftEnvelopingAction I G u) (rightEnvelopingAction I G u') := by
  refine commute_of_forall_commute_ι_tmul _ (fun c X ↦ ?_) u
  refine (commute_of_forall_commute_ι_tmul _ (fun d Y ↦ ?_) u').symm
  rw [leftEnvelopingAction_ι_tmul, rightEnvelopingAction_ι_tmul]
  have h : Commute (smoothRightDeriv Y) (smoothLeftDeriv (I := I) (G := G) X) :=
    LinearMap.ext fun f ↦ (smoothLeftDeriv_smoothRightDeriv X Y f).symm
  exact ((h.smul_left d).smul_right c).neg_right

/-- **The left action of a monomial** `X₁ ⋯ Xₙ` is `(-1)ⁿ L_{X₁} ⋯ L_{Xₙ}`. -/
theorem coe_leftEnvelopingAction_prod (w : List (GroupLieAlgebra I G))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(leftEnvelopingAction I G
        (w.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod f) =
      (-1 : ℂ) ^ w.length • frameDerivWord I mulRightInvariantVectorField w f := by
  induction w with
  | nil => simp
  | cons X w ih =>
    have hw := f.contMDiff.frameDerivWord contMDiff_mulRightInvariantVectorField_infty w
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, leftEnvelopingAction_ι_tmul,
      one_smul, LinearMap.neg_apply, ContMDiffMap.coe_neg, coe_smoothLeftDeriv, ih,
      frameDerivWord_cons, List.length_cons, pow_succ, mul_neg_one, neg_smul]
    exact congrArg Neg.neg <|
      frameDeriv_const_smul _ X ((-1 : ℂ) ^ w.length) (hw.mdifferentiable (by simp))

/-- **The right action of a monomial** `X₁ ⋯ Xₙ` is `R_{X₁} ⋯ R_{Xₙ}`. -/
theorem coe_rightEnvelopingAction_prod (v : List (GroupLieAlgebra I G))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(rightEnvelopingAction I G
        (v.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod f) =
      frameDerivWord I mulInvariantVectorField v f := by
  induction v with
  | nil => simp
  | cons X v ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, rightEnvelopingAction_ι_tmul,
      one_smul, coe_smoothRightDeriv, ih, frameDerivWord_cons]

end TauCeti
