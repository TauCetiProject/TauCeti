/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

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

* `TauCeti.smoothLeftDeriv X`, `TauCeti.smoothRightDeriv X`: left and right differentiation as
  `ℂ`-linear operators on complex smooth functions.
* `TauCeti.leftEnvelopingAction`, `TauCeti.rightEnvelopingAction`: the actions of `U(ℂ ⊗ 𝔤)`.

## Main results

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

/-- The derivative along a smooth vector field of a family, as a `ℂ`-linear operator on complex
smooth functions. -/
private def smoothFrameDeriv {ι : Type*} (V : ι → Π g : G, TangentSpace I g)
    (hV : ∀ j, ContMDiff I I.tangent ∞ (fun g ↦ (V j g : TangentBundle I G))) (j : ι) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := ⟨frameDeriv I V j f, f.contMDiff.frameDeriv hV j⟩
  map_add' f f' := ContMDiffMap.coe_injective <|
    frameDeriv_add V j (f.contMDiff.mdifferentiable (by simp))
      (f'.contMDiff.mdifferentiable (by simp))
  map_smul' c f :=
    let Df : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨frameDeriv I V j f, f.contMDiff.frameDeriv hV j⟩
    ContMDiffMap.coe_injective <|
      (congrArg (frameDeriv I V j) (ContMDiffMap.coe_complex_smul c f)).trans <|
        (frameDeriv_const_smul V j c (f.contMDiff.mdifferentiable (by simp))).trans
          (ContMDiffMap.coe_complex_smul c Df).symm

/-- Left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothLeftDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  smoothFrameDeriv mulRightInvariantVectorField contMDiff_mulRightInvariantVectorField_infty X

@[simp]
theorem coe_smoothLeftDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothLeftDeriv X f) = frameDeriv I mulRightInvariantVectorField X f :=
  (rfl)

/-- Right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothRightDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  smoothFrameDeriv mulInvariantVectorField contMDiff_mulInvariantVectorField_infty X

@[simp]
theorem coe_smoothRightDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothRightDeriv X f) = frameDeriv I mulInvariantVectorField X f :=
  (rfl)

/-- Left and right differentiation commute. -/
theorem smoothLeftDeriv_smoothRightDeriv [CompleteSpace E] (X Y : GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftDeriv X (smoothRightDeriv Y f) = smoothRightDeriv Y (smoothLeftDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    simpa only [coe_smoothLeftDeriv, coe_smoothRightDeriv] using
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y f.contMDiff

/-! ### The actions of the enveloping algebra -/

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
  map_add' X Y := by
    ext f g
    simp [frameDeriv_apply, mulRightInvariantVectorField_add, add_comm]
  map_smul' c X := by
    ext f g
    simp [frameDeriv_apply, mulRightInvariantVectorField_smul]
  map_lie' {X Y} := by
    refine LinearMap.ext fun f ↦ ContMDiffMap.coe_injective ?_
    have h := frameDeriv_mulRightInvariantVectorField_lie X Y f.contMDiff
    funext g
    have hg := congrFun h g
    simp only [LieRing.of_associative_ring_bracket]
    simpa [LieRing.of_associative_ring_bracket] using congrArg Neg.neg hg

variable (I G) in
/-- The derivative of the right regular representation, `X ↦ R_X`, as a homomorphism of Lie
algebras. -/
private def rightDerivLieHom :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun X := smoothRightDeriv X
  map_add' X Y := by
    ext f g
    simp [frameDeriv_apply, mulInvariantVectorField_add]
  map_smul' c X := by
    ext f g
    simp [frameDeriv_apply, mulInvariantVectorField_smul]
  map_lie' {X Y} := by
    refine LinearMap.ext fun f ↦ ContMDiffMap.coe_injective ?_
    simpa [LieRing.of_associative_ring_bracket] using
      frameDeriv_mulInvariantVectorField_lie X Y f.contMDiff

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

theorem leftEnvelopingAction_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    leftEnvelopingAction I G (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      -(c • smoothLeftDeriv X) := by
  rw [leftEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul]
  exact smul_neg c (smoothLeftDeriv X)

theorem rightEnvelopingAction_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    rightEnvelopingAction I G (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      c • smoothRightDeriv X := by
  rw [rightEnvelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul]
  rfl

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
