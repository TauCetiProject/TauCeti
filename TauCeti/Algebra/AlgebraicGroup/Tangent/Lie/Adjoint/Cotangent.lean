/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.Lie.Hom

/-!
# The adjoint action on the cotangent-dual Lie algebra

For a Hopf algebra with finite projective cotangent space, the adjoint point representation acts
on scalar extensions of the cotangent dual. After the scalar-extension comparison, this action is
convolution conjugation, so it preserves the Lie bracket.

## Main declarations

* `Derivation.adjointLieEquiv`: every algebra-valued point acts by Lie algebra
  automorphisms on the scalar-extended tangent space.
* `Derivation.adjointLieAut`: this action as a group homomorphism, for an unbundled coefficient
  algebra; `Derivation.rTensor_adjointLieAut` is its naturality in that algebra.
* `Derivation.adjointActionHom_bracket`: the established adjoint action preserves brackets.
* `Derivation.endOfPoint_adjointComodule_bracket`: so does the point action of the adjoint
  comodule.
* `Derivation.endOfPoint_adjointComodule_comp_baseChange_ad`: a point fixing `x` commutes with
  `ad x`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a and item 10.20.
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti

universe u v w x

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The adjoint point action preserves the bracket on the scalar-extended tangent space. -/
@[simp]
theorem adjointActionHom_bracket
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x y : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (no_index (adjointActionHom A g)).val ⁅x, y⁆ =
      ⁅(adjointActionHom A g).val x, (adjointActionHom A g).val y⁆ := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).injective
  rw [tangentScalarExtensionEquiv_bracket,
    tangentScalarExtensionEquiv_adjointActionHom,
    tangentScalarExtensionEquiv_bracket,
    tangentScalarExtensionEquiv_adjointActionHom,
    tangentScalarExtensionEquiv_adjointActionHom]
  exact adDerivation_lie A (pointInCounitAlgebra A g) _ _

/-- The point action of the adjoint comodule preserves the bracket on the scalar-extended
tangent space. -/
@[simp]
theorem endOfPoint_adjointComodule_bracket
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x y : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv ⁅x, y⁆ =
      ⁅Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv x,
        Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv y⁆ := by
  rw [adjointComodule_endOfPoint_eq_adjointActionHom,
    adjointComodule_endOfPoint_eq_adjointActionHom, adjointComodule_endOfPoint_eq_adjointActionHom,
    adjointActionHom_bracket]

/-- A point of the adjoint comodule that fixes `1 ⊗ x` commutes with the base change of `ad x`,
since it preserves brackets and the base change of `ad x` is the bracket with `1 ⊗ x`. -/
theorem endOfPoint_adjointComodule_comp_baseChange_ad
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H))
    (hg : letI := adjointComodule (R := R) (H := H)
      Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv
        (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] x) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv ∘ₗ
        (LieAlgebra.ad R (Module.Dual R (Bialgebra.CotangentSpace R H)) x).baseChange A =
      (LieAlgebra.ad R (Module.Dual R (Bialgebra.CotangentSpace R H)) x).baseChange A ∘ₗ
        Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv := by
  let := adjointComodule (R := R) (H := H)
  have had (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
      (LieAlgebra.ad R (Module.Dual R (Bialgebra.CotangentSpace R H)) x).baseChange A z =
        ⁅(1 : A) ⊗ₜ[R] x, z⁆ :=
    (LinearMap.congr_fun (LieModule.toEnd_baseChange R A _ _ x) z).symm
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, had, had, endOfPoint_adjointComodule_bracket,
    hg]

/-- Every algebra-valued point acts on the scalar-extended tangent space by a Lie algebra
automorphism. -/
noncomputable def adjointLieEquiv
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A) :
    LieEquiv A (A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
      (A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  let e := (adjointActionHom A g).toLinearEquiv
  { e with
    map_lie' := fun {x y} => adjointActionHom_bracket A g x y }

/-- The adjoint Lie automorphism acts by the existing adjoint point representation. -/
@[simp]
theorem adjointLieEquiv_apply
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    adjointLieEquiv (R := R) (H := H) A g x = (adjointActionHom A g).val x := by
  -- The wrapper has no generated equation lemma, so isolate its definitional reduction here.
  change (adjointActionHom A g).val x = _
  rfl

/-- The identity point acts as the identity Lie automorphism. -/
@[simp]
theorem adjointLieEquiv_one
    (A : CommAlgCat.{w} R) :
    adjointLieEquiv (R := R) (H := H) A 1 = 1 := by
  ext x
  rw [adjointLieEquiv_apply, one_apply_eq_self]
  exact congrArg
    (fun e : LinearMap.GeneralLinearGroup A
        (A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) => e.val x)
    (map_one (adjointActionHom A))

/-- The adjoint Lie automorphism of a product is the composite of the two adjoint Lie
automorphisms. -/
@[simp]
theorem adjointLieEquiv_mul
    (A : CommAlgCat.{w} R) (g h : HopfAlgebra.points (H := H) A) :
    adjointLieEquiv (R := R) (H := H) A (g * h) =
      (adjointLieEquiv (R := R) (H := H) A h).trans
        (adjointLieEquiv (R := R) (H := H) A g) := by
  ext x
  simp only [adjointLieEquiv_apply, LieEquiv.trans_apply]
  rw [map_mul (adjointActionHom A), Units.val_mul, mul_apply_eq_comp]

/-- The inverse adjoint Lie automorphism is the automorphism of the inverse point. -/
@[simp]
theorem adjointLieEquiv_symm
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A) :
    (adjointLieEquiv (R := R) (H := H) A g).symm =
      adjointLieEquiv (R := R) (H := H) A g⁻¹ := by
  ext x
  apply (adjointLieEquiv (R := R) (H := H) A g).symm_apply_eq.mpr
  have h := congrArg
    (fun e : LieEquiv A (A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
        (A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) => e x)
    (adjointLieEquiv_mul (R := R) (H := H) A g g⁻¹)
  simpa only [mul_inv_cancel, adjointLieEquiv_one, one_apply_eq_self,
    LieEquiv.trans_apply] using h

variable (R H) in
/-- **The adjoint action** of the points of an affine group with values in a commutative `R`-algebra
`B` on the scalar-extended tangent space `B ⊗[R] 𝔤`, as a group homomorphism into its Lie algebra
automorphisms: `Derivation.adjointLieEquiv` for an unbundled coefficient algebra. -/
noncomputable def adjointLieAut (B : Type w) [CommRing B] [Algebra R B] :
    WithConv (H →ₐ[R] B) →*
      (B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅B⁆
        B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) where
  toFun := adjointLieEquiv (CommAlgCat.of R B)
  map_one' := adjointLieEquiv_one _
  map_mul' g h := adjointLieEquiv_mul (CommAlgCat.of R B) g h

/-- The adjoint action is the adjoint Lie automorphism over the bundled coefficient algebra. -/
theorem adjointLieAut_apply {B : Type w} [CommRing B] [Algebra R B] (g : WithConv (H →ₐ[R] B)) :
    adjointLieAut R H B g = adjointLieEquiv (CommAlgCat.of R B) g :=
  (rfl)

/-- The comparison of `B ⊗[R] 𝔤` with the `B`-valued tangent vectors intertwines the adjoint
actions of a point. -/
@[simp]
theorem tangentScalarExtensionEquiv_adjointLieAut {B : Type w} [CommRing B] [Algebra R B]
    (g : WithConv (H →ₐ[R] B)) (u : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := B) (adjointLieAut R H B g u) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := B) u) := by
  rw [adjointLieAut_apply, adjointLieEquiv_apply]
  exact (tangentScalarExtensionEquiv_adjointActionHom (CommAlgCat.of R B) g u).trans
    (by rw [pointInCounitAlgebra_eq_pointsMulEquiv_symm])

/-- For a commutative group the adjoint action is trivial. -/
theorem adjointLieAut_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] {B : Type w} [CommRing B]
    [Algebra R B] (g : WithConv (H →ₐ[R] B)) : adjointLieAut R H B g = 1 :=
  LieEquiv.ext fun u ↦ (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).injective <| by
    rw [tangentScalarExtensionEquiv_adjointLieAut, adDerivation_eq_self_of_isCocomm,
      one_apply_eq_self]

/-- The adjoint action is natural in the coefficient algebra. -/
theorem rTensor_adjointLieAut {B : Type w} {C : Type x} [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (φ : B →ₐ[R] C) (g : WithConv (H →ₐ[R] B))
    (u : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    φ.toLinearMap.rTensor _ (adjointLieAut R H B g u) =
      adjointLieAut R H C (AlgHom.mapValue φ g) (φ.toLinearMap.rTensor _ u) := by
  rw [adjointLieAut_apply, adjointLieAut_apply, adjointLieEquiv_apply, adjointLieEquiv_apply]
  exact rTensor_adjointActionHom (R := R) (A := CommAlgCat.of R B) (B := CommAlgCat.of R C) φ g u

end Derivation
