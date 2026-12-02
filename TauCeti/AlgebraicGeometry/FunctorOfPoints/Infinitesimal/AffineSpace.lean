/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear

/-!
# Tangent spaces of affine space

The affine space `𝔸^σ` over `R` is the affine functor `h_{R[X_i | i ∈ σ]}` represented by the
polynomial algebra `MvPolynomial σ R`. Its `A`-points are the families `σ → A`, and its tangent
space at any `A`-point `x` is `A^σ` with the obvious module structure: a tangent vector is a
dual-number point `X_i ↦ x_i + d_i ε`, and corresponds to `d : σ → A`. This is the check
`T_x 𝔸ⁿ = Aⁿ` of the roadmap; for `σ` a singleton and `A = k` a field it gives `T_0 𝔸¹_k = k`.

## Main declarations

* `TauCeti.FunctorOfPoints.mvPolynomialDerivationLinearEquiv`: for an `A`-point `x` of
  `𝔸^σ`, derivations `MvPolynomial σ R → A` are the families `σ → A`, `A`-linearly.
* `TauCeti.FunctorOfPoints.tangentSpaceMvPolynomialLinearEquiv`: the tangent space of `𝔸^σ` at
  `x`, with its intrinsic module structure, is `A`-linearly equivalent to `σ → A`.
* `TauCeti.FunctorOfPoints.tangentSpacePolynomialLinearEquiv`: the tangent space of the affine
  line at any `A`-point is `A`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt MvPolynomial

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R] {σ : Type u} {A : CommAlgCat.{u} R}

/-- The affine space `𝔸^σ`, represented by the polynomial algebra in the variables `σ`. -/
noncomputable abbrev affineSpaceAlgebra (R : Type u) [CommRing R] (σ : Type u) : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial σ R)

/-- For an `A`-point `x` of `𝔸^σ`, `R`-derivations `MvPolynomial σ R → A` are determined by their
values on the variables, `A`-linearly. -/
noncomputable def mvPolynomialDerivationLinearEquiv
    (x : (yoneda.obj (op (affineSpaceAlgebra R σ))).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    Derivation R (MvPolynomial σ R) A ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  { toFun D i := D (X i)
    invFun := mkDerivation R
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := derivation_ext fun i ↦ mkDerivation_X R _ i
    right_inv _ := funext fun i ↦ mkDerivation_X R _ i }

@[simp]
lemma mvPolynomialDerivationLinearEquiv_apply
    (x : (yoneda.obj (op (affineSpaceAlgebra R σ))).obj (op (op A)))
    (D : letI := corepresentablePointAlgebra x; Derivation R (MvPolynomial σ R) A) (i : σ) :
    mvPolynomialDerivationLinearEquiv x D i = D (X i) :=
  (rfl)

/-- **The tangent space of affine space.** At any `A`-point `x` of `𝔸^σ`, the tangent space with
its intrinsic module structure is `A^σ`: a tangent vector `X_i ↦ x_i + d_i ε` corresponds to
`d`. -/
noncomputable def tangentSpaceMvPolynomialLinearEquiv
    (x : (yoneda.obj (op (affineSpaceAlgebra R σ))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (affineSpaceAlgebra R σ))) x ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableLinearEquivIntrinsic x).trans
    (mvPolynomialDerivationLinearEquiv x)

@[simp]
lemma tangentSpaceMvPolynomialLinearEquiv_apply
    (x : (yoneda.obj (op (affineSpaceAlgebra R σ))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (affineSpaceAlgebra R σ))) x) (i : σ) :
    tangentSpaceMvPolynomialLinearEquiv x v i = snd (v.val.unop.hom (X i)) := by
  let := corepresentablePointAlgebra x
  rw [tangentSpaceMvPolynomialLinearEquiv, LinearEquiv.trans_apply,
    mvPolynomialDerivationLinearEquiv_apply, tangentSpaceCorepresentableLinearEquivIntrinsic_apply,
    tangentSpaceCorepresentableEquiv_apply]

/-- **The tangent space of the affine line.** At any `A`-point of `𝔸¹`, the tangent space is
`A`. For `A = k` a field and the origin this is `T_0 𝔸¹_k = k`. -/
noncomputable def tangentSpacePolynomialLinearEquiv
    (x : (yoneda.obj (op (affineSpaceAlgebra R PUnit.{u + 1}))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (affineSpaceAlgebra R PUnit.{u + 1}))) x ≃ₗ[A] A :=
  (tangentSpaceMvPolynomialLinearEquiv x).trans (LinearEquiv.funUnique PUnit A A)

@[simp]
lemma tangentSpacePolynomialLinearEquiv_apply
    (x : (yoneda.obj (op (affineSpaceAlgebra R PUnit.{u + 1}))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (affineSpaceAlgebra R PUnit.{u + 1}))) x) :
    tangentSpacePolynomialLinearEquiv x v = snd (v.val.unop.hom (X PUnit.unit)) := by
  simp [tangentSpacePolynomialLinearEquiv]

end TauCeti.FunctorOfPoints
