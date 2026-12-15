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
polynomial algebra `MvPolynomial σ R` (definitionally `(CommAlgCat.free R).obj σ`). Its
`A`-points are the families `σ → A`, and its tangent space at any `A`-point `x` is `A^σ` with
the obvious module structure: a tangent vector is a dual-number point `X_i ↦ x_i + d_i ε`, and
corresponds to `d : σ → A`. For `σ` a singleton and `A = k` a field this gives `T_0 𝔸¹_k = k`.

## Main declarations

* `TauCeti.FunctorOfPoints.mvPolynomialDerivationLinearEquiv`: for an `A`-point `x` of
  `𝔸^σ`, derivations `MvPolynomial σ R → A` are the families `σ → A`, `A`-linearly.
* `TauCeti.FunctorOfPoints.tangentSpaceMvPolynomialLinearEquiv`: the tangent space of `𝔸^σ` at
  `x`, with its intrinsic module structure, is `A`-linearly equivalent to `σ → A`.
* `TauCeti.FunctorOfPoints.tangentSpaceAffineLineLinearEquiv`: the tangent space of the affine
  line at any `A`-point is `A`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt MvPolynomial

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R] {σ : Type u} {A : CommAlgCat.{u} R}

/-- For an `A`-point `x` of `𝔸^σ`, `R`-derivations `MvPolynomial σ R → A` are determined by their
values on the variables, `A`-linearly. -/
noncomputable def mvPolynomialDerivationLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    Derivation R (CommAlgCat.of R (MvPolynomial σ R)) A ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  { (mkDerivationEquiv (σ := σ) (A := A) R).symm with
    map_smul' c D := funext fun i ↦ smul_apply D c (X i) }

@[simp]
lemma mvPolynomialDerivationLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A)))
    (D : letI := corepresentablePointAlgebra x; Derivation R (CommAlgCat.of R (MvPolynomial σ R)) A)
    (i : σ) :
    mvPolynomialDerivationLinearEquiv x D i = D (X i) :=
  (rfl)

@[simp]
lemma mvPolynomialDerivationLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (d : σ → A) :
    letI := corepresentablePointAlgebra x
    haveI := corepresentablePoint_isScalarTower x
    (mvPolynomialDerivationLinearEquiv x).symm d = mkDerivation R d :=
  (rfl)

/-- **The tangent space of affine space.** At any `A`-point `x` of `𝔸^σ`, the tangent space with
its intrinsic module structure is `A^σ`: a tangent vector `X_i ↦ x_i + d_i ε` corresponds to
`d`. -/
noncomputable def tangentSpaceMvPolynomialLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) x ≃ₗ[A] (σ → A) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableLinearEquivIntrinsic x).trans
    (mvPolynomialDerivationLinearEquiv x)

@[simp]
lemma tangentSpaceMvPolynomialLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) x) (i : σ) :
    tangentSpaceMvPolynomialLinearEquiv x v i = snd (v.val.unop.hom (X i)) := by
  let := corepresentablePointAlgebra x
  rw [tangentSpaceMvPolynomialLinearEquiv, LinearEquiv.trans_apply,
    mvPolynomialDerivationLinearEquiv_apply, tangentSpaceCorepresentableLinearEquivIntrinsic_apply,
    tangentSpaceCorepresentableEquiv_apply]

/-- The tangent vector of `𝔸^σ` at `x` with coordinates `d` is the dual-number point
`X_i ↦ x_i + d_i ε`. -/
@[simp]
lemma tangentSpaceMvPolynomialLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))).obj (op (op A))) (d : σ → A)
    (i : σ) :
    ((tangentSpaceMvPolynomialLinearEquiv x).symm d).val.unop.hom (X i) =
      inl (x.unop.hom (X i)) + inr (d i) := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  have h : (tangentSpaceMvPolynomialLinearEquiv x).symm d =
      (tangentSpaceCorepresentableEquiv x).symm (mkDerivation R d) :=
    (tangentSpaceMvPolynomialLinearEquiv x).injective <| funext fun j ↦ by
      rw [LinearEquiv.apply_symm_apply, tangentSpaceMvPolynomialLinearEquiv_apply,
        tangentSpaceCorepresentableEquiv_symm_apply]
      simp
  rw [h, tangentSpaceCorepresentableEquiv_symm_apply, mkDerivation_X]

/-- **The tangent space of the affine line.** At any `A`-point of `𝔸¹`, the tangent space is
`A`. For `A = k` a field and the origin this is `T_0 𝔸¹_k = k`. -/
noncomputable def tangentSpaceAffineLineLinearEquiv
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))) x ≃ₗ[A] A :=
  (tangentSpaceMvPolynomialLinearEquiv x).trans (LinearEquiv.funUnique PUnit A A)

@[simp]
lemma tangentSpaceAffineLineLinearEquiv_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))) x) :
    tangentSpaceAffineLineLinearEquiv x v = snd (v.val.unop.hom (X PUnit.unit)) := by
  simp [tangentSpaceAffineLineLinearEquiv]

/-- The tangent vector of `𝔸¹` at `x` with coordinate `a` is the dual-number point
`X ↦ x + a ε`. -/
@[simp]
lemma tangentSpaceAffineLineLinearEquiv_symm_apply
    (x : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial PUnit.{u + 1} R)))).obj (op (op A)))
    (a : A) :
    ((tangentSpaceAffineLineLinearEquiv x).symm a).val.unop.hom (X PUnit.unit) =
      inl (x.unop.hom (X PUnit.unit)) + inr a := by
  rw [tangentSpaceAffineLineLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    tangentSpaceMvPolynomialLinearEquiv_symm_apply]
  simp

end TauCeti.FunctorOfPoints
