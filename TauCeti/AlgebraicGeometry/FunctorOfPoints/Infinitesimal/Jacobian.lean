/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear
public import TauCeti.RingTheory.Derivation.MvPolynomial
public import TauCeti.RingTheory.Derivation.Quotient

/-!
# Tangent spaces of closed subfunctors of affine space and the Jacobian

Let `S` be a set of polynomials in finitely many variables `σ` over `R`, and let `V(S) ⊆ 𝔸^σ`
be the affine functor represented by `MvPolynomial σ R ⧸ Ideal.span S`. Its `A`-points are the
points `a : σ → A` of `𝔸^σ` at which every `p ∈ S` vanishes. The tangent space of `V(S)` at such
a point is the kernel of the Jacobian `d ↦ (∑ i, ∂p/∂X_i (a) d_i)_{p ∈ S}` of the generators,
`A`-linearly for the intrinsic module structure.

At the origin of the cusp `V(y² − x³)` the Jacobian vanishes, so the tangent space is `A²`; over
a field `k` this is `k²`, bigger than the dimension of the cusp.

## Main declarations

* `TauCeti.FunctorOfPoints.jacobian S a`: the Jacobian of `S` at `a : σ → A`, as an `A`-linear
  map `(σ → A) →ₗ[A] (S → A)`.
* `TauCeti.FunctorOfPoints.tangentSpaceClosedAffineLinearEquiv`: the tangent space of `V(S)` at
  an `A`-point is the kernel of the Jacobian of `S` at its coordinates.
* `TauCeti.FunctorOfPoints.tangentSpaceCuspLinearEquiv`: at the origin of the cusp
  `V(y² − x³)`, the tangent space is `A²`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt MvPolynomial

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R] {σ : Type} (S : Set (MvPolynomial σ R))
  {A : CommAlgCat.{u} R}

/-- The coordinate algebra `R[X_i | i ∈ σ] ⧸ (S)` of the closed subfunctor `V(S) ⊆ 𝔸^σ`. -/
noncomputable abbrev closedAffineAlgebra : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial σ R ⧸ Ideal.span S)

variable {S}

/-- The coordinates `σ → A` of an `A`-point of `V(S)`. -/
noncomputable def closedAffineCoords
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A))) : σ → A :=
  fun i ↦ x.unop.hom (Ideal.Quotient.mk _ (X i))

/-- An `A`-point of `V(S)` evaluates a polynomial at its coordinates. -/
lemma closedAffinePoint_mk (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))
    (q : MvPolynomial σ R) :
    x.unop.hom (Ideal.Quotient.mk _ q) = aeval (closedAffineCoords x) q := by
  have h : x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S)) = aeval (closedAffineCoords x) :=
    algHom_ext fun i ↦ by simp [closedAffineCoords]
  exact AlgHom.congr_fun h q

variable [Fintype σ]

variable (S) in
/-- The Jacobian of `S` at a point `a : σ → A`: the `A`-linear map sending `d : σ → A` to
`(∑ i, ∂p/∂X_i (a) d_i)_{p ∈ S}`. -/
noncomputable def jacobian (a : σ → A) : (σ → A) →ₗ[A] (S → A) where
  toFun d p := ∑ i, aeval a (pderiv i p.val) * d i
  map_add' d e := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c d := by ext; simp [Finset.mul_sum, mul_left_comm]

variable (S) in
@[simp]
lemma jacobian_apply (a : σ → A) (d : σ → A) (p : S) :
    jacobian S a d p = ∑ i, aeval a (pderiv i p.val) * d i :=
  (rfl)

section Derivation

variable (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))

/-- `A` as an algebra over the polynomial ring through the point `x` of `V(S)`. -/
private noncomputable abbrev polynomialAlgebra : Algebra (MvPolynomial σ R) A :=
  (x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S))).toRingHom.toAlgebra

/-- For an `A`-point `x` of `V(S)`, derivations of its coordinate algebra into `A` are the
vectors in the kernel of the Jacobian of `S` at the coordinates of `x`. -/
noncomputable def closedAffineDerivationLinearEquiv :
    letI := corepresentablePointAlgebra x
    Derivation R (closedAffineAlgebra S) A ≃ₗ[A]
      LinearMap.ker (jacobian S (closedAffineCoords x)) :=
  letI := corepresentablePointAlgebra x
  letI := polynomialAlgebra x
  haveI : IsScalarTower (MvPolynomial σ R) (closedAffineAlgebra S) A :=
    ⟨fun q b m ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        show q • b = Ideal.Quotient.mk _ q * b from Algebra.smul_def q b, map_mul, mul_assoc]
      rfl⟩
  haveI : IsScalarTower R (MvPolynomial σ R) A :=
    IsScalarTower.of_algHom (x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S)))
  have hsmul (q : MvPolynomial σ R) (m : A) : q • m = aeval (closedAffineCoords x) q * m := by
    rw [Algebra.smul_def]
    exact congrArg (· * m) (closedAffinePoint_mk x q)
  have hmk (D : Derivation R (closedAffineAlgebra S) A) (q : MvPolynomial σ R) :
      D (Ideal.Quotient.mk _ q) = ∑ i, aeval (closedAffineCoords x) (pderiv i q) *
        D (Ideal.Quotient.mk _ (X i)) := by
    have h := derivation_eq_sum_pderiv (D.compAlgebraMap (MvPolynomial σ R)) q
    simp only [Derivation.compAlgebraMap_apply, hsmul] at h
    exact h
  { toFun D := ⟨fun i ↦ D (Ideal.Quotient.mk _ (X i)), LinearMap.mem_ker.mpr <| funext fun p ↦ by
      rw [jacobian_apply, ← hmk, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span p.property),
        map_zero, Pi.zero_apply]⟩
    invFun d := (mkDerivation R d.val).liftQuotient (Ideal.span S) fun q hq ↦ by
      induction hq using Submodule.span_induction with
      | mem p hp =>
        rw [derivation_eq_sum_pderiv]
        simp only [mkDerivation_X, hsmul]
        exact congrFun (LinearMap.mem_ker.mp d.property) ⟨p, hp⟩
      | zero => exact map_zero _
      | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
      | smul a q hq ih =>
        rw [smul_eq_mul, Derivation.leibniz, ih, smul_zero, zero_add, hsmul,
          ← closedAffinePoint_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero, zero_mul]
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv D := by
      ext z
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Derivation.liftQuotient_mk, derivation_eq_sum_pderiv, hmk]
      simp only [mkDerivation_X, hsmul]
    right_inv d := Subtype.ext <| funext fun i ↦ by
      change (mkDerivation R d.val).liftQuotient _ _ (Ideal.Quotient.mk _ (X i)) = d.val i
      rw [Derivation.liftQuotient_mk, mkDerivation_X] }

end Derivation

/-- **The Jacobian criterion for tangent spaces.** At an `A`-point `x` of `V(S) ⊆ 𝔸^σ`, the
tangent space with its intrinsic module structure is the kernel of the Jacobian of the generators
`S` at the coordinates of `x`. -/
noncomputable def tangentSpaceClosedAffineLinearEquiv
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (closedAffineAlgebra S))) x ≃ₗ[A]
      LinearMap.ker (jacobian S (closedAffineCoords x)) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableLinearEquivIntrinsic x).trans
    (closedAffineDerivationLinearEquiv x)

@[simp]
lemma tangentSpaceClosedAffineLinearEquiv_apply
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op (closedAffineAlgebra S))) x) (i : σ) :
    (tangentSpaceClosedAffineLinearEquiv x v).val i =
      snd (v.val.unop.hom (Ideal.Quotient.mk _ (X i))) := by
  let := corepresentablePointAlgebra x
  rw [tangentSpaceClosedAffineLinearEquiv, LinearEquiv.trans_apply,
    tangentSpaceCorepresentableLinearEquivIntrinsic_apply, ← tangentSpaceCorepresentableEquiv_apply]
  rfl

section Cusp

/-- The cusp `y² = x³`, as the set of generators `{X 1 ^ 2 - X 0 ^ 3}` in two variables. -/
noncomputable abbrev cuspEquation (R : Type u) [CommRing R] : Set (MvPolynomial (Fin 2) R) :=
  {X 1 ^ 2 - X 0 ^ 3}

/-- The Jacobian of the cusp vanishes at the origin. -/
lemma jacobian_cuspEquation_zero : jacobian (cuspEquation R) (0 : Fin 2 → A) = 0 := by
  ext d ⟨p, hp⟩
  obtain rfl := Set.mem_singleton_iff.mp hp
  simp [pderiv_X]

/-- **The tangent space of the cusp at the origin.** At the origin of the cusp `V(y² − x³)`, the
tangent space is `A²`; over a field `k` it is `k²`, bigger than the dimension of the cusp. -/
noncomputable def tangentSpaceCuspLinearEquiv
    (x : (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))).obj (op (op A)))
    (hx : closedAffineCoords x = 0) :
    tangentSpace (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))) x ≃ₗ[A]
      (Fin 2 → A) :=
  (tangentSpaceClosedAffineLinearEquiv x).trans <|
    (LinearEquiv.ofEq _ _ (by rw [hx, jacobian_cuspEquation_zero, LinearMap.ker_zero])).trans
      (LinearEquiv.ofTop ⊤ rfl)

end Cusp

end TauCeti.FunctorOfPoints
