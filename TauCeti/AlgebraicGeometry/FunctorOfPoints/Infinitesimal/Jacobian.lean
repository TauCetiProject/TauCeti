/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear
public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Derivation.Quotient
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Tangent spaces of closed subfunctors of affine space and the Jacobian

Let `S` be a set of polynomials in finitely many variables `σ` over `R`, and let `V(S) ⊆ 𝔸^σ`
be the affine functor represented by `MvPolynomial σ R ⧸ Ideal.span S`. Its `A`-points are the
points `a : σ → A` of `𝔸^σ` at which every `p ∈ S` vanishes. The tangent space of `V(S)` at such
a point is the kernel of the Jacobian matrix `(∂p/∂X_i (a))_{p ∈ S, i ∈ σ}` of the generators
(Tau Ceti's `jacobiMatrixAt` of the generators with coefficients in `A`), `A`-linearly for the
intrinsic module structure.

At the origin of the cusp `V(y² − x³)` the Jacobian vanishes, so the tangent space is `A²`; over
a field `k` this is `k²`, bigger than the dimension of the cusp.

## Main declarations

* `TauCeti.FunctorOfPoints.closedAffineCoords x`: the coordinates `σ → A` of an `A`-point of
  `V(S)`.
* `TauCeti.FunctorOfPoints.derivation_quotientMk_eq_sum_pderiv`: the chain rule for derivations
  of the coordinate algebra of `V(S)` into a point algebra.
* `TauCeti.FunctorOfPoints.tangentSpaceClosedAffineLinearEquiv`: the tangent space of `V(S)` at
  an `A`-point is the kernel of the Jacobian of `S` at its coordinates.
* `TauCeti.FunctorOfPoints.tangentSpaceCuspLinearEquiv`: at the origin of the cusp
  `V(y² − x³)`, the tangent space is `A²`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt MvPolynomial Matrix

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R] {σ : Type u} (S : Set (MvPolynomial σ R))
  {A : CommAlgCat.{u} R}

/-- The coordinate algebra `R[X_i | i ∈ σ] ⧸ (S)` of the closed subfunctor `V(S) ⊆ 𝔸^σ`. -/
noncomputable abbrev closedAffineAlgebra : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial σ R ⧸ Ideal.span S)

/-- The generators `S`, with coefficients extended to `A`, indexed by `S`. -/
noncomputable abbrev closedAffineEquations (A : CommAlgCat.{u} R) : S → MvPolynomial σ A :=
  fun p ↦ map (algebraMap R A) p.val

variable {S}

/-- The coordinates `σ → A` of an `A`-point of `V(S)`. -/
noncomputable def closedAffineCoords
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A))) : σ → A :=
  fun i ↦ x.unop.hom (Ideal.Quotient.mk _ (X i))

@[simp]
lemma closedAffineCoords_apply (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))
    (i : σ) : closedAffineCoords x i = x.unop.hom (Ideal.Quotient.mk _ (X i)) :=
  (rfl)

/-- An `A`-point of `V(S)` evaluates a polynomial at its coordinates. Not a simp lemma: together
with `closedAffineCoords_apply` and `aeval_X` it would loop. -/
lemma quotientMk_eq_aeval_closedAffineCoords
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A))) (q : MvPolynomial σ R) :
    x.unop.hom (Ideal.Quotient.mk _ q) = aeval (closedAffineCoords x) q := by
  have h : x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S)) = aeval (closedAffineCoords x) :=
    algHom_ext fun i ↦ by simp
  exact AlgHom.congr_fun h q

variable [Fintype σ]

/-- The Jacobian matrix of the generators at `a`, applied to `d`, has entries
`∑ i, ∂p/∂X_i (a) d_i`. -/
lemma jacobiMatrixAt_closedAffineEquations_mulVec (a d : σ → A) (p : S) :
    (jacobiMatrixAt (closedAffineEquations S A) a *ᵥ d) p =
      ∑ i, aeval a (pderiv i p.val) * d i := by
  simp [Matrix.mulVec, dotProduct, pderiv_map, eval_map, aeval_def]

/-- `derivation_apply_eq_sum_vars` summed over all variables, for finitely many variables. -/
private lemma derivation_apply_eq_sum_univ {M : Type*} [AddCommMonoid M] [Module R M]
    [Module (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) M]
    (D : Derivation R (MvPolynomial σ R) M) (q : MvPolynomial σ R) :
    D q = ∑ i, pderiv i q • D (X i) := by
  rw [derivation_apply_eq_sum_vars, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [pderiv_eq_zero_of_notMem_vars hi, zero_smul]]

section Derivation

variable (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))

/-- `A` as an algebra over the polynomial ring through the point `x` of `V(S)`. -/
private noncomputable abbrev polynomialAlgebra : Algebra (MvPolynomial σ R) A :=
  (x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S))).toRingHom.toAlgebra

omit [Fintype σ] in
/-- Through the point `x`, a polynomial acts on `A` by multiplication with its value at the
coordinates of `x`. -/
private lemma polynomialAlgebra_smul (q : MvPolynomial σ R) (m : A) :
    letI := polynomialAlgebra x
    q • m = aeval (closedAffineCoords x) q * m := by
  let := polynomialAlgebra x
  rw [Algebra.smul_def]
  exact congrArg (· * m) (quotientMk_eq_aeval_closedAffineCoords x q)

omit [Fintype σ] in
/-- The scalar tower `R[X] → R[X] ⧸ (S) → A` through the point `x`. Both actions of a polynomial
`q` on `A` are multiplication by `x (mk q)`, by definition of `polynomialAlgebra` and of
`corepresentablePointAlgebra`; the final `rfl` identifies these two unfoldings. -/
private lemma polynomialAlgebra_isScalarTower :
    letI := corepresentablePointAlgebra x
    letI := polynomialAlgebra x
    IsScalarTower (MvPolynomial σ R) (closedAffineAlgebra S) A :=
  letI := corepresentablePointAlgebra x
  letI := polynomialAlgebra x
  ⟨fun q b m ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      show q • b = Ideal.Quotient.mk _ q * b from Algebra.smul_def q b, map_mul, mul_assoc]
    rfl⟩

omit [Fintype σ] in
/-- The scalar tower `R → R[X] → A` through the point `x`. -/
private lemma polynomialAlgebra_isScalarTower_base :
    letI := polynomialAlgebra x
    IsScalarTower R (MvPolynomial σ R) A :=
  letI := polynomialAlgebra x
  IsScalarTower.of_algHom (x.unop.hom.comp (Ideal.Quotient.mkₐ R (Ideal.span S)))

/-- **Chain rule.** A derivation of the coordinate algebra of `V(S)` into a point algebra is
determined by its values on the variables through the partial derivatives at the coordinates. -/
lemma derivation_quotientMk_eq_sum_pderiv
    (D : letI := corepresentablePointAlgebra x; Derivation R (closedAffineAlgebra S) A)
    (q : MvPolynomial σ R) :
    D (Ideal.Quotient.mk _ q) =
      ∑ i, aeval (closedAffineCoords x) (pderiv i q) * D (Ideal.Quotient.mk _ (X i)) := by
  let := corepresentablePointAlgebra x
  let := polynomialAlgebra x
  have := polynomialAlgebra_isScalarTower x
  have := polynomialAlgebra_isScalarTower_base x
  have h := derivation_apply_eq_sum_univ (D.compAlgebraMap (MvPolynomial σ R)) q
  simpa only [Derivation.compAlgebraMap_apply, polynomialAlgebra_smul,
    Ideal.Quotient.algebraMap_eq] using h

/-- For an `A`-point `x` of `V(S)`, derivations of its coordinate algebra into `A` are the
vectors in the kernel of the Jacobian of `S` at the coordinates of `x`. -/
noncomputable def closedAffineDerivationLinearEquiv :
    letI := corepresentablePointAlgebra x
    Derivation R (closedAffineAlgebra S) A ≃ₗ[A]
      LinearMap.ker (jacobiMatrixAt (closedAffineEquations S A) (closedAffineCoords x)).mulVecLin :=
  letI := corepresentablePointAlgebra x
  letI := polynomialAlgebra x
  haveI := polynomialAlgebra_isScalarTower x
  haveI := polynomialAlgebra_isScalarTower_base x
  have hmk (d : σ → A) (q : MvPolynomial σ R) :
      mkDerivation R d q = ∑ i, aeval (closedAffineCoords x) (pderiv i q) * d i := by
    rw [derivation_apply_eq_sum_univ]
    simp only [mkDerivation_X, polynomialAlgebra_smul]
  { toFun D := ⟨fun i ↦ D (Ideal.Quotient.mk _ (X i)), LinearMap.mem_ker.mpr <| funext fun p ↦ by
      rw [Matrix.mulVecLin_apply, jacobiMatrixAt_closedAffineEquations_mulVec,
        ← derivation_quotientMk_eq_sum_pderiv,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span p.property), map_zero,
        Pi.zero_apply]⟩
    invFun d := (mkDerivation R d.val).liftQuotient (Ideal.span S) fun q hq ↦
      (mkDerivation R d.val).apply_eq_zero_of_mem_span
        (fun p hp m ↦ by
          rw [polynomialAlgebra_smul, ← quotientMk_eq_aeval_closedAffineCoords,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero, zero_mul])
        (fun p hp ↦ by
          rw [hmk, ← jacobiMatrixAt_closedAffineEquations_mulVec (S := S) _ _ ⟨p, hp⟩]
          exact congrFun (LinearMap.mem_ker.mp d.property) ⟨p, hp⟩) hq
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv D := by
      ext z
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Derivation.liftQuotient_mk, hmk, derivation_quotientMk_eq_sum_pderiv]
    right_inv d := Subtype.ext <| funext fun i ↦
      (Derivation.liftQuotient_mk _ _ _ _).trans (mkDerivation_X R d.val i) }

@[simp]
lemma closedAffineDerivationLinearEquiv_apply
    (D : letI := corepresentablePointAlgebra x; Derivation R (closedAffineAlgebra S) A) (i : σ) :
    (closedAffineDerivationLinearEquiv x D).val i = D (Ideal.Quotient.mk _ (X i)) :=
  (rfl)

@[simp]
lemma closedAffineDerivationLinearEquiv_symm_apply
    (d : LinearMap.ker
      (jacobiMatrixAt (closedAffineEquations S A) (closedAffineCoords x)).mulVecLin)
    (q : MvPolynomial σ R) :
    (closedAffineDerivationLinearEquiv x).symm d (Ideal.Quotient.mk _ q) =
      ∑ i, aeval (closedAffineCoords x) (pderiv i q) * d.val i := by
  rw [derivation_quotientMk_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [← closedAffineDerivationLinearEquiv_apply, LinearEquiv.apply_symm_apply]

end Derivation

/-- **The Jacobian criterion for tangent spaces.** At an `A`-point `x` of `V(S) ⊆ 𝔸^σ`, the
tangent space with its intrinsic module structure is the kernel of the Jacobian matrix of the
generators `S` at the coordinates of `x`. -/
noncomputable def tangentSpaceClosedAffineLinearEquiv
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A))) :
    tangentSpace (yoneda.obj (op (closedAffineAlgebra S))) x ≃ₗ[A]
      LinearMap.ker (jacobiMatrixAt (closedAffineEquations S A) (closedAffineCoords x)).mulVecLin :=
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
    closedAffineDerivationLinearEquiv_apply,
    tangentSpaceCorepresentableLinearEquivIntrinsic_apply, tangentSpaceCorepresentableEquiv_apply]

/-- The tangent vector with Jacobian-kernel coordinates `d` has infinitesimal part `d i` at the
variable `X i`. -/
@[simp]
lemma tangentSpaceClosedAffineLinearEquiv_symm_apply
    (x : (yoneda.obj (op (closedAffineAlgebra S))).obj (op (op A)))
    (d : LinearMap.ker
      (jacobiMatrixAt (closedAffineEquations S A) (closedAffineCoords x)).mulVecLin)
    (i : σ) :
    snd (((tangentSpaceClosedAffineLinearEquiv x).symm d).val.unop.hom
      (Ideal.Quotient.mk _ (X i))) = d.val i := by
  rw [← tangentSpaceClosedAffineLinearEquiv_apply, LinearEquiv.apply_symm_apply]

section Cusp

/-- The cusp `y² = x³`, as the set of generators `{X 1 ^ 2 - X 0 ^ 3}` in the two variables
`ULift (Fin 2)`. -/
noncomputable abbrev cuspEquation (R : Type u) [CommRing R] :
    Set (MvPolynomial (ULift.{u} (Fin 2)) R) :=
  {X ⟨1⟩ ^ 2 - X ⟨0⟩ ^ 3}

/-- The Jacobian of the cusp vanishes at the origin. -/
lemma jacobiMatrixAt_cuspEquation_zero :
    jacobiMatrixAt (closedAffineEquations (cuspEquation R) A) 0 = 0 := by
  ext ⟨p, hp⟩ i
  obtain rfl := Set.mem_singleton_iff.mp hp
  simp [closedAffineEquations, pderiv_X]

/-- **The tangent space of the cusp at the origin.** At the origin of the cusp `V(y² − x³)`, the
tangent space is `A²`; over a field `k` it is `k²`, bigger than the dimension of the cusp. -/
noncomputable def tangentSpaceCuspLinearEquiv
    (x : (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))).obj (op (op A)))
    (hx : closedAffineCoords x = 0) :
    tangentSpace (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))) x ≃ₗ[A]
      (Fin 2 → A) :=
  (tangentSpaceClosedAffineLinearEquiv x).trans <|
    (LinearEquiv.ofEq _ _ (by
      rw [hx, jacobiMatrixAt_cuspEquation_zero, Matrix.mulVecLin_zero, LinearMap.ker_zero])).trans
      ((LinearEquiv.ofTop ⊤ rfl).trans (LinearEquiv.funCongrLeft A A Equiv.ulift.symm))

@[simp]
lemma tangentSpaceCuspLinearEquiv_apply
    (x : (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))).obj (op (op A)))
    (hx : closedAffineCoords x = 0)
    (v : tangentSpace (yoneda.obj (op (closedAffineAlgebra (cuspEquation R)))) x) (i : Fin 2) :
    tangentSpaceCuspLinearEquiv x hx v i = snd (v.val.unop.hom (Ideal.Quotient.mk _ (X ⟨i⟩))) :=
  tangentSpaceClosedAffineLinearEquiv_apply x v ⟨i⟩

end Cusp

end TauCeti.FunctorOfPoints
