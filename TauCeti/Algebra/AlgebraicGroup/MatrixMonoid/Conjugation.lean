/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.MvPolynomial.Lift

/-!
# Simultaneous conjugation on families of matrices

Let `G = Spec A` be an affine group scheme over a commutative ring `k`, and let `G` act linearly on
`k ^ ν`. In coordinates, the action is a homomorphism `ψ` of bialgebras from the coordinate
bialgebra of the monoid scheme `Mat_ν` of matrices to `A`. For a type `κ`, the affine space
`Mat_ν ^ κ` has the polynomial coordinate ring `MvPolynomial (κ × ν × ν) k`. The group `G` acts on
it on the right by simultaneous conjugation: a point `g` sends the family `X` of matrices to the
family `c ↦ ψ(g)⁻¹ * X c * ψ(g)`. This file defines the action on points, natural in the algebra of
values, and computes its coaction. So `MvPolynomial (κ × ν × ν) k` is a comodule algebra over `A`.

The type `κ` can be infinite. The representation is not assumed to be faithful.

## Main definitions

* `TauCeti.MatrixMonoid.familyPointsEquiv`: the points of `Mat_ν ^ κ` are the families of matrices.
* `BialgHom.pointMatrix`: the matrix by which a point of `G` acts.
* `BialgHom.matrixConjugationAction`: the action of `G` on `Mat_ν ^ κ` by simultaneous conjugation.

## Main results

* `BialgHom.familyPointsEquiv_pointAct`: on points the action is `(X, g) ↦ ψ(g)⁻¹ * X * ψ(g)`.
* `BialgHom.coactAlgHom_matrixConjugationAction_X`: the coaction on the matrix entries.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a, representations as comodules.
-/

public section

noncomputable section

open Matrix WithConv TauCeti.ComoduleAlgebra
open scoped TensorProduct

namespace TauCeti.MatrixMonoid

section Points

variable (k κ ν R : Type*) [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- The points of the affine space `Mat_ν ^ κ` with values in `R` are the families of matrices with
entries in `R`, indexed by `κ`. -/
def familyPointsEquiv : (MvPolynomial (κ × ν × ν) k →ₐ[k] R) ≃ (κ → Matrix ν ν R) :=
  (MvPolynomial.aevalEquiv (κ × ν × ν) k R).symm.trans <|
    (Equiv.curry κ (ν × ν) R).trans <|
      Equiv.piCongrRight fun _ ↦ (Equiv.curry ν ν R).trans Matrix.of

variable {k κ ν R}

/-- The matrices of a point have the values of the point at the coordinate functions as entries. -/
@[simp]
theorem familyPointsEquiv_apply_apply (p : MvPolynomial (κ × ν × ν) k →ₐ[k] R) (c : κ) (i j : ν) :
    familyPointsEquiv k κ ν R p c i j = p (.X (c, i, j)) :=
  MvPolynomial.aevalEquiv_symm_apply p (c, i, j)

/-- The point of a family of matrices evaluates the coordinate functions at the entries. -/
@[simp]
theorem familyPointsEquiv_symm_apply_X (X : κ → Matrix ν ν R) (c : κ) (i j : ν) :
    (familyPointsEquiv k κ ν R).symm X (.X (c, i, j)) = X c i j := by
  rw [← familyPointsEquiv_apply_apply, Equiv.apply_symm_apply]

/-- The identification of points with families of matrices is natural in the algebra of values. -/
theorem familyPointsEquiv_comp {R' : Type*} [CommSemiring R'] [Algebra k R'] (f : R →ₐ[k] R')
    (p : MvPolynomial (κ × ν × ν) k →ₐ[k] R) (c : κ) :
    familyPointsEquiv k κ ν R' (f.comp p) c = (familyPointsEquiv k κ ν R p c).map f :=
  Matrix.ext fun i j ↦ by simp

end Points

end TauCeti.MatrixMonoid

namespace BialgHom

open TauCeti.MatrixMonoid

variable {k ν : Type*} [CommRing k] [Fintype ν] [DecidableEq ν]

section PointMatrix

variable {A R R' : Type*} [Semiring A] [Bialgebra k A] [CommSemiring R] [Algebra k R]
  [CommSemiring R'] [Algebra k R'] (ψ : coordinateBialgebra k ν →ₐc[k] A)

/-- For a representation `ψ` of `G = Spec A` on `k ^ ν`, the matrix by which a point of `G` with
values in `R` acts on `R ^ ν`. -/
def pointMatrix : WithConv (A →ₐ[k] R) →* Matrix ν ν R :=
  (pointsMulEquiv k ν R).toMonoidHom.comp (mapDomain ψ)

/-- The matrix of a point has the values of the matrix coefficients at the point as entries. -/
@[simp]
theorem pointMatrix_apply (g : WithConv (A →ₐ[k] R)) (i j : ν) :
    ψ.pointMatrix g i j = g.ofConv (ψ (coordinateBialgebraAlgEquiv k ν (.X (i, j)))) := by
  simp [pointMatrix]

/-- The matrix of a point is natural in the algebra of values. -/
theorem pointMatrix_mapValue (f : R →ₐ[k] R') (g : WithConv (A →ₐ[k] R)) :
    ψ.pointMatrix (AlgHom.mapValue f g) = (ψ.pointMatrix g).map f :=
  Matrix.ext fun i j ↦ by simp

end PointMatrix

section Conjugation

universe u v w

variable {A : Type v} [CommSemiring A] [HopfAlgebra k A]
  (ψ : coordinateBialgebra k ν →ₐc[k] A) (κ : Type*)

/-- **Simultaneous conjugation of families of matrices.** For a representation `ψ` of `G = Spec A`
on `k ^ ν`, the right action of `G` on `Mat_ν ^ κ` in which a point `g` sends the family `X` to
`c ↦ ψ(g)⁻¹ * X c * ψ(g)`. -/
def matrixConjugationAction : NaturalAction k A (MvPolynomial (κ × ν × ν) k) where
  act p g := (familyPointsEquiv k κ ν _).symm fun c ↦
    ψ.pointMatrix g⁻¹ * familyPointsEquiv k κ ν _ p c * ψ.pointMatrix g
  act_one p := by simp
  act_mul p g h := by simp [mul_assoc]
  comp_act f p g := (familyPointsEquiv k κ ν _).injective <| funext fun c ↦ by
    simp only [familyPointsEquiv_comp, Equiv.apply_symm_apply, Matrix.map_mul,
      ← pointMatrix_mapValue, map_inv]

variable {κ}

private theorem familyPointsEquiv_coactAlgHom (c : κ) :
    familyPointsEquiv k κ ν _ (ψ.matrixConjugationAction κ).coactAlgHom c =
      ψ.pointMatrix (toConv Algebra.TensorProduct.includeRight)⁻¹ *
        familyPointsEquiv k κ ν _ (Algebra.TensorProduct.includeLeft :
          MvPolynomial (κ × ν × ν) k →ₐ[k] MvPolynomial (κ × ν × ν) k ⊗[k] A) c *
        ψ.pointMatrix (toConv Algebra.TensorProduct.includeRight) := by
  rw [NaturalAction.coactAlgHom_def]
  exact congrFun (Equiv.apply_symm_apply _ _) c

/-- **The coaction of simultaneous conjugation on the matrix entries.** The `(i, j)` entry of
`g⁻¹ * X c * g` is the sum of the products `(g⁻¹)ᵢₐ * (X c)ₐᵦ * gᵦⱼ`. -/
theorem coactAlgHom_matrixConjugationAction_X (c : κ) (i j : ν) :
    (ψ.matrixConjugationAction κ).coactAlgHom (.X (c, i, j)) =
      ∑ b, ∑ a, (.X (c, a, b) : MvPolynomial (κ × ν × ν) k) ⊗ₜ[k]
        (HopfAlgebra.antipode k (ψ (coordinateBialgebraAlgEquiv k ν (.X (i, a)))) *
          ψ (coordinateBialgebraAlgEquiv k ν (.X (b, j)))) := by
  rw [← familyPointsEquiv_apply_apply, familyPointsEquiv_coactAlgHom]
  simp [Matrix.mul_apply, Finset.sum_mul]

/-- **Simultaneous conjugation on points.** The point `g` sends the family `X` of matrices to
`c ↦ ψ(g)⁻¹ * X c * ψ(g)`. The values may be in any commutative algebra, in any universe. -/
theorem familyPointsEquiv_pointAct {R : Type*} [CommSemiring R] [Algebra k R]
    (p : MvPolynomial (κ × ν × ν) k →ₐ[k] R) (g : WithConv (A →ₐ[k] R)) (c : κ) :
    letI := (ψ.matrixConjugationAction κ).toComoduleAlgebra
    familyPointsEquiv k κ ν R (p.pointAct g) c =
      ψ.pointMatrix g⁻¹ * familyPointsEquiv k κ ν R p c * ψ.pointMatrix g := by
  let := (ψ.matrixConjugationAction κ).toComoduleAlgebra
  let φ : MvPolynomial (κ × ν × ν) k ⊗[k] A →ₐ[k] R :=
    Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _
  have hp : φ.comp Algebra.TensorProduct.includeLeft = p :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hg : AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight) = g := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.lift_comp_includeRight',
      toConv_ofConv]
  have hg' : AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight)⁻¹ = g⁻¹ :=
    (map_inv _ _).trans (congrArg _ hg)
  rw [AlgHom.pointAct_def, NaturalAction.coactAlgHom_toComoduleAlgebra, familyPointsEquiv_comp,
    familyPointsEquiv_coactAlgHom, Matrix.map_mul, Matrix.map_mul, ← pointMatrix_mapValue,
    ← pointMatrix_mapValue, ← familyPointsEquiv_comp, hp, hg, hg']

end Conjugation

end BialgHom
