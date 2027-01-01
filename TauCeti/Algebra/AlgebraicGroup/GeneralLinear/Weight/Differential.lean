/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.DiagonalRepresentation

/-!
# Differentials of represented weight-torus cocharacters

Suppose a weight representation factors through a commutative bialgebra `H`. A cocharacter
of its weight torus differentiates to the diagonal matrix of character–cocharacter pairings,
multiplied by its tangent parameter. The formula holds over every coefficient algebra and
requires no smoothness or projectivity assumption.

This gives the matrix calculation for identifying simple-coroot differentials with Cartan
vectors in a group defined by generators inside a general linear group.

The weight cocharacter `t ↦ diag(t ^ w a)` of `GL_N` itself, `weightCocharacter w`, is the
special case read directly off the generic matrix entries: it differentiates to the diagonal
matrix of its weights. For `w = Pi.single i 1` this is the matrix unit `Eᵢᵢ`, which is how a
weight vector of a rational representation is seen to be an eigenvector of `Eᵢᵢ`.

## Main declarations

* `cocharacter_comp_apply_X_of_weightTorus`: a represented weight-torus cocharacter on the generic
  matrix entries.
* `tangentMatrix_derivationComp_cocharacter_of_weightTorus`: the matrix of a represented
  weight-torus cocharacter differential over any coefficient algebra.
* `tangentMatrix_derivationComp_of_weightTorus`: the matrix of the differential of the represented
  weight torus itself, in the coordinates of the torus.
* `weightCocharacter_apply_X`: the coordinate morphism of the weight cocharacter
  `t ↦ diag(t ^ w a)` of `GL_N` on the generic matrix entries.
* `cocharacter_diagonalTorusCoordinateMap`: a cocharacter of the diagonal torus, composed with
  the inclusion of the torus in `GL_N`, is the weight cocharacter of its weights.
* `weightSpace_diagonalTorus_le_cocharacterWeightSpace_weightCocharacter`: a weight cocharacter
  acts on a vector of torus weight `x` through its pairing with `x`.
* `tangentMatrix_derivationComp_weightCocharacter`: its differential, the diagonal matrix of the
  weights `w a` times the tangent parameter.
-/

public section

namespace TauCeti.GeneralLinear

noncomputable section

universe u v w x

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
variable {sigma : Type w} [Finite sigma] {H : Type x} [CommRing H] [Bialgebra R H]
variable {N : ℕ} (q : coordinateHopfAlgebra R N →ₐc[R] H)
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative (sigma →₀ ℤ)))
  (wt : Fin N → sigma → ℤ) (hπ : π.comp q = weightTorusCoordinateBialgHom (S := R) wt)
  (ψ : Multiplicative (sigma →₀ ℤ) →* Multiplicative ℤ)

/-- **The weight cocharacter on the generic matrix entries**: its coordinate morphism sends the
generic diagonal entry `xₐₐ` to the Laurent monomial `T ^ w a` and every off-diagonal entry to
zero. This is the coordinate form of `t ↦ diag(t ^ w a)`, read off at the universal point. -/
@[simp]
theorem weightCocharacter_apply_X (w : Fin N → ℤ) (a b : Fin N) :
    weightCocharacter (R := R) w
        (coordinateHopfAlgebraAlgEquiv R N (coordinateRingMap R N (MvPolynomial.X (a, b)))) =
      if a = b then LaurentPolynomial.T (w a) else 0 := by
  have h := congrArg (fun p ↦ (pointsMulEquiv N p).val a b)
    (mapDomain_weightCocharacter (R := R) w (WithConv.toConv (AlgHom.id R _)))
  rw [pointsMulEquiv_weightCocharacterPoints] at h
  simp only [BialgHom.mapDomain_apply, AlgHom.id_comp, pointsMulEquiv_apply,
    pointToGeneralLinear_apply, BialgHom.coe_toAlgHom, MultiplicativeGroup.pointsMulEquiv_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, weightDiagonalUnits_apply] at h
  rw [h, ← laurentEval_T (R := R), laurentEval_laurentEvalEquiv_symm, AlgHom.id_apply]

/-- **The cocharacters of the diagonal torus of `GL_N` are the weight cocharacters**: the
cocharacter `ψ` of the diagonal torus, followed by the inclusion into `GL_N`, is
`t ↦ diag(t ^ w a)`, where `w a` is the pairing of `ψ` with the `a`-th coordinate character. -/
@[simp]
theorem cocharacter_diagonalTorusCoordinateMap
    (ψ : Multiplicative (ULift.{u} (Fin N) →₀ ℤ) →* Multiplicative ℤ) :
    (diagonalTorusCoordinateMap (R := R) (N := N)).hom.cocharacter ψ =
      weightCocharacter (R := R) fun a ↦
        (ψ (Multiplicative.ofAdd (Finsupp.single (ULift.up a) 1))).toAdd := by
  refine coordinateHopfAlgebra_bialgHom_ext R N fun a b ↦ ?_
  rw [weightCocharacter_apply_X, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply,
    diagonalTorusCoordinateMap_X]
  split_ifs <;> simp only [BialgHom.cocharacter_id_single, LaurentPolynomial.T, map_zero]

/-- The cocharacter of the diagonal torus of `GL_N` with coordinates `w` is the weight
cocharacter `t ↦ diag(t ^ w a)`. -/
theorem cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm (w : Fin N → ℤ) :
    (diagonalTorusCoordinateMap (R := R) (N := N)).hom.cocharacter
        (SplitTorus.cocharEquiv.symm fun a ↦ w a.down) =
      weightCocharacter (R := R) w := by
  rw [cocharacter_diagonalTorusCoordinateMap]
  congr 1
  funext a
  rw [← SplitTorus.cocharEquiv_apply, Equiv.apply_symm_apply]

/-- **A weight cocharacter acts on a torus weight vector through the pairing.** Over a
commutative ring, a vector of weight `x = (x₀, …, x_{N-1})` for the diagonal torus of `GL_N` is
multiplied by `t ^ (x₀ w₀ + ⋯ + x_{N-1} w_{N-1})` under `diag(t ^ w₀, …, t ^ w_{N-1})`. -/
theorem weightSpace_diagonalTorus_le_cocharacterWeightSpace_weightCocharacter
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R (coordinateHopfAlgebra R N) V]
    (w : Fin N → ℤ) (x : Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) :
    DiagonalizableGroup.weightSpace V (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toCoalgHom
        x ≤
      (weightCocharacter (R := R) w).cocharacterWeightSpace V
        (∑ a, Multiplicative.toAdd x (ULift.up a) * w a) := by
  -- The pairing of `x` with the cocharacter of coordinates `w` is `∑ xₐ wₐ`.
  have hx : DiagonalizableGroup.pairing x (SplitTorus.cocharEquiv.symm fun a ↦ w a.down) =
      ∑ a, Multiplicative.toAdd x (ULift.up a) * w a := by
    rw [← ofAdd_toAdd x, SplitTorus.pairing_ofAdd_cocharEquiv_symm, toAdd_ofAdd]
    exact Equiv.sum_comp Equiv.ulift fun a ↦ x.toAdd (ULift.up a) * w a
  simpa only [cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm, hx] using
    BialgHom.weightSpace_le_cocharacterWeightSpace_cocharacter
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom V
      (SplitTorus.cocharEquiv.symm fun a ↦ w a.down) x

/-- **The differential of the weight cocharacter** `t ↦ diag(t ^ w a)` is the diagonal matrix of
its weights, multiplied by the tangent parameter. -/
@[simp]
theorem tangentMatrix_derivationComp_weightCocharacter (w : Fin N → ℤ)
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) B)) :
    tangentMatrix N (derivationComp (B := B) (weightCocharacter (R := R) w) d) =
      Matrix.diagonal fun a ↦ w a • MultiplicativeGroup.tangentLinearEquiv d := by
  ext a b
  rw [tangentMatrix_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    weightCocharacter_apply_X, Matrix.diagonal_apply]
  split_ifs
  · rw [MultiplicativeGroup.derivation_T_zsmul, map_zsmul,
      MultiplicativeGroup.tangentLinearEquiv_apply]
  · rw [map_zero, map_zero]

include hπ

/-- Let `q` be a representation of a group with a torus `π` such that `π` acts through `q` with the
weights `wt a`. The cocharacter `ψ` of the torus acts through `q` as the diagonal matrix with
entries `t ^ ⟨wt a, ψ⟩`. -/
theorem cocharacter_comp_apply_X_of_weightTorus (a b : Fin N) :
    π.cocharacter ψ
        (q (coordinateHopfAlgebraAlgEquiv R N
          (coordinateRingMap R N (MvPolynomial.X (a, b))))) =
      if a = b then
        LaurentPolynomial.T
          (ψ (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm (wt a)))).toAdd
      else 0 := by
  rw [← BialgHom.cocharacter_id_comp π ψ, BialgHom.comp_apply,
    ← BialgHom.comp_apply π q, hπ, weightTorusCoordinateBialgHom_X]
  split_ifs <;> simp only [BialgHom.cocharacter_id_single, LaurentPolynomial.T, map_zero]

/-- The differential of a weight-torus cocharacter is diagonal, with entries the integer
character–cocharacter pairings times its tangent parameter. The weight representation may
factor through any commutative bialgebra, and coefficients may lie in any commutative algebra. -/
theorem tangentMatrix_derivationComp_cocharacter_of_weightTorus
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) B)) :
    tangentMatrix N (derivationComp (B := B) q (derivationComp (π.cocharacter ψ) d)) =
      Matrix.diagonal fun a ↦
        (ψ (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm (wt a)))).toAdd •
          MultiplicativeGroup.tangentLinearEquiv d := by
  ext a b
  rw [tangentMatrix_apply, algEquivSelf_derivationComp_apply,
    algEquivSelf_derivationComp_apply]
  simp only [BialgHom.coe_toAlgHom]
  rw [cocharacter_comp_apply_X_of_weightTorus q π wt hπ ψ, Matrix.diagonal_apply]
  split_ifs with hab
  · rw [MultiplicativeGroup.derivation_T_zsmul, map_zsmul,
      MultiplicativeGroup.tangentLinearEquiv_apply]
  · simp only [map_zero]

end

/-- **The differential of a represented weight torus** is the diagonal matrix of the values of the
weights on the tangent vector. The weight representation may factor through any commutative
bialgebra, and coefficients may lie in any commutative algebra. -/
theorem tangentMatrix_derivationComp_of_weightTorus {R B σ H : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Fintype σ] [CommRing H] [Bialgebra R H] {N : ℕ}
    (q : coordinateHopfAlgebra R N →ₐc[R] H)
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) (wt : Fin N → σ → ℤ)
    (hπ : π.comp q = weightTorusCoordinateBialgHom wt)
    (d : Derivation R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) B)) :
    tangentMatrix N (derivationComp (B := B) q (derivationComp π d)) =
      Matrix.diagonal fun a ↦ ∑ i, (wt a i : B) * SplitTorus.tangentLinearEquiv d i := by
  obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv R (σ →₀ ℤ) B).symm.surjective d
  rw [← LinearMap.comp_apply, ← derivationComp_comp, hπ, weightTorusCoordinateBialgHom_def]
  simp only [SplitTorus.weightCharacter_def]
  rw [DiagonalizableGroup.tangentMatrix_derivationComp_diagonalCoordinateMap]
  congr 1
  funext a
  rw [← DiagonalizableGroup.algEquivSelf_tangentLinearEquiv_symm_single (R := R) c,
    SplitTorus.algEquivSelf_apply_single]
  simp

end TauCeti.GeneralLinear
