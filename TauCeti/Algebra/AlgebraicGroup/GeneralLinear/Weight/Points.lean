/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus

/-!
# Points of weight tori, and powers of weight cocharacters, in the general linear group

An integer weight `w i` on each coordinate of `GL_N` defines the cocharacter
`TauCeti.GeneralLinear.weightCocharacter w`, `t ↦ diag(t ^ w 0, ..., t ^ w (N - 1))`. This file
reads it through the abstract action `TauCeti.Cocharacter.pointsHom` of a cocharacter on unit
points, and computes its powers: the `m`-th power `t ↦ λ(t ^ m)`
(`BialgHom.powCocharacter`) of the weight cocharacter with weights `w` is the weight cocharacter
with weights `w i * m`.

It also computes the points of a weight torus `𝔾ₘ^κ → GLₙ` that factors through a closed subgroup
of `GLₙ` over `ℤ`, as matrices.

## Main declarations

* `TauCeti.GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter`: the cocharacter with weights
  `w` sends a unit `t` to `diag(t ^ w i)`.
* `TauCeti.GeneralLinear.powCocharacter_weightCocharacter`: the `m`-th power of the weight
  cocharacter with weights `w` is the weight cocharacter with weights `w i * m`.
* `TauCeti.GeneralLinear.oppositeCocharacter_weightCocharacter`: the opposite of the weight
  cocharacter with weights `w` is the weight cocharacter with weights `-w`.
* `TauCeti.GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_mapDomain_eq_diagonal`: on points,
  a weight torus in a closed subgroup of `GLₙ` over `ℤ` is the diagonal matrix of its weights.
-/

public section

open CategoryTheory WithConv
open scoped Matrix

namespace TauCeti.GeneralLinear

universe u v

variable {R : Type u} [CommRing R] {N : ℕ}

section Points

variable {A : Type v} [CommRing A] [Algebra R A]

/-- The abstract cocharacter action agrees with the concrete weight cocharacter on points. -/
theorem pointsHom_weightCocharacter (w : Fin N → ℤ) (t : Aˣ) :
    Cocharacter.pointsHom A (weightCocharacter (R := R) w) t =
      weightCocharacterPoints w
        ((MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm t) := by
  rw [Cocharacter.pointsHom_apply, mapDomain_weightCocharacter,
    ← MultiplicativeGroup.pointsMulEquiv_symm_apply]

/-- The cocharacter with weights `w` sends `t` to `diag(t ^ w i)`. -/
theorem pointsMulEquiv_pointsHom_weightCocharacter (w : Fin N → ℤ) (t : Aˣ) :
    pointsMulEquiv N (Cocharacter.pointsHom A (weightCocharacter (R := R) w) t) =
      Matrix.GeneralLinearGroup.diagonal (weightDiagonalUnits w t) := by
  rw [pointsHom_weightCocharacter, pointsMulEquiv_weightCocharacterPoints,
    MulEquiv.apply_symm_apply]

/-- The constant-weight cocharacter acts on points by a scalar matrix. -/
theorem pointsMulEquiv_pointsHom_weightCocharacter_const (k : ℤ) (t : Aˣ) :
    pointsMulEquiv N (Cocharacter.pointsHom A (weightCocharacter (R := R) (fun _ : Fin N ↦ k)) t) =
      (Matrix.diagonal (fun _ ↦ (↑(t ^ k) : A)) : Matrix (Fin N) (Fin N) A) := by
  rw [pointsMulEquiv_pointsHom_weightCocharacter, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  simp only [weightDiagonalUnits_apply]

/-- In the basis `b`, a point of the constant-weight cocharacter acts on coordinates by
scaling the vector by `t ^ k`. -/
theorem _root_.Module.Basis.pointsMulEquiv_pointsHom_weightCocharacter_const_mulVec
    {M : Type*} [AddCommMonoid M] [Module A M] (b : Module.Basis (Fin N) A M)
    (k : ℤ) (t : Aˣ) (x : M) :
    (pointsMulEquiv N (Cocharacter.pointsHom A (weightCocharacter (R := R) (fun _ ↦ k)) t) :
      Matrix (Fin N) (Fin N) A) *ᵥ b.equivFun x = b.equivFun ((↑(t ^ k) : A) • x) := by
  rw [pointsMulEquiv_pointsHom_weightCocharacter_const, Matrix.diagonal_const_mulVec, map_smul]

end Points

/-- The `m`-th power `t ↦ λ(t ^ m)` of the weight cocharacter with weights `w` is the weight
cocharacter with weights `w i * m`. -/
@[simp]
theorem powCocharacter_weightCocharacter (w : Fin N → ℤ) (m : ℤ) :
    (weightCocharacter (R := R) w).powCocharacter m = weightCocharacter (fun i ↦ w i * m) := by
  -- Both cocharacters send a unit `u` to the diagonal point with entries `u ^ (w i * m)`.
  have hpts : ∀ u : (LaurentPolynomial R)ˣ,
      Cocharacter.pointsHom (LaurentPolynomial R)
          ((weightCocharacter (R := R) w).powCocharacter m) u =
        Cocharacter.pointsHom (LaurentPolynomial R)
          (weightCocharacter (R := R) (fun i ↦ w i * m)) u := by
    intro u
    apply (pointsMulEquiv (R := R) (A := LaurentPolynomial R) N).injective
    rw [BialgHom.pointsHom_powCocharacter, pointsMulEquiv_pointsHom_weightCocharacter,
      pointsMulEquiv_pointsHom_weightCocharacter]
    congr 1
    funext i
    rw [weightDiagonalUnits_apply, weightDiagonalUnits_apply, ← zpow_mul, mul_comm]
  -- A cocharacter is determined by its value at the generic point `T` of `𝔾ₘ`.
  apply Cocharacter.genericPoint_injective
  rw [Cocharacter.genericPoint_eq_pointsHom, Cocharacter.genericPoint_eq_pointsHom]
  exact hpts _

/-- The opposite of the weight cocharacter with weights `w` is the weight cocharacter with weights
`-w`. -/
@[simp]
theorem oppositeCocharacter_weightCocharacter (w : Fin N → ℤ) :
    (weightCocharacter (R := R) w).oppositeCocharacter = weightCocharacter (-w) := by
  rw [← BialgHom.powCocharacter_neg_one, powCocharacter_weightCocharacter]
  congr 1
  funext i
  simp

/-- Let `f` be a homomorphism from a split torus to the closed subgroup of `GLₙ` over `ℤ` defined by
`I`, whose composite with the inclusion into `GLₙ` is the weight torus of `wt`. Then `f` sends a
point of the torus to the diagonal matrix of the values of the weights at that point. -/
-- Not `@[simp]`: `coe_mulEquiv_apply` already rewrites the left side.
theorem IntegralPointsPresentation.coe_mulEquiv_mapDomain_eq_diagonal {κ : Type} [Fintype κ] {n : ℕ}
    {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)} {A : CommAlgCat.{v} ℤ}
    (P : IntegralPointsPresentation n I A) {wt : Fin n → κ → ℤ}
    {f : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I ⟶
      (DiagonalizableGroup.coordinateRing ℤ (SplitTorus.characterGroup κ)).obj}
    (hf : CommHopfAlgCat.mkQuotient _ _ ≫ f = weightTorusCoordinateMap wt)
    (q : WithConv (MonoidAlgebra ℤ (Multiplicative (κ →₀ ℤ)) →ₐ[ℤ] A)) :
    (P.mulEquiv (f.hom.mapDomain q) : Matrix.GeneralLinearGroup (Fin n) A) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦
        torusCharacter (SplitTorus.pointsMulEquiv q) (wt i) := by
  have h := pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap wt A q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h
  rw [coe_mulEquiv_mapDomain, hf]
  exact h

end TauCeti.GeneralLinear
