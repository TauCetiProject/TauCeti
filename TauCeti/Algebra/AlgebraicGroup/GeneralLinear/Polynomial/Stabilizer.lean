/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Closed stabilizers of spaces of polynomial equations

The general linear group acts on polynomial functions by inverse substitution,
`f(X) ↦ f(g⁻¹ X)`. The existing polynomial comodule of the standard representation realizes
this action over every value algebra. Its subspace stabilizer is therefore a closed subgroup
of `GLₙ`, rather than merely an abstract group of matrices. This file identifies its rational
points with the matrices preserving the given space of polynomials.

The constructions specialize `Comodule.polynomial` and `Submodule.stabilizerHopfIdeal`;
the point comparison uses their existing evaluation and stabilizer characterizations.

If the space consists of homogeneous forms of one degree, every scalar matrix belongs to the
stabilizer. Thus the stabilizer can be passed to the projective general linear group, as needed
for automorphisms preserving the equations of a projective variety.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  §2, second lemma.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 4–5.
-/

public noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

section Ring

variable {k : Type*} [CommRing k] (n : ℕ)

attribute [local instance] standardComodule

/-- The comodule of polynomial functions on the standard representation of `GLₙ`.
Its point action substitutes the inverse matrix into the variables. -/
@[instance_reducible]
def polynomialComodule : Comodule k (coordinateHopfAlgebra k n) (MvPolynomial (Fin n) k) :=
  Comodule.polynomial (coordinateHopfAlgebra k n) (Pi.basisFun k (Fin n))

attribute [local instance] polynomialComodule

/-- The rational point action on polynomial functions is inverse linear substitution. -/
theorem basePointsRepresentation_polynomialComodule
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) (f : MvPolynomial (Fin n) k) :
    Comodule.basePointsRepresentation (MvPolynomial (Fin n) k) g f =
      MvPolynomial.linearSubst ((pointsMulEquiv n g)⁻¹).val f := by
  have h := Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial
    (Pi.basisFun k (Fin n)) g.ofConv f
  have he (t : k ⊗[k] MvPolynomial (Fin n) k) :
      MvPolynomial.algebraTensorAlgEquiv k k t = TensorProduct.lid k _ t := by
    induction t with
    | tmul a p => simp [MvPolynomial.map_id]
    | add t s ht hs => simp only [map_add, ht, hs]
  rw [he, ← Comodule.basePointsRepresentation_apply] at h
  rw [h, MvPolynomial.linearSubst_eq_aeval]
  congr 1
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  rw [← genericMatrix_eq_matrixCoefficient, genericMatrix_apply,
    ← coe_inv_pointsMulEquiv_apply]

end Ring

section Field

variable {k : Type*} [Field k] (n : ℕ)

attribute [local instance] polynomialComodule

/-- The Hopf ideal defining the closed subgroup of `GLₙ` preserving a space of polynomial
functions. No homogeneity or finite-dimensionality assumption is needed for this construction. -/
def polynomialStabilizerHopfIdeal (W : Submodule k (MvPolynomial (Fin n) k)) :
    HopfIdeal k (coordinateHopfAlgebra k n) :=
  W.stabilizerHopfIdeal (coordinateHopfAlgebra k n)

/-- Rational points of the polynomial stabilizer are exactly matrices preserving the space
under inverse substitution. -/
@[simp]
theorem mem_polynomialStabilizerHopfIdeal_points_iff
    (W : Submodule k (MvPolynomial (Fin n) k))
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k k) ↔
      W.map (MvPolynomial.linearSubst ((pointsMulEquiv n g)⁻¹).val).toLinearMap = W := by
  rw [polynomialStabilizerHopfIdeal,
    Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff]
  have he : Comodule.basePointsRepresentation (MvPolynomial (Fin n) k) g =
      (MvPolynomial.linearSubst ((pointsMulEquiv n g)⁻¹).val).toLinearMap :=
    LinearMap.ext (basePointsRepresentation_polynomialComodule n g)
  rw [he]

/-- Every scalar matrix stabilizes a space of homogeneous forms of one fixed degree. -/
theorem generalLinearToPoint_scalar_mem_polynomialStabilizer
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d) (a : kˣ) :
    generalLinearToPoint n (Matrix.GeneralLinearGroup.scalar (Fin n) a) ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k k) := by
  rw [mem_polynomialStabilizerHopfIdeal_points_iff, pointsMulEquiv_apply,
    pointToGeneralLinear_generalLinearToPoint]
  have he : ((Matrix.GeneralLinearGroup.scalar (Fin n) a)⁻¹).val =
      (↑a⁻¹ : k) • (1 : Matrix (Fin n) (Fin n) k) := by
    rw [← (Matrix.GeneralLinearGroup.scalar (Fin n)).map_inv a]
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [he]
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    simpa only [AlgHom.toLinearMap_apply, (hW f hf).linearSubst_smul,
      MvPolynomial.linearSubst_one, AlgHom.id_apply] using W.smul_mem ((↑a⁻¹ : k) ^ d) hf
  · intro f hf
    refine ⟨(↑a : k) ^ d • f, W.smul_mem _ hf, ?_⟩
    simp only [AlgHom.toLinearMap_apply, map_smul, (hW f hf).linearSubst_smul,
      MvPolynomial.linearSubst_one, AlgHom.id_apply, smul_smul]
    simp

end Field

end TauCeti.GeneralLinear
