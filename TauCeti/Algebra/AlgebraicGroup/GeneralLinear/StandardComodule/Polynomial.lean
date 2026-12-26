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
import Mathlib.RingTheory.MvPolynomial.Tower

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

/-- The polynomial comodule is the generic polynomial construction for the standard basis. -/
theorem polynomialComodule_def :
    polynomialComodule (k := k) n =
      Comodule.polynomial (coordinateHopfAlgebra k n) (Pi.basisFun k (Fin n)) := (rfl)

/-- The coaction of the polynomial comodule substitutes the antipodes of the standard matrix
coefficients into the variables. -/
theorem polynomialComodule_coact :
    letI := polynomialComodule (k := k) n
    Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) (M := MvPolynomial (Fin n) k) =
      (Comodule.polynomialCoact (coordinateHopfAlgebra k n)
        (Pi.basisFun k (Fin n))).toLinearMap :=
  Comodule.polynomial_coact (Pi.basisFun k (Fin n))

attribute [local instance] polynomialComodule

/-- After extension of scalars, a point acts on polynomial functions by substituting
its inverse matrix into the variables. -/
theorem algebraTensorAlgEquiv_endOfPoint_polynomialComodule
    {A : Type*} [CommRing A] [Algebra k A]
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] A)) (f : MvPolynomial (Fin n) k) :
    MvPolynomial.algebraTensorAlgEquiv k A
        (Comodule.endOfPoint (MvPolynomial (Fin n) k) g.ofConv (1 ⊗ₜ[k] f)) =
      MvPolynomial.aeval (fun i ↦ ∑ j,
        MvPolynomial.C ((pointsMulEquiv n g)⁻¹ i j) * MvPolynomial.X j) f := by
  rw [Comodule.algebraTensorAlgEquiv_endOfPoint_polynomial (Pi.basisFun k (Fin n))]
  congr 2
  funext i
  apply Finset.sum_congr rfl
  intro j _
  rw [← genericMatrix_eq_matrixCoefficient, genericMatrix_apply,
    ← coe_inv_pointsMulEquiv_apply]

/-- The rational point action on polynomial functions is inverse linear substitution. -/
@[simp]
theorem basePointsRepresentation_polynomialComodule
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) (f : MvPolynomial (Fin n) k) :
    Comodule.basePointsRepresentation (MvPolynomial (Fin n) k) g f =
      MvPolynomial.linearSubst ((pointsMulEquiv n g)⁻¹).val f := by
  have h := algebraTensorAlgEquiv_endOfPoint_polynomialComodule n g f
  have he (t : k ⊗[k] MvPolynomial (Fin n) k) :
      MvPolynomial.algebraTensorAlgEquiv k k t = TensorProduct.lid k _ t := by
    induction t with
    | tmul a p => simp [MvPolynomial.map_id]
    | add t s ht hs => simp only [map_add, ht, hs]
  rw [he, ← Comodule.basePointsRepresentation_apply] at h
  rw [h, MvPolynomial.linearSubst_eq_aeval]

/-- A scalar point acts on a homogeneous polynomial after extension of scalars by the
corresponding inverse power of that scalar. -/
theorem endOfPoint_polynomialComodule_scalar {A : Type*} [CommRing A] [Algebra k A]
    (a : Aˣ) {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    Comodule.endOfPoint (MvPolynomial (Fin n) k)
        (generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.scalar (Fin n) a)).ofConv
        (1 ⊗ₜ[k] f) = (↑a⁻¹ : A) ^ d • (1 ⊗ₜ[k] f) := by
  apply (MvPolynomial.algebraTensorAlgEquiv k A).injective
  rw [map_smul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul,
    algebraTensorAlgEquiv_endOfPoint_polynomialComodule]
  have he : (fun i ↦ ∑ j, MvPolynomial.C
      ((pointsMulEquiv n
        (generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.scalar (Fin n) a)))⁻¹ i j) *
          MvPolynomial.X j) =
      (↑a⁻¹ : A) • (MvPolynomial.X : Fin n → MvPolynomial (Fin n) A) := by
    funext i
    simp only [pointsMulEquiv_apply,
      pointToGeneralLinear_generalLinearToPoint,
      ← (Matrix.GeneralLinearGroup.scalar (Fin n)).map_inv a,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    simp [Matrix.diagonal_apply, apply_ite, ite_mul, MvPolynomial.smul_eq_C_mul]
  rw [he, hf.aeval_smul_of_algebra, ← MvPolynomial.aeval_map_algebraMap A,
    MvPolynomial.aeval_X_left_apply]

end Ring

section Field

variable {k : Type*} [Field k] (n : ℕ)

attribute [local instance] polynomialComodule

/-- The Hopf ideal defining the closed subgroup of `GLₙ` preserving a space of polynomial
functions. No homogeneity or finite-dimensionality assumption is needed for this construction. -/
def polynomialStabilizerHopfIdeal (W : Submodule k (MvPolynomial (Fin n) k)) :
    HopfIdeal k (coordinateHopfAlgebra k n) :=
  W.stabilizerHopfIdeal (coordinateHopfAlgebra k n)

/-- The polynomial stabilizer ideal is the generic subspace stabilizer for the polynomial
comodule. -/
theorem polynomialStabilizerHopfIdeal_def (W : Submodule k (MvPolynomial (Fin n) k)) :
    polynomialStabilizerHopfIdeal n W = W.stabilizerHopfIdeal (coordinateHopfAlgebra k n) := (rfl)

/-- Rational points of the polynomial stabilizer are exactly matrices preserving the space
under inverse substitution. -/
@[simp]
theorem mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff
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

/-- A point over a value algebra lies in the polynomial stabilizer exactly when its action
carries the scalar extension of the space onto itself. -/
theorem mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff_endOfPoint
    (W : Submodule k (MvPolynomial (Fin n) k)) {A : Type*} [CommRing A] [Algebra k A]
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k A) ↔
      (W.baseChange A).map (Comodule.endOfPoint (MvPolynomial (Fin n) k) g.ofConv) =
        W.baseChange A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    polynomialStabilizerHopfIdeal_def]
  exact W.stabilizerHopfIdeal_le_ker_iff g

/-- Every invertible scalar matrix over a value algebra stabilizes the scalar extension of a
space of homogeneous forms of one fixed degree. -/
theorem generalLinearToPoint_scalar_mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d) {L : Type*} [CommRing L] [Algebra k L] (a : Lˣ) :
    generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.scalar (Fin n) a) ∈
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) := by
  rw [mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff_endOfPoint]
  have hmem (b : Lˣ) : W.baseChange L ≤ (W.baseChange L).comap
      (Comodule.endOfPoint (MvPolynomial (Fin n) k)
        (generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.scalar (Fin n) b)).ofConv) := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro f hf
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem,
      Submodule.mem_comap, TensorProduct.mk_apply]
    rw [endOfPoint_polynomialComodule_scalar n b (hW f hf)]
    exact (W.baseChange L).smul_mem _ (W.tmul_mem_baseChange_of_mem 1 hf)
  apply Comodule.map_endOfPoint_eq_of_mapsTo _ _ _ (mul_inv_cancel _) (W.baseChange L)
    (fun _ hx ↦ Submodule.mem_comap.mp (hmem a hx))
  simpa only [Set.MapsTo, SetLike.mem_coe, ← generalLinearToPoint_inv,
    ← (Matrix.GeneralLinearGroup.scalar (Fin n)).map_inv] using
      fun _ hx ↦ Submodule.mem_comap.mp (hmem a⁻¹ hx)

end Field

end TauCeti.GeneralLinear
