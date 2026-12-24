/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual

/-!
# Stabilizers of closed subsets of projective space in `GLₙ`

Polynomials in `n` variables form a comodule over the coordinate Hopf algebra `O(GLₙ)`, the
polynomial functions on the dual of the standard representation, on which an invertible matrix
`g` acts by the substitution of standard vectors `TauCeti.polynomialAction g`, `X j ↦ ∑ i, gᵢⱼ X i`
(`TauCeti.GeneralLinear.matrixAction_polynomialActionComodule`). This is the action whose projective
shadow is `Matrix.GeneralLinearGroup.polynomialProjHomeomorph`.

For a set `Z` of points of projective space over a field and a degree `d`, the stabilizer of the
forms of degree `d` vanishing on `Z` is therefore a closed subgroup of `GLₙ`, cut out by the Hopf
ideal `Set.vanishingFormsStabilizerHopfIdeal`. When these forms cut out `Z`, its rational points are
exactly the invertible matrices whose projective transformation carries `Z` onto itself. Every
closed subset of projective space is cut out by its forms of all sufficiently large degrees, so the
setwise stabilizer of a closed subset of projective space is the group of rational points of a
closed subgroup of `GLₙ`. No reducedness is claimed: the subgroup is the stabilizer of a space of
equations, and only its rational points are identified.

In Rosenlicht's proof that a curve of genus at least two has finitely many automorphisms, this is
the algebraic group of projective transformations preserving a projective model of the curve. Its
Hopf ideal is an ideal of the coordinate Hopf algebra of `GLₙ`, which is of finite type
(`TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra`), so the rational points of the identity
component of the quotient have finite index in its rational points
(`TauCeti.FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints`).

## Main declarations

* `TauCeti.GeneralLinear.polynomialActionComodule`: the comodule of polynomials over `O(GLₙ)`.
* `TauCeti.GeneralLinear.basePointsRepresentation_polynomialActionComodule` and
  `TauCeti.GeneralLinear.matrixAction_polynomialActionComodule`: an invertible matrix acts by the
  substitution of standard vectors.
* `Set.vanishingFormsStabilizerHopfIdeal`: the Hopf ideal of the stabilizer of the degree-`d`
  forms vanishing on a set of projective points.
* `Set.mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: when these forms cut out
  the set, its rational points are the matrices preserving the set.
* `IsClosed.exists_forall_mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: for a
  closed set this holds in every sufficiently large degree.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  Section 2, second lemma.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 4 and Theorem 4.27.
-/

public section

open Module MvPolynomial TauCeti
open scoped TensorProduct

universe u

noncomputable section

namespace TauCeti.GeneralLinear

section Comodule

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The comodule of polynomials in `n` variables over the coordinate Hopf algebra of `GLₙ`: the
polynomial functions on the dual of the standard representation, in the coordinates of the dual
basis. An invertible matrix `g` acts by the substitution of standard vectors
`TauCeti.polynomialAction g`, which sends `X j` to `∑ i, gᵢⱼ X i`
(`TauCeti.GeneralLinear.matrixAction_polynomialActionComodule`).

This is deliberately not a global instance, since `MvPolynomial (Fin n) R` carries many
coactions. -/
@[implicit_reducible]
def polynomialActionComodule : Comodule R (coordinateHopfAlgebra R n) (MvPolynomial (Fin n) R) :=
  letI := standardComodule R n
  letI := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  Comodule.polynomial (coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)).dualBasis

variable {R n}

/-- The coaction on polynomials sends the variable `X j` to `∑ i, X i ⊗ xᵢⱼ`, where `xᵢⱼ` are the
entries of the generic matrix. -/
theorem polynomialActionComodule_coact_X (j : Fin n) :
    letI := polynomialActionComodule R n
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (X j : MvPolynomial (Fin n) R) =
      ∑ i, X i ⊗ₜ[R] genericMatrix R n i j := by
  let _ := standardComodule R n
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  let _ := polynomialActionComodule R n
  -- The coordinates of the dual basis are evaluations at the standard basis vectors.
  have hcoord : ((Pi.basisFun R (Fin n)).dualBasis.coord j : Module.Dual R (Module.Dual R _)) =
      Module.Dual.eval R (Fin n → R) (Pi.basisFun R (Fin n) j) :=
    LinearMap.ext fun ψ ↦ by simp
  refine (Comodule.polynomial_coact_X _ j).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hcoord, Comodule.matrixCoefficient_dual_eval, HopfAlgebra.antipode_antipode,
    Basis.coe_dualBasis, genericMatrix_eq_matrixCoefficient]

/-- **Points act on polynomials by substituting standard vectors.** A base-valued point `g` of
`GLₙ` acts on the comodule of polynomials by `TauCeti.polynomialAction` of its matrix. -/
@[simp]
theorem basePointsRepresentation_polynomialActionComodule
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (f : MvPolynomial (Fin n) R) :
    letI := polynomialActionComodule R n
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n)
        (MvPolynomial (Fin n) R) g f =
      polynomialAction (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) R) f := by
  let _ := standardComodule R n
  let _ := Comodule.dual R (coordinateHopfAlgebra R n) (Fin n → R)
  let _ := polynomialActionComodule R n
  let b := (Pi.basisFun R (Fin n)).dualBasis
  -- The point acts by an algebra homomorphism: contract the coefficient leg of the coaction,
  -- itself an algebra homomorphism.
  let Ψ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    (Algebra.TensorProduct.rid R R (MvPolynomial (Fin n) R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R _) g.ofConv).comp
        (Comodule.polynomialCoact (coordinateHopfAlgebra R n) b))
  have hΨ : Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n)
      (MvPolynomial (Fin n) R) g f = Ψ f := by
    rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent,
      Comodule.polynomial_coact_apply, LinearMap.tensorComponent_def]
    simp only [Ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    generalize Comodule.polynomialCoact (coordinateHopfAlgebra R n) b f = x
    induction x using TensorProduct.inductionOn with
    | tmul p h => simp
    | add x y hx hy => simp_all
  rw [hΨ]
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  have hc (j : Fin n) : g.ofConv (HopfAlgebra.antipode R
      (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R n) (b.coord i) (b j))) =
        (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) R) j i := by
    -- Evaluating the antipode at `g` is evaluating at `g⁻¹`, which acts on the dual basis by the
    -- transpose of the action of `g` on the standard basis.
    rw [← AlgHom.antipodeComp_apply, ← WithConv.ofConv_toConv (g.ofConv.antipodeComp),
      ← WithConv.algHom_inv_def, Comodule.apply_matrixCoefficient, Basis.coord_apply,
      Basis.dualBasis_repr, Comodule.basePointsRepresentation_dual_apply, inv_inv,
      basePointsRepresentation_eq_mulVec]
    simp [b]
  simp [Ψ, polynomialAction_X, hc, MvPolynomial.smul_eq_C_mul]

/-- **Invertible matrices act on polynomials by substituting standard vectors.** In the comodule
of polynomials over `O(GLₙ)`, an invertible matrix `g` acts by `TauCeti.polynomialAction g`. -/
@[simp]
theorem matrixAction_polynomialActionComodule (g : Matrix.GeneralLinearGroup (Fin n) R) :
    letI := polynomialActionComodule R n
    matrixAction (MvPolynomial (Fin n) R) g =
      (polynomialAction (g : Matrix (Fin n) (Fin n) R)).toLinearMap := by
  let _ := polynomialActionComodule R n
  refine LinearMap.ext fun f ↦ ?_
  rw [matrixAction_apply, basePointsRepresentation_polynomialActionComodule,
    pointToGeneralLinear_generalLinearToPoint, AlgHom.toLinearMap_apply]

end Comodule

end TauCeti.GeneralLinear

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Set

open AlgebraicGeometry Matrix.GeneralLinearGroup TauCeti.GeneralLinear

variable {k : Type u} [Field k] {n : ℕ}

/-- The **stabilizer of the degree-`d` equations** of a set `Z` of points of projective space over
a field `k`, as a Hopf ideal of the coordinate Hopf algebra of `GLₙ`. It cuts out the closed
subgroup whose points carry the forms of degree `d` vanishing on `Z` onto themselves, for the
action of `GLₙ` on polynomials by substitution of standard vectors
(`TauCeti.GeneralLinear.polynomialActionComodule`). -/
def vanishingFormsStabilizerHopfIdeal
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ) :
    HopfIdeal k (coordinateHopfAlgebra k n) :=
  letI := polynomialActionComodule k n
  ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) k d).subtype).stabilizerHopfIdeal
    (coordinateHopfAlgebra k n)

/-- The stabilizer Hopf ideal of the degree-`d` equations of `Z` is the stabilizer Hopf ideal of
the subspace of polynomials formed by these equations. -/
theorem vanishingFormsStabilizerHopfIdeal_def
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ) :
    letI := polynomialActionComodule k n
    Z.vanishingFormsStabilizerHopfIdeal d =
      ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) k d).subtype).stabilizerHopfIdeal
        (coordinateHopfAlgebra k n) := (rfl)

/-- **Rational points of the stabilizer of the equations of a projective set.** If the forms of
degree `d` vanishing on `Z` cut out `Z`, a rational point of `GLₙ` lies in the closed subgroup cut
out by `Z.vanishingFormsStabilizerHopfIdeal d` exactly when its projective transformation carries
`Z` onto itself. -/
theorem mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ)
    (hcut : ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k)
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous d} = Z)
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (Z.vanishingFormsStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
      polynomialProjHomeomorph (pointToGeneralLinear n g) '' Z = Z := by
  let _ := polynomialActionComodule k n
  let ι := (homogeneousSubmodule (Fin n) k d).subtype
  -- On forms of degree `d`, the point acts by the substitution `TauCeti.polynomialRep`.
  have hcomm : Comodule.basePointsRepresentation (H := coordinateHopfAlgebra k n)
      (MvPolynomial (Fin n) k) g ∘ₗ ι = ι ∘ₗ polynomialRep (Fin n) k d (pointToGeneralLinear n g) :=
    LinearMap.ext fun p ↦ by
      simp [ι]
  rw [Z.image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq d hcut,
    vanishingFormsStabilizerHopfIdeal_def,
    Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff, ← Submodule.map_comp, hcomm,
    Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff

end Set

open Matrix.GeneralLinearGroup TauCeti.GeneralLinear in
/-- **The stabilizer of a closed projective set is algebraic.** For a closed subset `Z` of
projective space over a field, in every sufficiently large degree `d` the rational points of the
closed subgroup of `GLₙ` cut out by `Z.vanishingFormsStabilizerHopfIdeal d` are exactly the points
whose projective transformation carries `Z` onto itself. -/
theorem IsClosed.exists_forall_mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    {k : Type u} [Field k] {n : ℕ}
    {Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))} (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
          (Z.vanishingFormsStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
        polynomialProjHomeomorph (pointToGeneralLinear n g) '' Z = Z := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_projectiveSpectrum_zeroLocus_eq
  exact ⟨N, fun d hd ↦
    Z.mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff d (hN d hd)⟩
