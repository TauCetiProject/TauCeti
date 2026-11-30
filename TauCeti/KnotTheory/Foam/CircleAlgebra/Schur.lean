/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Chern
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Schur representatives in the circle presentation

The elementary generators `c₁, …, c_a` specify Schur polynomials by the dual Jacobi–Trudi
determinant. `circleSchurPolynomial` is this determinant in the polynomial ring in both
Chern families, before passing to the circle quotient. Substituting elementary symmetric
polynomials in an alphabet of size `a` recovers the usual Schur polynomial. The complementary
`b`-family does not occur, so its values in this substitution are arbitrary.

For a diagram contained in the `a × (N-a)` rectangle, its representative is weighted
homogeneous of degree twice its number of cells when `c_i` and `b_i` have degree `2i`.
These representatives specify the classes whose basis property is needed over the equivariant
coefficient ring. `CircleAlgebra.schur` gives the corresponding quotient classes;
no basis or trace pairing is asserted here.

The elementary-generator convention follows H. Wu, *Equivariant colored sl(N)-homology
for links*, arXiv:1002.2662v2, §2.3. The determinant is Macdonald's dual Jacobi–Trudi formula,
*Symmetric Functions and Hall Polynomials*, Chapter I, (3.5), using the existing
`TauCeti.diagramSchurPoly_eq_det_esymmInt`.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

/-- The dual Jacobi–Trudi representative in the elementary Chern generators. The matrix
has `N-a` rows and columns; its indices are integers, so negative indices give zero. -/
def circleSchurPolynomial (R : Type*) [CommRing R] (N a : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin a ⊕ Fin (N - a)) R :=
  Matrix.det (Matrix.of fun i j : Fin (N - a) ↦
    elementaryCoefficient (fun k : Fin a ↦ X (Sum.inl k))
      ((μ.colLen i : ℤ) - (i : ℤ) + (j : ℤ)))

/-- The defining determinant of a circle Schur representative. -/
theorem circleSchurPolynomial_def (R : Type*) [CommRing R] (N a : ℕ) (μ : YoungDiagram) :
    circleSchurPolynomial R N a μ =
      Matrix.det (Matrix.of fun i j : Fin (N - a) ↦
        elementaryCoefficient (fun k : Fin a ↦ X (Sum.inl k))
          ((μ.colLen i : ℤ) - (i : ℤ) + (j : ℤ))) := (rfl)

/-- Only the first Chern family occurs in the circle Schur representative. -/
theorem circleSchurPolynomial_eq_rename (R : Type*) [CommRing R] (N a : ℕ)
    (μ : YoungDiagram) :
    circleSchurPolynomial R N a μ = rename Sum.inl
      (Matrix.det (Matrix.of fun i j : Fin (N - a) ↦
        elementaryCoefficient (X : Fin a → MvPolynomial _ R)
          ((μ.colLen i : ℤ) - (i : ℤ) + (j : ℤ)))) := by
  rw [circleSchurPolynomial_def, (rename Sum.inl).map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X] using
    ((rename Sum.inl).toRingHom.map_elementaryCoefficient
      (X : Fin a → MvPolynomial _ R) ((μ.colLen i : ℤ) - (i : ℤ) + (j : ℤ))).symm

/-- Circle Schur representatives commute with every coefficient homomorphism. In particular,
the representatives over any commutative ring are obtained from the integral ones. -/
@[simp] theorem _root_.RingHom.map_circleSchurPolynomial
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N a : ℕ) (μ : YoungDiagram) :
    map f (circleSchurPolynomial R N a μ) = circleSchurPolynomial S N a μ := by
  rw [circleSchurPolynomial_def, circleSchurPolynomial_def, (map f).map_det]
  congr 1
  ext i j
  simp

/-- The Chern determinant becomes the Schur polynomial under elementary-symmetric
substitution. The complementary Chern generators can be assigned arbitrary values. -/
theorem aeval_circleSchurPolynomial {R : Type*} [CommRing R] (N a : ℕ) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 ≤ N - a) (b : Fin (N - a) → MvPolynomial (Fin a) R) :
    aeval (Sum.elim (fun i : Fin a ↦ esymm (Fin a) R ((i : ℕ) + 1)) b)
      (circleSchurPolynomial R N a μ) = diagramSchurPoly a R μ := by
  rw [circleSchurPolynomial_def, AlgHom.map_det,
    diagramSchurPoly_eq_det_esymmInt a μ hμ]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← AlgHom.coe_toRingHom, RingHom.map_elementaryCoefficient]
  simp

/-- A circle Schur representative has the prescribed quantum degree. This requires only
the column bound on the diagram; it also holds when the number of rows exceeds `a`. -/
theorem isWeightedHomogeneous_circleSchurPolynomial {R : Type*} [CommRing R]
    (N a : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 ≤ N - a) :
    IsWeightedHomogeneous
      (Sum.elim (fun i : Fin a ↦ 2 * ((i : ℕ) + 1))
        (fun j : Fin (N - a) ↦ 2 * ((j : ℕ) + 1)))
      (circleSchurPolynomial R N a μ) (2 * μ.card) := by
  let p : MvPolynomial (Fin a) R := Matrix.det (Matrix.of fun i j : Fin (N - a) ↦
    elementaryCoefficient X ((μ.colLen i : ℤ) - (i : ℤ) + (j : ℤ)))
  have hp : p.IsWeightedHomogeneous (fun i : Fin a ↦ (i : ℕ) + 1) μ.card := by
    refine isWeightedHomogeneous_of_isHomogeneous_aeval
      (fun i : Fin a ↦ isHomogeneous_esymm (σ := Fin a) (R := R) ((i : ℕ) + 1))
      (algebraicIndependent_iff_injective_aeval.mp
        (algebraicIndependent_esymm R (by simp : a ≤ Fintype.card (Fin a)))) ?_
    have heval : aeval (fun i : Fin a ↦ esymm (Fin a) R ((i : ℕ) + 1)) p =
        diagramSchurPoly a R μ := by
      simpa only [circleSchurPolynomial_eq_rename, aeval_rename, Function.comp_def,
        Sum.elim_inl] using aeval_circleSchurPolynomial N a μ hμ (fun _ ↦ 0)
    rw [heval]
    exact isHomogeneous_diagramSchurPoly
  rw [circleSchurPolynomial_eq_rename, rename_eq_aeval]
  have hp' : p.IsWeightedHomogeneous (fun i : Fin a ↦ 2 * ((i : ℕ) + 1)) (2 * μ.card) := by
    simpa [Function.comp_def] using hp.comp_weight (nsmulAddMonoidHom 2)
  exact hp'.aeval fun i ↦ isWeightedHomogeneous_X R _ (Sum.inl i)

/-- A rectangular Schur representative is nonzero over every nontrivial coefficient ring. -/
theorem circleSchurPolynomial_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (N a : ℕ) (μ : YoungDiagram) (hrow : μ.colLen 0 ≤ a) (hcol : μ.rowLen 0 ≤ N - a) :
    circleSchurPolynomial R N a μ ≠ 0 := by
  intro h
  have heval := aeval_circleSchurPolynomial (R := R) N a μ hcol (fun _ ↦ 0)
  rw [h, map_zero] at heval
  exact diagramSchurPoly_ne_zero hrow heval.symm

/-- The empty diagram represents the multiplicative unit. -/
@[simp] theorem circleSchurPolynomial_bot (R : Type*) [CommRing R] (N a : ℕ) :
    circleSchurPolynomial R N a ⊥ = 1 := by
  rw [circleSchurPolynomial_def, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    simp only [Matrix.of_apply, YoungDiagram.colLen_bot, Int.natCast_zero, zero_sub]
    exact elementaryCoefficient_of_neg _ (by have h : (j : ℕ) < (i : ℕ) := hij; omega)

/-- At full label the Jacobi–Trudi matrix is empty and its determinant is one. -/
@[simp] theorem circleSchurPolynomial_self (R : Type*) [CommRing R] (N : ℕ)
    (μ : YoungDiagram) : circleSchurPolynomial R N N μ = 1 := by
  rw [circleSchurPolynomial_def]
  simp

namespace CircleAlgebra

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- The Schur class specified by its integral Chern determinant. -/
def schur (μ : YoungDiagram) : CircleAlgebra R N a :=
  (polynomialEquiv R N a).symm (circleSchurPolynomial R N a μ)

@[simp] theorem polynomialEquiv_schur (μ : YoungDiagram) :
    polynomialEquiv R N a (schur R N a μ) = circleSchurPolynomial R N a μ := by
  simp [schur]

/-- The Chern determinant represents the stated Schur class in the quotient. -/
theorem schur_eq_mk (μ : YoungDiagram) :
    schur R N a μ = Ideal.Quotient.mk (circleIdeal R N a)
      (MvPolynomial.map (algebraMap R (MvPolynomial (Fin N) R))
        (circleSchurPolynomial R N a μ)) := by
  apply (polynomialEquiv R N a).injective
  rw [polynomialEquiv_schur, polynomialEquiv_mk]
  have h : (aevalTower (parameterMap R N a) X).toRingHom.comp
      (MvPolynomial.map (algebraMap R (MvPolynomial (Fin N) R))) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  exact (RingHom.congr_fun h _).symm

@[simp] theorem schur_bot : schur R N a ⊥ = 1 := by
  apply (polynomialEquiv R N a).injective
  simp

end CircleAlgebra

end TauCeti
