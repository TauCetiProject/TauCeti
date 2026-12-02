/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

/-!
# The bideterminant Weyl representation

The Schur matrices act on the dual of the standard bideterminant basis. Over `ℂ` this
representation agrees with the Young-symmetrizer Weyl representation of the same highest weight,
including determinant twists and shapes with full-height columns. This lets one apply branching
and irreducibility results in the integral coefficient coordinates of the Schur matrices.

The comparison uses `IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`, matching
both torus characters with the Laurent form of the Schur polynomial.
-/

public section

open Matrix MvPolynomial
open TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The action of the determinant-twisted Schur matrices on the coordinates dual to the
standard bideterminants. -/
noncomputable def schurRepresentation (μ : YoungDiagram) (e : ℤ) :
    Representation R (GL (Fin n) R) (BoundedSSYT n μ → R) := by
  classical
  exact (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp (Units.coeHom _)).comp (schurRep μ e)

/-- The action in bideterminant coordinates is multiplication by `det(g)^e S_μ(g)`. -/
@[simp]
theorem schurRepresentation_apply (μ : YoungDiagram) (e : ℤ) (g : GL (Fin n) R)
    (v : BoundedSSYT n μ → R) :
    schurRepresentation μ e g v =
      (↑(g.det ^ e) : R) • (schurMatrix μ (g : Matrix (Fin n) (Fin n) R) *ᵥ v) := by
  classical
  simp [schurRepresentation, Matrix.toLinAlgEquiv'_apply]

/-- The matrix of the action in the coordinate basis is the determinant-twisted Schur matrix. -/
@[simp]
theorem toMatrix'_schurRepresentation (μ : YoungDiagram) [DecidableEq (BoundedSSYT n μ)]
    (e : ℤ) (g : GL (Fin n) R) :
    LinearMap.toMatrix' (schurRepresentation μ e g) =
      (↑(g.det ^ e) : R) • schurMatrix μ (g : Matrix (Fin n) (Fin n) R) := by
  classical
  ext i j
  simp [Matrix.mulVec_single]

/-- Over `ℂ` the determinant-twisted action in bideterminant coordinates is rational. -/
theorem isRationalRep_schurRepresentation (μ : YoungDiagram) (e : ℤ) :
    IsRationalRep (schurRepresentation (R := ℂ) (n := n) μ e) := by
  classical
  refine (isRationalRep_iff_forall_mem_rationalFunctions (Pi.basisFun ℂ (BoundedSSYT n μ))).2
    fun i j ↦ ?_
  have hs : (fun g : GL (Fin n) ℂ ↦ schurMatrix μ (g : Matrix _ _ ℂ) i j) ∈
      polynomialFunctions ℂ n := by
    refine mem_polynomialFunctions.mpr
      ⟨MvPolynomial.map (algebraMap ℤ ℂ) (schurMatrix μ (mvPolynomialX (Fin n) (Fin n) ℤ) i j),
        fun g ↦ ?_⟩
    simpa only [Matrix.map_apply, aeval_def, eval_map] using
      (congr_fun₂ (map_schurMatrix_mvPolynomialX μ (g : Matrix _ _ ℂ)) i j).symm
  simp only [LinearMap.toMatrix_eq_toMatrix', toMatrix'_schurRepresentation, Matrix.smul_apply,
    smul_eq_mul]
  exact mul_mem (det_zpow_mem_rationalFunctions e) (polynomialFunctions_le_rationalFunctions hs)

/-- On the diagonal torus the character is the Schur polynomial times the determinant twist. -/
theorem character_schurRepresentation_diagGL {K : Type*} [Field K] (μ : YoungDiagram) (e : ℤ)
    (t : Fin n → Kˣ) :
    (schurRepresentation μ e).character (diagGL t) =
      (↑((∏ i, t i) ^ e) : K) * eval (fun i ↦ (t i : K)) (diagramSchurPoly n K μ) := by
  classical
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (BoundedSSYT n μ)),
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_schurRepresentation,
    trace_smul, det_diagGL, smul_eq_mul, diagGL_coe,
    trace_schurMatrix_diagonal]

/-- The bideterminant representation of shape `μ` and determinant exponent `e` is isomorphic
to the Young-symmetrizer Weyl representation of highest weight `μ + e·(1,…,1)`. -/
theorem nonempty_equiv_schurRepresentation_rationalWeylRep {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (e : ℤ) :
    Nonempty ((schurRepresentation (R := ℂ) μ e).Equiv
      (rationalWeylRep ℂ n ((weightOfShape n μ).shift e))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT n μ → ℂ)
    (W' := (weylModuleOfShape ℂ n ((weightOfShape n μ).shift e).detShiftShape).toSubmodule)
    (isRationalRep_schurRepresentation μ e)
    (isRationalRep_rationalWeylRep n ((weightOfShape n μ).shift e)) fun t ↦ ?_
  rw [character_schurRepresentation_diagGL,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ n hμ]

end TauCeti.DualWeylModule
