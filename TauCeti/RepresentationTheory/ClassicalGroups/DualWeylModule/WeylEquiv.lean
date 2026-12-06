/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

/-!
# Equivalence between the Schur-matrix model and the rational Weyl modules

Over `ℂ`, the untwisted Schur representation `TauCeti.DualWeylModule.schurRepresentation ℂ N μ 0`
is a polynomial representation (`TauCeti.DualWeylModule.isPolynomialRep_schurRepresentation_zero`)
because the entries of `schurMatrix μ g` are polynomials in the entries of `g`
(`TauCeti.DualWeylModule.map_schurMatrix_mvPolynomialX`), and twisting by `det ^ e` preserves
rationality (`TauCeti.DualWeylModule.isRationalRep_schurRepresentation`). On the diagonal torus
`diagGL t`, its character equals `(∏ i, t i) ^ e * s_μ(t)`
(`TauCeti.DualWeylModule.char_schurRepresentation_diagonal`). When `μ.colLen 0 ≤ N`, this matches
the character of `TauCeti.rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`, so by
`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq` the two representations are
equivalent (`TauCeti.DualWeylModule.nonempty_equiv_schurRepresentation_rationalWeylRep`), and in
particular `schurRepresentation ℂ N μ e` is irreducible
(`TauCeti.DualWeylModule.isIrreducible_schurRepresentation`).

## Main results

* `TauCeti.DualWeylModule.isPolynomialRep_schurRepresentation_zero`:
  `schurRepresentation ℂ N μ 0` is a polynomial representation.
* `TauCeti.DualWeylModule.isRationalRep_schurRepresentation`: `schurRepresentation ℂ N μ e` is a
  rational representation for every `e : ℤ`.
* `TauCeti.DualWeylModule.nonempty_equiv_schurRepresentation_rationalWeylRep`: equivalence of
  `schurRepresentation ℂ N μ e` with `rationalWeylRep ℂ N ((weightOfShape N μ).shift e)` whenever
  `μ.colLen 0 ≤ N`.
* `TauCeti.DualWeylModule.nonempty_equiv_schurRepresentation_weylRepOfShape`: equivalence of
  `schurRepresentation ℂ N μ 0` with `weylRepOfShape ℂ N μ`.
* `TauCeti.DualWeylModule.isIrreducible_schurRepresentation`: `schurRepresentation ℂ N μ e` is
  irreducible whenever `μ.colLen 0 ≤ N`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants* (2009), Chapter 5.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable (N : ℕ) (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)]

/-- Over `ℂ`, the untwisted Schur representation `schurRepresentation ℂ N μ 0` is polynomial. -/
theorem isPolynomialRep_schurRepresentation_zero :
    IsPolynomialRep (schurRepresentation ℂ N μ 0) := by
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  intro T U
  refine TauCeti.Matrix.GeneralLinearGroup.mem_polynomialFunctions.mpr
    ⟨(schurMatrix μ (mvPolynomialX (Fin N) (Fin N) ℤ) T U).map (algebraMap ℤ ℂ), fun g ↦ ?_⟩
  rw [toMatrix_schurRepresentation]
  simpa [eval_map, aeval_def] using
    (congrFun (congrFun (map_schurMatrix_mvPolynomialX μ (g : Matrix (Fin N) (Fin N) ℂ)) T)
      U).symm

/-- Over `ℂ`, the determinant-twisted Schur representation `schurRepresentation ℂ N μ e` is rational
for every `e : ℤ`. -/
theorem isRationalRep_schurRepresentation (e : ℤ) :
    IsRationalRep (schurRepresentation ℂ N μ e) := by
  rw [isRationalRep_iff_forall_mem_rationalFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  have hpoly := (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Pi.basisFun ℂ (BoundedSSYT N μ))).mp (isPolynomialRep_schurRepresentation_zero N μ)
  intro T U
  have heq : (fun g : GL (Fin N) ℂ ↦
        LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
          (schurRepresentation ℂ N μ e g) T U) =
      (fun g : GL (Fin N) ℂ ↦ ((Matrix.GeneralLinearGroup.det g ^ e : ℂˣ) : ℂ)) *
        (fun g : GL (Fin N) ℂ ↦
          LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
            (schurRepresentation ℂ N μ 0 g) T U) := by
    funext g
    rw [Pi.mul_apply, toMatrix_schurRepresentation, toMatrix_schurRepresentation]
    simp
  rw [heq]
  exact Subalgebra.mul_mem _
    (TauCeti.Matrix.GeneralLinearGroup.det_zpow_mem_rationalFunctions e)
    (TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions_le_rationalFunctions (hpoly T U))

/-- **Comparison with the rational Weyl module.** For any Young diagram `μ` with at most `N` rows
and any integer `e`, `schurRepresentation ℂ N μ e` is equivalent as a `GL (Fin N) ℂ`-representation
to `rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`. -/
theorem nonempty_equiv_schurRepresentation_rationalWeylRep (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Nonempty ((schurRepresentation ℂ N μ e).Equiv
      (rationalWeylRep ℂ N ((weightOfShape N μ).shift e))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ)
    (W' := ↥(weylModuleOfShape ℂ N ((weightOfShape N μ).shift e).detShiftShape).toSubmodule)
    (isRationalRep_schurRepresentation N μ e)
    (isRationalRep_rationalWeylRep N ((weightOfShape N μ).shift e)) fun t ↦ ?_
  rw [char_schurRepresentation_diagonal,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N hμ]

/-- **Comparison with the polynomial Weyl module.** For any Young diagram `μ`,
`schurRepresentation ℂ N μ 0` is equivalent as a `GL (Fin N) ℂ`-representation to
`weylRepOfShape ℂ N μ`. -/
theorem nonempty_equiv_schurRepresentation_weylRepOfShape :
    Nonempty ((schurRepresentation ℂ N μ 0).Equiv (weylRepOfShape ℂ N μ)) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ) (W' := ↥(weylModuleOfShape ℂ N μ).toSubmodule)
    (isPolynomialRep_schurRepresentation_zero N μ).isRationalRep
    (isPolynomialRep_weylRepOfShape N μ).isRationalRep fun t ↦ ?_
  rw [char_schurRepresentation_diagonal, zpow_zero, Units.val_one, one_mul,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- For any Young diagram `μ` with at most `N` rows and any `e : ℤ`,
`schurRepresentation ℂ N μ e` is an irreducible representation of `GL (Fin N) ℂ`. -/
theorem isIrreducible_schurRepresentation (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    (schurRepresentation ℂ N μ e).IsIrreducible := by
  obtain ⟨eW⟩ := nonempty_equiv_schurRepresentation_rationalWeylRep N μ hμ e
  exact eW.symm.isIrreducible (isIrreducible_rationalWeylRep ℂ N ((weightOfShape N μ).shift e))

end TauCeti.DualWeylModule
