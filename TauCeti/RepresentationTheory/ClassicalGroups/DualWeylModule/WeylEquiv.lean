/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RepresentationTheory.OfGL

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.RepresentationTheory.Character.OfGL
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

/-!
# Equivalence between the Schur-matrix model and the rational Weyl modules

Over `ℂ`, the untwisted Schur representation `Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)`
is a polynomial representation (`TauCeti.DualWeylModule.isPolynomialRep_ofGL_schurRep_zero`)
because the entries of `schurMatrix μ g` are polynomials in the entries of `g`
(`TauCeti.DualWeylModule.map_schurMatrix_mvPolynomialX`), and twisting by `det ^ e` preserves
rationality (`TauCeti.DualWeylModule.isRationalRep_ofGL_schurRep`). On the diagonal torus
`GeneralLinearGroup.diagonal t`, its character equals `(∏ i, t i) ^ e * s_μ(t)` by
`Representation.character_ofGL_apply` and `TauCeti.DualWeylModule.trace_schurMatrix_diagonal`.
When `μ.colLen 0 ≤ N`, this matches the character of
`TauCeti.rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`, so by
`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq` the two representations are
equivalent (`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep`), and in
particular `Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is irreducible
(`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`).

## Main results

* `TauCeti.DualWeylModule.isPolynomialRep_ofGL_schurRep_zero`:
  `Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)` is a polynomial representation.
* `TauCeti.DualWeylModule.isRationalRep_ofGL_schurRep`:
  `Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is a rational representation for every
  `e : ℤ`.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep`: equivalence of
  `Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` with
  `rationalWeylRep ℂ N ((weightOfShape N μ).shift e)` whenever `μ.colLen 0 ≤ N`.
* `TauCeti.DominantWeight.nonempty_equiv_ofGL_schurRep_rationalWeylRep`: the same for a dominant
  weight `l`, with the shape `l.detShiftShape` and the twist `l.detShift`.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_weylRepOfShape`: equivalence of
  `Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)` with `weylRepOfShape ℂ N μ`.
* `TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`:
  `Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is irreducible whenever `μ.colLen 0 ≤ N`.
* `TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep_comp_toUnits`: its restriction to
  `unitaryGroup (Fin N) ℂ` is irreducible whenever `μ.colLen 0 ≤ N`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants* (2009), Chapter 5.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable (N : ℕ) (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)]

/-- Over `ℂ`, the untwisted Schur representation `Representation.ofGL (schurRep μ 0)` is
polynomial. -/
@[simp]
theorem isPolynomialRep_ofGL_schurRep_zero :
    IsPolynomialRep (Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)) := by
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  intro T U
  refine TauCeti.Matrix.GeneralLinearGroup.mem_polynomialFunctions.mpr
    ⟨(schurMatrix μ (mvPolynomialX (Fin N) (Fin N) ℤ) T U).map (algebraMap ℤ ℂ), fun g ↦ ?_⟩
  simpa [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply', eval_map, aeval_def] using
    (congrFun (congrFun (map_schurMatrix_mvPolynomialX μ (g : Matrix (Fin N) (Fin N) ℂ)) T)
      U).symm

/-- Over `ℂ`, the determinant-twisted Schur representation `Representation.ofGL (schurRep μ e)` is
rational for every `e : ℤ`. -/
@[simp]
theorem isRationalRep_ofGL_schurRep (e : ℤ) :
    IsRationalRep (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)) := by
  rw [isRationalRep_iff_forall_mem_rationalFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  have hpoly := (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Pi.basisFun ℂ (BoundedSSYT N μ))).mp (isPolynomialRep_ofGL_schurRep_zero N μ)
  intro T U
  have heq : (fun g : GL (Fin N) ℂ ↦
        LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
          (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e) g) T U) =
      (fun g : GL (Fin N) ℂ ↦ ((Matrix.GeneralLinearGroup.det g ^ e : ℂˣ) : ℂ)) *
        (fun g : GL (Fin N) ℂ ↦
          LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
            (Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0) g) T U) := by
    funext g
    simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']
  rw [heq]
  exact Subalgebra.mul_mem _
    (TauCeti.Matrix.GeneralLinearGroup.det_zpow_mem_rationalFunctions e)
    (TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions_le_rationalFunctions (hpoly T U))

/-- **Comparison with the rational Weyl module.** For any Young diagram `μ` with at most `N` rows
and any integer `e`, `Representation.ofGL (schurRep μ e)` is equivalent as a
`GL (Fin N) ℂ`-representation to `rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`. -/
theorem nonempty_equiv_ofGL_schurRep_rationalWeylRep (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Nonempty ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).Equiv
      (rationalWeylRep ℂ N ((weightOfShape N μ).shift e))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ)
    (W' := ↥(weylModuleOfShape ℂ N ((weightOfShape N μ).shift e).detShiftShape).toSubmodule)
    (isRationalRep_ofGL_schurRep N μ e)
    (isRationalRep_rationalWeylRep N ((weightOfShape N μ).shift e)) fun t ↦ ?_
  rw [Representation.character_ofGL_apply,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N hμ]
  simp [trace_schurMatrix_diagonal]

open scoped Classical in
/-- **Comparison with the rational Weyl module of a dominant weight.** For a dominant weight `l`,
the Schur representation of its polynomial part `l.detShiftShape` twisted by `det ^ l.detShift` is
equivalent to `rationalWeylRep ℂ N l`. -/
theorem _root_.TauCeti.DominantWeight.nonempty_equiv_ofGL_schurRep_rationalWeylRep {N : ℕ}
    (l : DominantWeight N) :
    Nonempty ((Representation.ofGL (schurRep (R := ℂ) (N := N) l.detShiftShape l.detShift)).Equiv
      (rationalWeylRep ℂ N l)) := by
  have h := DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep N l.detShiftShape
    l.colLen_zero_detShiftShape_le l.detShift
  rwa [l.shift_weightOfShape_detShiftShape] at h

/-- **Comparison with the polynomial Weyl module.** For any Young diagram `μ`,
`Representation.ofGL (schurRep μ 0)` is equivalent as a `GL (Fin N) ℂ`-representation to
`weylRepOfShape ℂ N μ`. -/
theorem nonempty_equiv_ofGL_schurRep_weylRepOfShape :
    Nonempty ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)).Equiv
      (weylRepOfShape ℂ N μ)) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ) (W' := ↥(weylModuleOfShape ℂ N μ).toSubmodule)
    (isPolynomialRep_ofGL_schurRep_zero N μ).isRationalRep
    (isPolynomialRep_weylRepOfShape N μ).isRationalRep fun t ↦ ?_
  rw [Representation.character_ofGL_apply,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  simp [trace_schurMatrix_diagonal]

/-- For any Young diagram `μ` with at most `N` rows and any `e : ℤ`,
`Representation.ofGL (schurRep μ e)` is an irreducible representation of `GL (Fin N) ℂ`. -/
theorem isIrreducible_ofGL_schurRep (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).IsIrreducible := by
  obtain ⟨eW⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep N μ hμ e
  exact eW.symm.isIrreducible (isIrreducible_rationalWeylRep ℂ N ((weightOfShape N μ).shift e))

/-- For any Young diagram `μ` with at most `N` rows and any `e : ℤ`, the restriction of
`Representation.ofGL (schurRep μ e)` to `unitaryGroup (Fin N) ℂ` is irreducible. -/
theorem isIrreducible_ofGL_schurRep_comp_toUnits (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Representation.IsIrreducible
      ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).comp Unitary.toUnits) :=
  (isRationalRep_ofGL_schurRep N μ e).isIrreducible_comp_toUnits_iff.mpr
    (isIrreducible_ofGL_schurRep N μ hμ e)

end TauCeti.DualWeylModule
