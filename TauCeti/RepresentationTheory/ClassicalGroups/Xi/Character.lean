/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.DiagSL
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SpecialLinear
public import TauCeti.RepresentationTheory.ClassicalGroups.Xi.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Diagonal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Normalizer
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The class in `Ξₙ` of a rational representation of `SL n ℂ`

Let `ρ` be a rational representation of `SL n ℂ`. There is exactly one class `[f]` in the ring
`Ξₙ = Λₙ / (eₙ - 1)` (`TauCeti.Xi`) of symmetric polynomials modulo `eₙ - 1` such that the character
of `ρ` at the diagonal matrix with entries `t`, `t₁ ⋯ tₙ = 1`, is `f(t)`. It is called the
_character class_ of `ρ` (`TauCeti.IsRationalSLRep.characterClass`). Two rational representations
have the same character class exactly when their characters agree on the diagonal matrices.

On the diagonal matrices the character of `ρ` is a polynomial in the entries. Permuting the entries
is a conjugation in `SL n ℂ`, so averaging this polynomial over the permutations of the variables
gives a symmetric polynomial with the same values. The class is unique because a class in `Ξₙ` is
determined by its values at the families with product `1`.

When `ρ` is the restriction of a representation of `GL n ℂ` whose character on the diagonal matrices
of determinant one is given by a symmetric polynomial `f`, its character class is the class of `f`.
For the Schur functor of shape `μ`, `f` is the Schur polynomial `s_μ`.

## Main declarations

* `TauCeti.IsRationalSLRep.existsUnique_character_diagSL_eq_eval`: existence and uniqueness of the
  class in `Ξₙ` giving the character on the diagonal matrices.
* `TauCeti.IsRationalSLRep.characterClass`: the character class.
* `TauCeti.IsRationalSLRep.characterClass_eq_characterClass_iff`: equality of character classes is
  equality of the characters on the diagonal matrices of determinant one.
* `TauCeti.IsRationalSLRep.characterClass_eq_mk_of_equiv_comp_toGL`: the character class of a
  restriction from `GL n ℂ`.
* `TauCeti.IsRationalSLRep.characterClass_schurFunctor` and
  `TauCeti.IsRationalSLRep.characterClass_weylSLRepOfShape`: the character class of the restriction
  of a Schur functor is the class of its Schur polynomial.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Appendix 2 to Chapter 7, p. 445.
* `TauCeti.IsRationalSLRep.existsUnique_character_diagSL_eq_eval` is adapted from
  `existsUnique_isCharacterSL` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CharacterSL.lean`, by Colin Defant
  (Apache-2.0). There the class computes the trace of every element from its eigenvalues; here it
  computes the character on the diagonal matrices. The character class of a restriction from
  `GL n ℂ` is adapted from `exists_isCharacterSL_of_nonempty_equiv` of the same file.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

namespace IsRationalSLRep

variable {ρ : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) W}

/-- **The character of a rational representation of `SL n ℂ` lies in `Ξₙ`.** There is exactly one
class in `Ξₙ` whose value at every family `t` with `t₁ ⋯ tₙ = 1` is the character of `ρ` at the
diagonal matrix with entries `t`. -/
theorem existsUnique_character_diagSL_eq_eval (h : IsRationalSLRep ρ) :
    ∃! ξ : Xi n ℂ, ∀ (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1),
      ρ.character (diagSL t ht) = Xi.eval t ht ξ := by
  obtain ⟨b, P, hP⟩ := (isRationalSLRep_iff ρ).mp h
  -- The restriction of the trace of the matrix `P` to the diagonal matrices.
  let p : MvPolynomial (Fin n) ℂ := aeval (fun ij => diagonal X ij.1 ij.2) (∑ i, P i i)
  have hchar (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1) :
      ρ.character (diagSL t ht) = MvPolynomial.eval (fun i => (t i : ℂ)) p := by
    rw [← aeval_eq_eval, aeval_aeval_diagonal_X, aeval_eq_eval, map_sum, Representation.character,
      LinearMap.trace_eq_matrix_trace ℂ b, trace]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, hP, coe_diagSL]
  obtain ⟨f, hf⟩ := exists_symmetricSubalgebra_eval_eq p
    (Nat.cast_ne_zero.mpr (Fintype.card (Fin n)).factorial_ne_zero).isUnit
  have hξ (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1) :
      ρ.character (diagSL t ht) = Xi.eval t ht (Ideal.Quotient.mk _ f) := by
    rw [Xi.eval_mk, hf _ fun w => ?_, hchar t ht]
    -- Permuting the entries of the diagonal matrix does not change the character.
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_diagSL_comp_perm t ht w)
    rw [← hchar t ht, ← ρ.char_conj (diagSL t ht) c, hc, hchar]
    simp only [Function.comp_def]
  exact ⟨_, hξ, fun ξ h' => Xi.ext_eval fun t ht => by rw [← h' t ht, hξ t ht]⟩

/-- **The character class** of a rational representation `ρ` of `SL n ℂ`: the class in `Ξₙ` whose
value at every family `t` with `t₁ ⋯ tₙ = 1` is the character of `ρ` at the diagonal matrix with
entries `t`. -/
noncomputable def characterClass (h : IsRationalSLRep ρ) : Xi n ℂ :=
  h.existsUnique_character_diagSL_eq_eval.choose

/-- The value of the character class at `t` is the character at the diagonal matrix with entries
`t`. -/
@[simp]
theorem eval_characterClass (h : IsRationalSLRep ρ) (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1) :
    Xi.eval t ht h.characterClass = ρ.character (diagSL t ht) :=
  (h.existsUnique_character_diagSL_eq_eval.choose_spec.1 t ht).symm

/-- The character class is the only class with the values of the character on the diagonal
matrices. -/
theorem characterClass_eq_iff (h : IsRationalSLRep ρ) {ξ : Xi n ℂ} :
    h.characterClass = ξ ↔ ∀ (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1),
      ρ.character (diagSL t ht) = Xi.eval t ht ξ :=
  ⟨fun hξ t ht => by rw [← hξ, eval_characterClass],
    fun hξ => Xi.ext_eval fun t ht => by rw [eval_characterClass, hξ t ht]⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Two rational representations of `SL n ℂ` have the same character class exactly when their
characters agree on the diagonal matrices of determinant one. -/
theorem characterClass_eq_characterClass_iff
    {ρ' : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) V} (h : IsRationalSLRep ρ)
    (h' : IsRationalSLRep ρ') :
    h.characterClass = h'.characterClass ↔ ∀ (t : Fin n → ℂˣ) (ht : ∏ i, t i = 1),
      ρ.character (diagSL t ht) = ρ'.character (diagSL t ht) := by
  simp only [characterClass_eq_iff, eval_characterClass]

/-- Equivalent rational representations of `SL n ℂ` have the same character class. -/
theorem _root_.Representation.Equiv.characterClass_eq
    {ρ' : Representation ℂ (SpecialLinearGroup (Fin n) ℂ) V} (e : ρ.Equiv ρ')
    (h : IsRationalSLRep ρ) (h' : IsRationalSLRep ρ') : h.characterClass = h'.characterClass :=
  (characterClass_eq_characterClass_iff h h').mpr fun _ _ => congrFun (Representation.char_iso e) _

/-- **The character class of a restriction from `GL n ℂ`.** If `ρ` is equivalent to the restriction
of a representation `σ` of `GL n ℂ` whose character at the diagonal matrices of determinant one is
given by the symmetric polynomial `f`, then the character class of `ρ` is the class of `f`. -/
theorem characterClass_eq_mk_of_equiv_comp_toGL (h : IsRationalSLRep ρ)
    {σ : Representation ℂ (GL (Fin n) ℂ) V} (e : ρ.Equiv (σ.comp SpecialLinearGroup.toGL))
    {f : symmetricSubalgebra (Fin n) ℂ}
    (hf : ∀ t : Fin n → ℂˣ, ∏ i, t i = 1 → σ.character (GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i => (t i : ℂ)) f.val) :
    h.characterClass = Ideal.Quotient.mk _ f := by
  refine h.characterClass_eq_iff.mpr fun t ht => ?_
  rw [Xi.eval_mk, ← hf t ht, ← toGL_diagSL t ht, Representation.char_iso e,
    Representation.character_comp, Function.comp_apply]

/-- **The character class of a Schur functor** `𝕊^μ(ℂⁿ)`, restricted to `SL n ℂ`, is the class of
the Schur polynomial `s_μ`. When `μ` has more than `n` rows, both vanish. -/
theorem characterClass_schurFunctor (n : ℕ) (μ : YoungDiagram) :
    characterClass (ρ := (schurFunctor n μ).ρ.comp SpecialLinearGroup.toGL)
        (isPolynomialRep_weylRepOfShape n μ).isRationalRep.comp_toGL =
      Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n ℂ μ) :=
  characterClass_eq_mk_of_equiv_comp_toGL _ (.refl _) fun t _ => by
    rw [coe_symmetricDiagramSchurPoly, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- The character class of the Weyl module of shape `μ`, as a representation of `SL n ℂ`, is the
class of the Schur polynomial `s_μ`. -/
@[simp]
theorem characterClass_weylSLRepOfShape (n : ℕ) (μ : YoungDiagram) :
    characterClass (W := ↥(weylModuleOfShape ℂ n μ).toSubmodule)
        (isRationalSLRep_weylSLRepOfShape n μ) =
      Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n ℂ μ) := by
  refine (characterClass_eq_iff _).mpr fun t ht => ?_
  rw [char_weylSLRepOfShape, toGL_diagSL, Xi.eval_mk, coe_symmetricDiagramSchurPoly,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

end IsRationalSLRep

end TauCeti
