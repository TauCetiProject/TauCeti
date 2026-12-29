/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Pseudocharacter
import TauCeti.RingTheory.PolynomialLaw.Determinant.Pseudocharacter
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Examples: excursion characters and trace functions of the general linear group

* For the trivial group there is one excursion character with values in a given algebra over a
  `ℚ`-algebra, and its trace function has the value `d` at `1`.
* The unipotent and the trivial homomorphism from `ℤ` to `GL_2` have the same trace function and
  the same determinant, although they are not conjugate.
* In characteristic `2` the zero map is a pseudocharacter of dimension `0` and of dimension `2`, so
  a trace function does not determine the dimension.
* In dimension `0` the only pseudocharacter is zero, and its determinant is constant with value `1`.
-/

open TauCeti TauCeti.GeneralLinear TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra MonoidAlgebra
open CategoryTheory
open scoped MatrixGroups

universe u

variable {k : Type u} [CommRing k]

section TrivialGroup

variable {Γ : Type*} [Group Γ] [Subsingleton Γ] {d : ℕ} {B : Type*} [CommRing B] [Algebra k B]
  (χ χ' : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{u} k ⥤ _) (fun _ ↦ (1 : Unit →* MulAut _)) (map_one_apply _) (1 : Γ →* Unit)
    →ₐ[k] B)

-- The trace function has the value `d` at `1`, for each group.
omit [Subsingleton Γ] in
example : excursionTrace χ 1 = d := (isPseudocharacter_excursionTrace χ).map_one

-- For the trivial group there is only one excursion character.
example [Algebra ℚ k] : χ = χ' := by
  refine excursionTrace_injective ((basis Γ B).ext fun γ ↦ ?_)
  rw [basis_apply, Subsingleton.elim γ 1, ← one_def,
    (isPseudocharacter_excursionTrace χ).map_one, (isPseudocharacter_excursionTrace χ').map_one]

end TrivialGroup

-- The unipotent and the trivial homomorphism have the same trace function and determinant.
example {L : Type u} [Field L] [Algebra k L] [Algebra ℚ k] :
    let υ := zpowersHom (GL (Fin 2) L) (Matrix.GeneralLinearGroup.upperRightHom 1)
    let χ (ρ : Multiplicative ℤ →* GL (Fin 2) L) := evalInvariantWord k (1 : _ →* Unit) ρ
    excursionTrace (χ υ) = excursionTrace (χ 1) ∧
      excursionDeterminantEquiv (χ υ) = excursionDeterminantEquiv (χ 1) := by
  intro υ χ
  have h : excursionTrace (χ υ) = excursionTrace (χ 1) := by
    rw [excursionTrace_evalInvariantWord, excursionTrace_evalInvariantWord]
    ext γ
    simp only [υ, LinearMap.comp_apply, lsingle_apply, AlgHom.toLinearMap_apply, lift_single,
      MonoidHom.comp_apply, zpowersHom_apply, ← AddChar.map_zsmul_eq_zpow]
    simp [Matrix.trace_fin_two, one_add_one_eq_two]
  exact ⟨h, congrArg _ (excursionTrace_injective h)⟩

-- In characteristic two the trivial representations of dimensions `0` and `2` have trace zero.
example {L Γ : Type*} [Field L] [CharP L 2] [Group Γ] :
    IsPseudocharacter (0 : L[Γ] →ₗ[L] L) 0 ∧ IsPseudocharacter (0 : L[Γ] →ₗ[L] L) 2 := by
  have h (n : ℕ) (hn : (n : L) = 0) : IsPseudocharacter (0 : L[Γ] →ₗ[L] L) n := by
    have := (Matrix.isPseudocharacter_traceLinearMap (Fin n) L).comp
      (lift L (Matrix (Fin n) (Fin n) L) Γ 1)
    rw [Fintype.card_fin] at this
    convert this using 1
    ext γ
    simp [hn]
  exact ⟨h 0 (by simp), h 2 (by simpa using CharTwo.two_eq_zero)⟩

-- In dimension zero the only pseudocharacter is zero, and its determinant has the value `1`.
example {A R : Type*} [CommRing A] [Semiring R] [Algebra A R] {T : R →ₗ[A] A}
    (hT : IsPseudocharacter T 0) (x : R) :
    T x = 0 ∧ hT.toDeterminant (by simp) x = 1 := by
  refine ⟨?_, by simp⟩
  simpa [cycleSum_def, cycleTerm_one, Subsingleton.elim default (1 : Equiv.Perm (Fin 1))] using
    hT.cycleSum_eq_zero fun _ ↦ x
