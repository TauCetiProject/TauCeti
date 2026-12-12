/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.OfGL

/-!
# Twisting a matrix representation by a character

Let `ρ : G →* GL n R` be a matrix representation over a commutative ring `R` and `χ : G →* Rˣ` a
character. The *twist* of `ρ` by `χ` is the matrix representation `g ↦ χ(g) ρ(g)`, the product of
`ρ g` with the scalar matrix of `χ g`. Scalar matrices are central, so this is again a
homomorphism. On the standard module `n → R` it is the twist `Representation.charTwist χ` of the
representation `Representation.ofGL ρ` (`Representation.ofGL_charTwist`), the tensor product of
`ρ` with the line on which `G` acts through `χ`.

Twisting is an action of the character group: twisting by `1` changes nothing, and twisting by
`ψ` and then by `χ` is twisting by `χ * ψ`. It commutes with conjugation by a fixed matrix and
with change of coefficients along a ring homomorphism, and it multiplies traces by `χ` and
determinants by `χ ^ card n`. Twisting the representations of Galois groups that occur in
deformation theory by characters identifies the framed lifting and deformation functors (with
fixed determinant) of `ρbar` and of its twists (`TauCeti.RingTheory.Deformation.Twist`).

## Main definitions

* `MonoidHom.charTwist χ ρ`: the twist `g ↦ χ(g) ρ(g)` of a matrix representation `ρ` by a
  character `χ`.

## Main results

* `MonoidHom.coe_charTwist_apply`: the matrix of `χ.charTwist ρ g` is `χ g • ρ g`.
* `MonoidHom.charTwist_one` and `MonoidHom.charTwist_charTwist`: twisting is an action of the
  character group; in particular twisting by `χ⁻¹` undoes twisting by `χ`
  (`MonoidHom.charTwist_inv_charTwist`, `MonoidHom.charTwist_inv_of_charTwist_eq`).
* `MonoidHom.det_charTwist_apply`: twisting multiplies the determinant by `χ ^ card n`.
* `MonoidHom.trace_charTwist_apply`: twisting multiplies the trace by `χ`.
* `MonoidHom.map_charTwist_apply`: twisting commutes with change of coefficients.
* `MonoidHom.conj_charTwist_apply`: twisting commutes with conjugation.
* `Representation.ofGL_charTwist`: the matrix twist is the twist of the representation on the
  standard module.
-/

public section

open Matrix

namespace MonoidHom

variable {G : Type*} [Monoid G] {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The *twist* `g ↦ χ(g) ρ(g)` of a matrix representation `ρ : G →* GL n R` by a character
`χ : G →* Rˣ`: the pair `(χ, ρ)` followed by the product of the commuting homomorphisms
`GeneralLinearGroup.scalar n` and the identity of `GL n R`. -/
def charTwist (χ : G →* Rˣ) (ρ : G →* GL n R) : G →* GL n R :=
  ((GeneralLinearGroup.scalar n).noncommCoprod (MonoidHom.id _)
    GeneralLinearGroup.scalar_commute).comp (χ.prod ρ)

variable (χ ψ : G →* Rˣ) (ρ : G →* GL n R)

theorem charTwist_apply (g : G) :
    χ.charTwist ρ g = GeneralLinearGroup.scalar n (χ g) * ρ g :=
  (rfl)

theorem coe_charTwist : ⇑(χ.charTwist ρ) = ⇑(GeneralLinearGroup.scalar n) ∘ ⇑χ * ⇑ρ :=
  funext (charTwist_apply χ ρ)

/-- The matrix of the twist `χ.charTwist ρ` at `g` is `χ g • ρ g`. -/
@[simp]
theorem coe_charTwist_apply (g : G) :
    ((χ.charTwist ρ g : GL n R) : Matrix n n R) = (χ g : R) • (ρ g : Matrix n n R) := by
  rw [charTwist_apply, Units.val_mul, GeneralLinearGroup.coe_scalar, smul_eq_diagonal_mul,
    scalar_apply]

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem charTwist_one : (1 : G →* Rˣ).charTwist ρ = ρ :=
  ext fun g ↦ by simp [charTwist_apply]

/-- Twisting by `ψ` and then by `χ` is twisting by `χ * ψ`. -/
@[simp]
theorem charTwist_charTwist : χ.charTwist (ψ.charTwist ρ) = (χ * ψ).charTwist ρ :=
  ext fun g ↦ by simp [charTwist_apply, mul_assoc]

/-- Twisting by `χ⁻¹` undoes twisting by `χ`. -/
theorem charTwist_inv_charTwist : χ⁻¹.charTwist (χ.charTwist ρ) = ρ :=
  ext fun g ↦ by simp [charTwist_apply]

/-- Twisting by `χ` undoes twisting by `χ⁻¹`. -/
theorem charTwist_charTwist_inv : χ.charTwist (χ⁻¹.charTwist ρ) = ρ :=
  ext fun g ↦ by simp [charTwist_apply]

/-- If twisting `ρ` by `χ` gives `ρ'`, then twisting `ρ'` by `χ⁻¹` gives back `ρ`. -/
theorem charTwist_inv_of_charTwist_eq {χ : G →* Rˣ} {ρ ρ' : G →* GL n R}
    (h : χ.charTwist ρ = ρ') : χ⁻¹.charTwist ρ' = ρ :=
  h ▸ charTwist_inv_charTwist χ ρ

/-- Twisting by `χ` multiplies the determinant by `χ ^ card n`. -/
@[simp]
theorem det_charTwist_apply (g : G) :
    GeneralLinearGroup.det (χ.charTwist ρ g) =
      χ g ^ Fintype.card n * GeneralLinearGroup.det (ρ g) := by
  rw [charTwist_apply, map_mul, GeneralLinearGroup.det_scalar]

/-- Twisting by `χ` multiplies the trace by `χ`. -/
theorem trace_charTwist_apply (g : G) :
    ((χ.charTwist ρ g : GL n R) : Matrix n n R).trace = χ g * (ρ g : Matrix n n R).trace := by
  rw [coe_charTwist_apply, trace_smul, smul_eq_mul]

/-- Twisting commutes with change of coefficients along a ring homomorphism. -/
@[simp]
theorem map_charTwist_apply {S : Type*} [CommRing S] (f : R →+* S) (g : G) :
    GeneralLinearGroup.map f (χ.charTwist ρ g) =
      ((Units.map (f : R →* S)).comp χ).charTwist ((GeneralLinearGroup.map f).comp ρ) g := by
  simp [charTwist_apply, GeneralLinearGroup.map_scalar]

/-- Twisting commutes with conjugation by an invertible matrix. -/
theorem conj_charTwist_apply (U : GL n R) (g : G) :
    U * χ.charTwist ρ g * U⁻¹ = χ.charTwist ((MulAut.conj U).toMonoidHom.comp ρ) g := by
  simp only [charTwist_apply, coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply]
  rw [← mul_assoc U, ← GeneralLinearGroup.scalar_commute (χ g) U]
  simp only [mul_assoc]

end MonoidHom

namespace Representation

variable {G : Type*} [Monoid G] {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- On the standard module `n → R`, the matrix twist `χ.charTwist ρ` acts as the twist by `χ` of
the representation of `ρ`: `g` acts by `v ↦ χ g • ρ g v`. -/
theorem ofGL_charTwist (χ : G →* Rˣ) (ρ : G →* GL n R) :
    ofGL (χ.charTwist ρ) = charTwist χ (ofGL ρ) := by
  ext g v i
  simp [ofGL_apply]

end Representation
