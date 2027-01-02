/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.SymmetricPower
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Tensor

/-!
# The representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through a ring homomorphism

For a ring homomorphism `φ : F →+* E`, this file defines the representation
`TauCeti.GL2.symPowerDetTwistRep φ k j` of `GL₂(F)` on `Symᵏ(E²)` obtained by applying `φ` to
matrices, acting by the symmetric-power representation, and twisting by `det^j`.

## Main definitions

* `TauCeti.GL2.symPowerDetTwistRep`: the representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through
  `φ`.

## Main results

* `TauCeti.GL2.symPowerDetTwistRep_apply`: its action on a vector is the symmetric-power action
  of `map φ g`, scaled by `det (map φ g) ^ j`.
* `TauCeti.GL2.symFinTwoBasis_mem_weightSpace_charTwist`: the `m`-th monomial basis vector
  has weight `(k - m, m)` shifted by `j`.
* `TauCeti.GL2.charTwist_diagGL_symFinTwoBasis`: the twisted diagonal action on a monomial
  basis vector scales by the shifted weight.
-/

public section

open scoped TensorProduct
open TauCeti Matrix Polynomial

namespace TauCeti.GL2

section CommRing

variable {F E : Type*} [CommRing F] [CommRing E]

/-- The representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through `φ`. -/
noncomputable def symPowerDetTwistRep (φ : F →+* E) (k : ℕ) (j : ℤ) :
    Representation E (GL (Fin 2) F) (Sym[E]^k(Fin 2 → E)) :=
  (Representation.charTwist
    ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
    (symPowerRep E 2 k)).comp (Matrix.GeneralLinearGroup.map φ)

/-- `symPowerDetTwistRep φ k j g v` is the symmetric-power action of `map φ g` on `v`, scaled by
`det (map φ g) ^ j`. -/
@[simp]
theorem symPowerDetTwistRep_apply (φ : F →+* E) (k : ℕ) (j : ℤ)
    (g : GL (Fin 2) F) (v : Sym[E]^k(Fin 2 → E)) :
    symPowerDetTwistRep φ k j g v =
      ((((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
          (Matrix.GeneralLinearGroup.map φ g) : Eˣ) : E) •
        symPowerRep E 2 k (Matrix.GeneralLinearGroup.map φ g) v := by
  rw [symPowerDetTwistRep, MonoidHom.comp_apply, Representation.charTwist_apply_apply]

/-- The `m`-th monomial basis vector of `Symᵏ(E²)` has weight `(k - m, m)` after twisting by
`det^j`. -/
theorem symFinTwoBasis_mem_weightSpace_charTwist (k : ℕ) (j : ℤ) (m : Fin (k + 1)) :
    symFinTwoBasis E k m ∈
      weightSpace (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k))
        ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] := by
  rw [weightSpace_charTwist_detPow]
  have hvec : (![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] : Fin 2 → ℤ) - (fun _ => j) =
      ![((k - (m : ℕ) : ℕ) : ℤ), (m : ℤ)] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  exact symFinTwoBasis_mem_weightSpace (K := E) k m

/-- The twisted diagonal action on a monomial basis vector scales by the shifted weight. -/
theorem charTwist_diagGL_symFinTwoBasis (k : ℕ) (j : ℤ) (u : Fin 2 → Eˣ)
    (m : Fin (k + 1)) :
    (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k)) (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m) =
      ((weightChar E ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] u : Eˣ) : E) •
        symFinTwoBasis E k m :=
  apply_of_mem_weightSpace (symFinTwoBasis_mem_weightSpace_charTwist (E := E) k j m) u

end CommRing

end TauCeti.GL2
