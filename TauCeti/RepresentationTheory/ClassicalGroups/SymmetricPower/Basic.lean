/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
public import TauCeti.RepresentationTheory.SymmetricPower
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Symmetric powers of the standard representation

This file specializes symmetric powers of representations to the standard representation of the
general linear group over a commutative semiring. The resulting action applies a matrix to every
factor of a pure symmetric tensor.

The basis of `Sym[k]^d (Fin n → k)` is indexed by unordered `d`-tuples of standard basis vectors.
A diagonal matrix scales each basis tensor by the product of the corresponding diagonal entries.
Over a commutative ring, summing these products gives the character: the `d`th complete homogeneous
symmetric polynomial in the diagonal entries, dual to the elementary symmetric polynomial the
exterior power gives.

## Main definitions

* `TauCeti.symPowerRep` is the symmetric-power representation of `GL n k`.
* `TauCeti.symPowerFDRep` is its bundled finite-dimensional form.

## Main results

* `TauCeti.symPowerRep_scalar`: a scalar matrix `z` acts on the `d`th symmetric power by `z ^ d`.
* `TauCeti.char_symPowerRep_diagonal` identifies the character on diagonal matrices with a
  complete homogeneous symmetric polynomial.

## References

* The standard-representation specialization is adapted from the formal template in
  `TauCeti.RepresentationTheory.ClassicalGroups.Exterior.Power`.
-/

public section

open Matrix
open scoped TensorProduct

universe u

namespace TauCeti

variable (k : Type u) (n d : ℕ)

section CommSemiring

variable [CommSemiring k]

/-- The `d`th symmetric power of the standard representation of `GL n k`. -/
noncomputable abbrev symPowerRep :
    Representation k (GL (Fin n) k) (Sym[k]^d (Fin n → k)) :=
  (stdRep k n).symmetricPower d

variable {k n d} in
/-- A scalar matrix `z` acts on the `d`th symmetric power of the standard representation by
`z ^ d`. -/
theorem symPowerRep_scalar (z : kˣ) (x : Sym[k]^d(Fin n → k)) :
    symPowerRep k n d (GeneralLinearGroup.scalar (Fin n) z) x = (z : k) ^ d • x := by
  have h : symPowerRep k n d (GeneralLinearGroup.scalar (Fin n) z) =
      (z : k) ^ d • LinearMap.id := by
    ext m
    rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := fun _ ↦ (z : k))
      fun i ↦ by simp]
    simp
  rw [h, LinearMap.smul_apply, LinearMap.id_apply]

end CommSemiring

section CommRing

variable [CommRing k]

/-- The symmetric power of the standard representation, bundled as an object of `FDRep`. -/
noncomputable abbrev symPowerFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (symPowerRep k n d)

/-- The character of the `d`th symmetric power on a diagonal matrix is the `d`th complete
homogeneous symmetric polynomial in its diagonal entries. -/
@[simp]
theorem char_symPowerRep_diagonal (t : Fin n → kˣ) : (symPowerRep k n d).character
    (GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i => (t i : k)) (MvPolynomial.hsymm (Fin n) k d) := by
  rw [Representation.character, Representation.symmetricPower_apply, eval_hsymm]
  exact (Pi.basisFun k (Fin n)).trace_map_symmetricPower_of_apply _ _ d
    (stdRep_diagGL_apply_basisFun t)

end CommRing

section Field

variable [Field k]

/-- The character of the bundled `d`th symmetric power on a diagonal matrix is the `d`th complete
homogeneous symmetric polynomial in its diagonal entries. -/
@[simp]
theorem char_symPowerFDRep_diagonal (t : Fin n → kˣ) : (symPowerFDRep k n d).character
    (GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i => (t i : k)) (MvPolynomial.hsymm (Fin n) k d) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using
    char_symPowerRep_diagonal k n d t

end Field

end TauCeti
