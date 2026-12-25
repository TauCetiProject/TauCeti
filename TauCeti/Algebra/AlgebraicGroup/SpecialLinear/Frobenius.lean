/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange

/-!
# The Frobenius endomorphism of `SLₙ`

Let `R` be a commutative ring of prime characteristic `p`. The Frobenius endomorphism of the group
scheme `SLₙ` over `R` raises every matrix entry to its `p`-th power. On the coordinate Hopf algebra
it is the `R`-linear bialgebra endomorphism with `x_{ij} ↦ x_{ij}ᵖ`. It is the base change of the
`p`-power map on the coordinate Hopf algebra over `ZMod p`, and it is not the `p`-power map of
`O(SLₙ)` over `R`, since that map is not `R`-linear.

## Main definitions

* `TauCeti.SpecialLinear.frobeniusBialgHom`: the Frobenius endomorphism, on coordinates.

## Main results

* `TauCeti.SpecialLinear.frobeniusBialgHom_coefficientMatrix`: it raises the matrix coefficients of
  the standard representation to their `p`-th powers.
* `TauCeti.SpecialLinear.coe_pointsMulEquiv_comp_frobeniusBialgHom`: on points it raises every
  matrix entry to its `p`-th power.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.9.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ)

/-- **The Frobenius endomorphism of `SLₙ`** over a ring of prime characteristic `p`, on
coordinates: the bialgebra endomorphism which raises the entries of the generic matrix to their
`p`-th powers. -/
noncomputable def frobeniusBialgHom : coordinateHopfAlgebra R n →ₐc[R] coordinateHopfAlgebra R n :=
  let _ := ZMod.algebra R p
  let e := coordinateHopfAlgebraBaseChangeIso (ZMod p) R n
  (e.hom.hom.comp
    (FiniteField.geometricFrobeniusBialgHom (ZMod p) R (coordinateHopfAlgebra (ZMod p) n))).comp
      e.inv.hom

/-- The Frobenius endomorphism raises the entries of the generic matrix to their `p`-th powers. -/
@[simp]
theorem frobeniusBialgHom_genericMatrix (i j : Fin n) :
    frobeniusBialgHom R p n ((coordinateMap R n).hom (GeneralLinear.genericMatrix R n i j)) =
      (coordinateMap R n).hom (GeneralLinear.genericMatrix R n i j) ^ p := by
  let _ := ZMod.algebra R p
  have h := coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix (ZMod p) R n i j
  rw [Matrix.map_apply, Matrix.map_apply] at h
  have hinv : (coordinateHopfAlgebraBaseChangeIso (ZMod p) R n).inv.hom
      ((coordinateMap R n).hom (GeneralLinear.genericMatrix R n i j)) =
        1 ⊗ₜ (coordinateMap (ZMod p) n).hom (GeneralLinear.genericMatrix (ZMod p) n i j) := by
    rw [← h]
    exact Iso.hom_inv_id_apply (coordinateHopfAlgebraBaseChangeIso (ZMod p) R n) _
  rw [frobeniusBialgHom, BialgHom.comp_apply, BialgHom.comp_apply, hinv,
    FiniteField.geometricFrobeniusBialgHom_tmul, ZMod.card, ← h,
    ← map_pow (coordinateHopfAlgebraBaseChangeIso (ZMod p) R n).hom.hom,
    Algebra.TensorProduct.tmul_pow, one_pow]

attribute [local instance] standardComodule in
/-- The Frobenius endomorphism raises the matrix coefficients of the standard representation to
their `p`-th powers. -/
@[simp]
theorem frobeniusBialgHom_coefficientMatrix (i j : Fin n) :
    frobeniusBialgHom R p n
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j ^
        p := by
  rw [coefficientMatrix_basisFun, Matrix.map_apply, frobeniusBialgHom_genericMatrix]

/-- **The Frobenius endomorphism on points**: it raises every entry of the matrix of a point of
`SLₙ` to its `p`-th power. -/
@[simp]
theorem coe_pointsMulEquiv_comp_frobeniusBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (i j : Fin n) :
    (pointsMulEquiv (R := R) (A := A) n
        (toConv (g.ofConv.comp (frobeniusBialgHom R p n).toAlgHom)) :
          Matrix (Fin n) (Fin n) A) i j =
      (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) i j ^ p := by
  let _ := standardComodule R n
  rw [← ofConv_coefficientMatrix, ← ofConv_coefficientMatrix, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, frobeniusBialgHom_coefficientMatrix, map_pow]

end TauCeti.SpecialLinear
