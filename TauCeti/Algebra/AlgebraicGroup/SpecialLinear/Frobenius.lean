/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange

/-!
# The Frobenius endomorphism of `SLₙ`

Let `R` be a commutative ring of prime characteristic `p`. The Frobenius endomorphism of the group
scheme `SLₙ` over `R` raises every matrix entry to its `p`-th power. On the coordinate Hopf algebra
it is the `R`-linear bialgebra endomorphism with `x_{ij} ↦ x_{ij}ᵖ`. It is the base change of the
`p`-power map on the coordinate Hopf algebra over `ZMod p`. For `R = ZMod p` it is the `p`-power map
of `O(SLₙ)`. In general it is not, since the `p`-power map of `O(SLₙ)` is `R`-linear only if
`r ^ p = r` for all `r` in `R`.

## Main definitions

* `TauCeti.SpecialLinear.frobeniusBialgHom`: the Frobenius endomorphism, on coordinates.
* `TauCeti.SpecialLinear.frobeniusTwist`: the restriction of representations along the Frobenius
  endomorphism.

## Main results

* `TauCeti.SpecialLinear.frobeniusBialgHom_coefficientMatrix`: it raises the matrix coefficients of
  the standard representation to their `p`-th powers.
* `TauCeti.SpecialLinear.coe_pointsMulEquiv_comp_frobeniusBialgHom`: on points it raises every
  matrix entry to its `p`-th power.
* `TauCeti.SpecialLinear.frobeniusBialgHom_pow_coefficientMatrix`: the `r`-th power of the Frobenius
  endomorphism raises the matrix coefficients of the standard representation to their `p ^ r`-th
  powers.
* `TauCeti.SpecialLinear.semiInvariants_frobeniusTwist`: a point fixes a vector of the twist exactly
  when its image under the Frobenius endomorphism fixes the vector.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.9.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v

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
@[simp↓]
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

-- These lemmas are `simp↓` because `simp` would otherwise first unfold `coordinateMap` and the
-- coefficient matrix in the argument.
attribute [local instance] standardComodule in
/-- The Frobenius endomorphism raises the matrix coefficients of the standard representation to
their `p`-th powers. -/
@[simp↓]
theorem frobeniusBialgHom_coefficientMatrix (i j : Fin n) :
    frobeniusBialgHom R p n
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j ^
        p := by
  rw [coefficientMatrix_basisFun, Matrix.map_apply, frobeniusBialgHom_genericMatrix]

attribute [local instance] standardComodule in
/-- The `r`-th power of the Frobenius endomorphism raises the matrix coefficients of the standard
representation to their `p ^ r`-th powers. -/
@[simp↓]
theorem frobeniusBialgHom_pow_coefficientMatrix (r : ℕ) (i j : Fin n) :
    (frobeniusBialgHom R p n ^ r)
        (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j ^
        p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, BialgHom.mul_apply, frobeniusBialgHom_coefficientMatrix, map_pow, ih, ← pow_mul,
      ← pow_succ]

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

/-- **The Frobenius twist** of the representations of `SLₙ` over a ring of prime characteristic `p`:
the restriction along the Frobenius endomorphism. -/
noncomputable abbrev frobeniusTwist :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) ⥤
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  FGComoduleCat.corestrict (frobeniusBialgHom R p n).toCoalgHom

/-- A vector of the Frobenius twist of `M` is fixed by a point `g` of `SLₙ` exactly when, as a
vector of `M`, it is fixed by the image of `g` under the Frobenius endomorphism. -/
theorem semiInvariants_frobeniusTwist {A : Type v} [CommRing A] [Algebra R A]
    (g : coordinateHopfAlgebra R n →ₐ[R] A)
    (M : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) :
    g.toLinearMap.semiInvariants 1 ((frobeniusTwist R p n).obj M) =
      (g.comp (frobeniusBialgHom R p n).toAlgHom).toLinearMap.semiInvariants 1 M :=
  -- The Frobenius twist is the same module with the coaction `Comodule.Corestrict`, by definition
  -- of `FGComoduleCat.corestrict`.
  LinearMap.semiInvariants_corestrict_eq_comp (frobeniusBialgHom R p n).toCoalgHom g.toLinearMap 1 M

end TauCeti.SpecialLinear
