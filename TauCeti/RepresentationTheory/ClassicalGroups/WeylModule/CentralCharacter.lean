/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CapelliInvariant.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.HighestWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential

/-!
# The central characters of the rational Weyl modules

The rational Weyl module `V_λ` of `GL n ℂ` is an irreducible module over `U(𝔤𝔩ₙ)` through the
differential of its action, so the centre of `U(𝔤𝔩ₙ)` acts on it by scalars. This file computes
these scalars for the two families of central elements defined by explicit formulas in the matrix
units: the Gelfand invariants `trace (𝔼 ^ r)` and the Capelli invariants, the coefficients of the
column-ordered determinant. In both cases the scalar is the one by which the element acts on a
highest weight vector of weight `λ`.

## Main results

* `TauCeti.lift_differential_rationalWeylRep_gelfandInvariant_apply`: the Gelfand invariant of
  degree `r` acts on `V_λ` by `TauCeti.gelfandEigenvalue λ r`.
* `TauCeti.lift_differential_rationalWeylRep_capelliInvariant_apply`: the Capelli invariant of
  degree `r` acts on `V_λ` by `TauCeti.capelliEigenvalue λ r`, the elementary symmetric polynomial
  `e_r(λ₀, λ₁ - 1, …, λₙ₋₁ - (n - 1))`.

## References

* A. Molev, *Gelfand-Tsetlin bases for classical Lie algebras*, in Handbook of Algebra, Vol. 4
  (2006), 109–170, §2.
* A. Molev, *Yangians and Classical Lie Algebras* (2007), Chapter 7.
-/

public section

open Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : ℕ} (l : DominantWeight n)

/-- **The Gelfand invariants on a rational Weyl module.** The Gelfand invariant
`Cᵣ = trace (𝔼 ^ r)` of `U(𝔤𝔩ₙ)` acts on the rational Weyl module `V_λ`, through the differential
of its action, by the scalar `gelfandEigenvalue λ r`. -/
theorem lift_differential_rationalWeylRep_gelfandInvariant_apply (r : ℕ)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (gelfandInvariant ℂ (Fin n) r) v =
      gelfandEigenvalue (fun i ↦ ((l : Fin n → ℤ) i : ℂ)) r • v := by
  let V := (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
  let _ : AddCommGroup V := inferInstance
  let _ := LieRingModule.compLieHom V (isRationalRep_rationalWeylRep n l).differential
  let _ := LieModule.compLieHom V (isRationalRep_rationalWeylRep n l).differential
  exact lift_differential_rationalWeylRep_apply_of_isGlHighestWeightVector l
    (gelfandInvariant_mem_center ℂ (Fin n) r)
    (fun _ hw ↦ gelfandInvariant_smul_of_isGlHighestWeightVector (M := V) hw r) v

/-- **The Capelli invariants on a rational Weyl module.** The Capelli invariant `C_r` of `U(𝔤𝔩ₙ)`
acts on the rational Weyl module `V_λ`, through the differential of its action, by the scalar
`e_r(λ₀, λ₁ - 1, …, λₙ₋₁ - (n - 1))`. -/
theorem lift_differential_rationalWeylRep_capelliInvariant_apply (r : ℕ)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (capelliInvariant ℂ n r) v =
      capelliEigenvalue (fun i ↦ ((l : Fin n → ℤ) i : ℂ)) r • v := by
  let V := (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
  let _ : AddCommGroup V := inferInstance
  let _ := LieRingModule.compLieHom V (isRationalRep_rationalWeylRep n l).differential
  let _ := LieModule.compLieHom V (isRationalRep_rationalWeylRep n l).differential
  exact lift_differential_rationalWeylRep_apply_of_isGlHighestWeightVector l
    (capelliInvariant_mem_center ℂ n r)
    (fun _ hw ↦ capelliInvariant_smul_of_isGlHighestWeightVector (M := V) hw r) v

end TauCeti
