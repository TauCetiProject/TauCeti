/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel

/-!
# Quotients of the naive full level problem

Let `N ≠ 0`. The group `GL₂(ℤ/Nℤ)` acts on the naive moduli problem `[Γ(N)]` over `Ell/B` by change
of basis, on the right, and the action is free
(`TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaNaiveAction`): a basis of the
`N`-torsion over a nonempty base is fixed only by the identity matrix. Since `[Γ(N)]` is affine
over `Ell/B`, every subgroup `H` of `GL₂(ℤ/Nℤ)` has a Katz–Mazur quotient `[Γ(N)]/H`. It is étale
over `Ell/B`, and finite and surjective over `Ell/B` when `N` is invertible on `B`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotient B H`: the moduli problem
  `[Γ(N)]/H` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientRelRepData H`: its representing
  schemes, the quotients of those of `[Γ(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveKatzMazurQuotientData H`: it is the
  Katz–Mazur quotient of `[Γ(N)]` by `H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveQuotientRelRepData`:
  `[Γ(N)]/H` is étale over `Ell/B`, and finite and surjective when `N` is invertible on `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Theorem 3.7.1 and §7.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- **`GL₂(ℤ/Nℤ)` acts freely on naive full level-`N` structures**, by change of basis. -/
theorem actsFreely_gammaNaiveAction : ActsFreely (gammaNaiveAction B N) :=
  actsFreely_iff.mpr fun _ _ _ _ ↦ eq_one_of_gammaNaiveAction_hom_app_eq_self

variable [NeZero N] (H : Subgroup (GL (Fin 2) (ZMod N)))

variable (B) in
/-- The moduli problem `[Γ(N)]/H` over `Ell/B`, for a subgroup `H` of `GL₂(ℤ/Nℤ)` acting on naive
full level-`N` structures by change of basis. As the action of `GL₂(ℤ/Nℤ)` is on the right, `H`
enters through its opposite group `H.op`. -/
@[expose]
noncomputable def gammaNaiveQuotient : ModuliProblem B :=
  haveI : Finite H.op := .of_equiv _ H.equivOp
  freeQuotient (B := B) hasProperty_isAffineHom_gammaNaiveRelRepData
    (actsFreely_gammaNaiveAction.comp H.op.subtype_injective)

/-- The moduli problem `[Γ(N)]/H` is relatively representable, by the quotients by `H` of the
schemes representing `[Γ(N)]`. -/
@[expose]
noncomputable def gammaNaiveQuotientRelRepData : (gammaNaiveQuotient B H).RelRepData :=
  haveI : Finite H.op := .of_equiv _ H.equivOp
  freeQuotientRelRepData _ _

/-- The moduli problem `[Γ(N)]/H` is the Katz–Mazur quotient of `[Γ(N)]` by `H`. -/
@[expose, simps! act relRep relRep']
noncomputable def gammaNaiveKatzMazurQuotientData :
    KatzMazurQuotientData (gammaNaive B N) (gammaNaiveQuotient B H) H.op :=
  haveI : Finite H.op := .of_equiv _ H.equivOp
  katzMazurQuotientDataOfFree _ _

/-- The moduli problem `[Γ(N)]/H` is finite over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_isFinite_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @IsFinite :=
  have : Finite H.op := .of_equiv _ H.equivOp
  hasProperty_isFinite_freeQuotientRelRepData _ _ (hasProperty_isFinite_gammaNaiveRelRepData hN)

/-- The moduli problem `[Γ(N)]/H` is étale over `Ell/B`, over every base `B`. -/
theorem hasProperty_etale_gammaNaiveQuotientRelRepData :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Etale :=
  have : Finite H.op := .of_equiv _ H.equivOp
  hasProperty_etale_freeQuotientRelRepData _ _ hasProperty_etale_gammaNaiveRelRepData

/-- The moduli problem `[Γ(N)]/H` is surjective over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_surjective_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Surjective :=
  have : Finite H.op := .of_equiv _ H.equivOp
  hasProperty_surjective_freeQuotientRelRepData _ _
    (hasProperty_surjective_gammaNaiveRelRepData hN)

end TauCeti.AlgebraicGeometry.ModuliProblem
