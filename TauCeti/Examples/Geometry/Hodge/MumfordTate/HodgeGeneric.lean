/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.MumfordTate.Elliptic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Hodge generic and non-generic elliptic curves

For `τ` in the upper half plane, `H¹(E_τ)` denotes the weight-one Hodge structure of the elliptic
curve `E_τ = ℂ / (ℤ + ℤ τ)`, with its principal polarization `TauCeti.HodgeGenericExamples.P`.

* For `τ = i` it is not Hodge generic: `E_i` has complex multiplication.
* For `τ` transcendental it is Hodge generic.
* The product `E_τ × E_τ'` with the product polarization is never Hodge generic, in particular for
  `τ = τ' = i`.
-/

public section

namespace TauCeti.HodgeGenericExamples

open Hodge Hodge.StandardWeightOne SiegelUpperHalfSpace AlmostComplexStructure
open scoped UpperHalfPlane

/-- The rational form of the lattice `ℤ²`. -/
abbrev hℚ : IsBaseChange ℚ (latticeToRational (Fin 1)) := isBaseChange_latticeToRational (Fin 1)

/-- The complexification of the lattice `ℤ²`. -/
abbrev hℂ : IsBaseChange ℂ (latticeToComplex (Fin 1)) := isBaseChange_latticeToComplex (Fin 1)

/-- The rational form of the dual lattice, the rational form of `H¹`. -/
abbrev h'ℚ : IsBaseChange ℚ (rationalDualLatticeMap hℚ) := isBaseChange_rationalDualLatticeMap hℚ

/-- The weight-one Hodge structure `H¹(E_τ)`. -/
noncomputable abbrev H (τ : ℍ) : HodgeStructure (isBaseChange_dualLatticeMap hℂ) 1 :=
  RiemannForm.cohomological (almostComplexStructure (siegelUpperHalfSpaceOneEquiv τ)) hℂ

/-- The principal polarization of `H¹(E_τ)`. -/
noncomputable abbrev P (τ : ℍ) : Polarization (isBaseChange_dualLatticeMap hℂ) (H τ) :=
  haveI := isPerfPair_neg_riemannForm (Fin 1)
  (isRiemannForm (siegelUpperHalfSpaceOneEquiv τ)).cohomologicalPolarization hℂ
    (LinearMap.BilinForm.one_smul_mem_range_of_isPerfPair _) one_pos

/-- **`H¹(E_i)` is not Hodge generic**: `i² + 1 = 0`. -/
theorem not_isHodgeGeneric_I : ¬ (P UpperHalfPlane.I).IsHodgeGeneric h'ℚ := by
  rw [isHodgeGeneric_cohomological_siegelUpperHalfSpaceOneEquiv_iff]
  intro h
  exact one_ne_zero (h 1 0 1 (by simp)).1

/-- **`H¹(E_τ)` is Hodge generic for transcendental `τ`.** -/
theorem isHodgeGeneric_of_transcendental {τ : ℍ} (hτ : Transcendental ℚ (τ : ℂ)) :
    (P τ).IsHodgeGeneric h'ℚ := by
  rw [isHodgeGeneric_cohomological_siegelUpperHalfSpaceOneEquiv_iff]
  intro c e f hrel
  have h := transcendental_iff.mp hτ
    (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X + Polynomial.C f)
    (by simpa using hrel)
  exact ⟨by simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h,
    by simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h,
    by simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h⟩

/-- **`H¹(E_τ × E_τ')` with the product polarization is not Hodge generic**: its Mumford–Tate group
is a proper subgroup of the group of symplectic similitudes `GSp₄`. -/
theorem not_isHodgeGeneric_prod (τ τ' : ℍ) :
    ¬ ((P τ).prod (P τ')).IsHodgeGeneric
      (IsBaseChange.prodMap (rationalDualLatticeMap hℚ) (rationalDualLatticeMap hℚ) h'ℚ h'ℚ) :=
  Polarization.not_isHodgeGeneric_prod odd_one (P τ) (P τ') h'ℚ h'ℚ

/-- **`H¹(E_i × E_i)` with the product polarization is not Hodge generic.** -/
theorem not_isHodgeGeneric_prod_I :
    ¬ ((P UpperHalfPlane.I).prod (P UpperHalfPlane.I)).IsHodgeGeneric
      (IsBaseChange.prodMap (rationalDualLatticeMap hℚ) (rationalDualLatticeMap hℚ) h'ℚ h'ℚ) :=
  not_isHodgeGeneric_prod _ _

end TauCeti.HodgeGenericExamples
