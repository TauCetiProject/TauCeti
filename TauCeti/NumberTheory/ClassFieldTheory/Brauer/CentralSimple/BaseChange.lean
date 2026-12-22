/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BaseChange.Naturality
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic

/-!
# Scalar extension of central simple algebras is restriction of Brauer classes

Let `L/K` be a finite extension embedded in a separable closure of `K` by `σ`. On the Brauer group
of central simple algebras, `TauCeti.BrauerGroup.baseChange K L` sends the class of `A` to the class
of `L ⊗[K] A`. On the cohomological Brauer group `Br K = H²(G_K, (Kˢ)ˣ)` of class field theory,
`TauCeti.ClassFieldTheory.brRes K L σ` restricts a class to `G_L`. This file proves that the
identification `TauCeti.ClassFieldTheory.brauerGroupEquivBr` intertwines the two
(`brauerGroupEquivBr_baseChange`). It is the form of `TauCeti.brauerCohomologyEquiv_baseChange`
read in `Br`, where corestriction `brCor` and the local invariants of class field theory live.

## Main results

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange`: scalar extension of central simple
  algebras corresponds to restriction of cohomological Brauer classes.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

universe u

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Scalar extension is restriction**: under `brauerGroupEquivBr`, the class of `L ⊗[K] A` is
the restriction to `G_L` of the class of `A`, for a finite extension `L/K` embedded in `Kˢ` by
`σ`. -/
theorem brauerGroupEquivBr_baseChange (σ : L →ₐ[K] SeparableClosure K)
    (x : BrauerGroup K) :
    brauerGroupEquivBr L (Additive.ofMul (BrauerGroup.baseChange K L x)) =
      brRes K L σ (brauerGroupEquivBr K (Additive.ofMul x)) := by
  -- Move the square `brauerCohomologyEquiv_baseChange` from Mathlib's continuous cohomology to
  -- the explicit model of `H²`, where `brauerGroupEquivBr` and `brRes` are both defined.
  let φ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K :=
    (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
      (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
  have h := brauerCohomologyEquiv_baseChange σ x
  rw [galoisResUnits_def, brauerCohomologyEquiv_apply, brauerCohomologyEquiv_apply] at h
  replace h := h.trans
    (ContCohomology.explicitH2AddEquivContinuousCohomology_map (AbsoluteGaloisGroup K)
      (UnitsCoeff K) (AbsoluteGaloisGroup L) (UnitsCoeff L) φ (unitsCoeffMap K L σ)
      (unitsCoeffMap_smul K L σ) _)
  rw [brauerGroupEquivBr_apply, brauerGroupEquivBr_apply, brRes_eq_explicitMap2,
    AddEquiv.symm_apply_apply,
    (ContCohomology.explicitH2AddEquivContinuousCohomology _ _).injective h]

/-- A finite separable extension splits a central simple algebra exactly when its
cohomological Brauer class vanishes after base change. -/
theorem brBaseChange_brauerGroupEquivBr_mk_eq_zero_iff [Algebra.IsSeparable K L]
    (A : CSA.{u, u} K) :
    brBaseChange K L (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk A))) = 0 ↔
      Algebra.IsSplittingField K A L := by
  rw [brBaseChange_eq_brRes K L IsSepClosed.lift, ← brauerGroupEquivBr_baseChange,
    map_eq_zero_iff _ (brauerGroupEquivBr L).injective, ofMul_eq_zero]
  exact BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField K L

end TauCeti.ClassFieldTheory
