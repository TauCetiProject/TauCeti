/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ChartIdeal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Riemann–Roch spaces as intersections of chart ideals

This file proves that the Riemann–Roch space is cut out by the chart ideals of
`TauCeti.FieldTheory.FunctionField.Divisor.ChartIdeal`. If two affine models `R₁` and `R₂` of an
algebraic function field `F / k` have charts covering all places, then

`L(D) = (D_{R₁})⁻¹ ∩ (D_{R₂})⁻¹`

as `k`-subspaces of `F` (`TauCeti.riemannRochSpace_eq_inf_chartIdeal`). This is because a nonzero
function lies in `(D_R)⁻¹` exactly when its order at every place `P` of the chart of `R` is at least
`-D P` (`TauCeti.Divisor.mem_chartIdeal_inv_iff`). The membership condition is the multiplicative
one of `TauCeti.riemannRochSpace`, so `0` belongs to every side without a separate clause.

For the two charts of a function `x`, the functions regular wherever `x` is and the functions
regular at the poles of `x`, this is the two-chart description `L(D) = (D_fin)⁻¹ ∩ (D_∞)⁻¹`
(`TauCeti.riemannRochSpace_eq_inf_twoChartIdeal`). It is the starting point for computing
Riemann–Roch spaces with bases of the two lattices over `k[x]` and over the local ring at infinity.

## Main results

* `TauCeti.riemannRochSpace_eq_inf_chartIdeal`: `L(D)` is the intersection of the inverse chart
  ideals on two affine models whose charts cover the places.
* `TauCeti.riemannRochSpace_eq_inf_twoChartIdeal`: the same for the two charts of `x`.

## References

* F. Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*,
  J. Symbolic Comput. 33 (2002), Proposition 9.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti

open Divisor

universe u v w w'

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R₁ : Type w} {R₂ : Type w'} [CommRing R₁] [IsDedekindDomain R₁] [Algebra k R₁]
  [Algebra R₁ F] [IsScalarTower k R₁ F] [IsFractionRing R₁ F] [CommRing R₂] [IsDedekindDomain R₂]
  [Algebra k R₂] [Algebra R₂ F] [IsScalarTower k R₂ F] [IsFractionRing R₂ F]

/-- **The Riemann–Roch space is an intersection of chart ideals** (Hess, Proposition 9): if every
place is finite on one of the affine models `R₁` and `R₂`, then
`L(D) = (D_{R₁})⁻¹ ∩ (D_{R₂})⁻¹` as `k`-subspaces of `F`. -/
theorem riemannRochSpace_eq_inf_chartIdeal
    (hcover : ∀ P : Place k F, (∀ r : R₁, algebraMap R₁ F r ∈ P.integers) ∨
      ∀ r : R₂, algebraMap R₂ F r ∈ P.integers) (D : Divisor k F) :
    riemannRochSpace D =
      ((((Additive.toMul (chartIdeal R₁ D) : (FractionalIdeal R₁⁰ F)ˣ) :
          FractionalIdeal R₁⁰ F)⁻¹ : FractionalIdeal R₁⁰ F) :
            Submodule R₁ F).restrictScalars k ⊓
        ((((Additive.toMul (chartIdeal R₂ D) : (FractionalIdeal R₂⁰ F)ˣ) :
          FractionalIdeal R₂⁰ F)⁻¹ : FractionalIdeal R₂⁰ F) :
            Submodule R₂ F).restrictScalars k := by
  ext f
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    mem_chartIdeal_inv_iff, mem_riemannRochSpace_iff]
  exact ⟨fun h ↦ ⟨fun P _ ↦ h P, fun P _ ↦ h P⟩,
    fun h P ↦ (hcover P).elim (h.1 P) (h.2 P)⟩

/-! ### The two charts of a function -/

variable (hF : IsFunctionField k F) (x : Fˣ)
  [IsDedekindDomain (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})]
  [IsFractionRing (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}) F]
  [IsDedekindDomain (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)]
  [IsFractionRing (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ) F]

/-- **The two-chart description of `L(D)`** (Hess, Proposition 9): `L(D) = (D_fin)⁻¹ ∩ (D_∞)⁻¹`,
where `D_fin` and `D_∞` are the chart ideals of `D` on the functions regular wherever `x` is and on
the functions regular at the poles of `x`. -/
theorem riemannRochSpace_eq_inf_twoChartIdeal (D : Divisor k F) :
    riemannRochSpace D =
      ((((Additive.toMul (twoChartIdealEquiv hF x D).1 :
          (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F)⁻¹ :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers})⁰ F) :
          Submodule (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}) F).restrictScalars k ⊓
        ((((Additive.toMul (twoChartIdealEquiv hF x D).2 :
          (FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F)ˣ) :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F)⁻¹ :
          FractionalIdeal (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ)⁰ F) :
          Submodule (holomorphyRing {P : Place k F | (x : F) ∈ P.integers}ᶜ) F).restrictScalars
            k := by
  rw [twoChartIdealEquiv_apply]
  exact riemannRochSpace_eq_inf_chartIdeal (fun P ↦ (em ((x : F) ∈ P.integers)).imp
    (fun hP r ↦ coe_holomorphyRing_subset_integers hP r.property)
    (fun hP r ↦ coe_holomorphyRing_subset_integers hP r.property)) D

end TauCeti
