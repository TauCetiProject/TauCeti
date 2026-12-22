/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Proper
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The constants of the normalized projective line

Let `R` be a commutative ring, `B` a commutative `R`-algebra, `u` a unit of `B`, and
`X = projectiveLineNormalization R u` the normalization of `ℙ¹_R` in `B` along `t ↦ u`, glued from
the spectra of the integral closures `A₀` and `A∞` of `R[u]` and `R[u⁻¹]` in `B`. Its global
functions are `A₀ ∩ A∞` (`projectiveLineNormalization.globalSectionsEquiv`). This file shows that
they are exactly the elements of `B` integral over `R`, `A₀ ∩ A∞ = integralClosure R B`, with no
hypothesis on `R`, `B` or `u`.

An element integral over `R` is integral over `R[u]` and over `R[u⁻¹]`. Conversely, `X` is
universally closed over `Spec R` (`projectiveLineNormalization.valuativeCriterion_existence`), so
its global functions are integral over `R` (`isIntegral_appTop_of_universallyClosed`). Read in
`B`, this says that an element integral both over `R[u]` and over `R[u⁻¹]` is integral over `R`.

For a domain `R` with fraction field `K`, a one-variable function field `F ⊇ K(t)` and `u = t`, `X`
is the normalized model `X_{F,t}` of `F` over `Spec R`, and these results compute its constants:

* the global functions of `X` are the integral closure of `R` in the algebraic closure `K_c` of
  `K` inside `F`, read as a subring of `F`; this holds for any field `K` between `R` and `F`;
* a rational function on `X` is a global function exactly when it is integral over `R`; unlike the
  general description `AlgebraicGeometry.Scheme.Hom.mem_range_germToFunctionField_top_iff`, this
  assumes no normality of `X`, because the charts are integral closures by construction;
* if `R` is integrally closed in `B`, the global functions are the functions pulled back from
  `Spec R`, so `f_* 𝒪_X = 𝒪_{Spec R}` for the structure morphism `f`. When `R` is integrally closed
  with fraction field `K` and `K` is algebraically closed in `F`, for instance for the rational
  function field `F = K(t)`, then `R` is integrally closed in `F` by Mathlib's
  `IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn`.

The last statement concerns `Spec R` itself; it does not assert that the global functions commute
with base change.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.globalFunctions_eq_integralClosure`:
  `A₀ ∩ A∞ = integralClosure R B`.
* the instance `Algebra.IsIntegral R (projectiveLineNormalization.globalFunctions R u)`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.globalFunctions_eq_map_integralClosure`:
  for a field `F` over a field `K` over `R`, `A₀ ∩ A∞` is the image in `F` of the integral closure
  of `R` in `algebraicClosure K F`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.mem_range_germToFunctionField_top_iff`:
  a rational function is global exactly when its image in `B` is integral over `R`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.baseRingToGlobalSections_bijective`:
  if `R` is integrally closed in `B`, the global functions are `R`.

## References

* The Stacks Project, Section 29.54 (Tag 0BAK): relative normalization.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry Algebra

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

open Scheme.Modules

universe u

variable (R : Type u) {B : Type u} [CommRing R] [CommRing B] [Algebra R B] (u : Bˣ)

/-- **The global functions of the normalized projective line are integral over `R`**, since the
normalized projective line is universally closed over `Spec R`. -/
instance : Algebra.IsIntegral R (globalFunctions R u) := by
  have h : algebraMap R (globalFunctions R u) = (globalSectionsEquiv R u).toRingHom.comp
      (baseRingToGlobalSections R (projectiveLineNormalization R u)) :=
    RingHom.ext fun r ↦ (globalSectionsEquiv_baseRingToGlobalSections R u r).symm
  rw [← algebraMap_isIntegral_iff, h]
  exact RingHom.isIntegral_respectsIso.1 _ _
    (Scheme.Modules.isIntegral_baseRingToGlobalSections _ R)

/-- **The global functions of the normalized projective line are the integral closure of `R`
in `B`**: `A₀ ∩ A∞ = integralClosure R B`. An element of `B` integral both over `R[u]` and over
`R[u⁻¹]` is integral over `R`. -/
theorem globalFunctions_eq_integralClosure : globalFunctions R u = integralClosure R B := by
  refine le_antisymm (fun b hb ↦ ?_) fun b hb ↦
    (mem_globalFunctions R u).2 ⟨hb.tower_top, hb.tower_top⟩
  exact (Algebra.IsIntegral.isIntegral (⟨b, hb⟩ : globalFunctions R u)).map
    (globalFunctions R u).val

/-- An element of `B` lies in `A₀ ∩ A∞` if and only if it is integral over `R`. -/
@[simp]
theorem mem_globalFunctions_iff_isIntegral {b : B} : b ∈ globalFunctions R u ↔ IsIntegral R b := by
  rw [globalFunctions_eq_integralClosure, mem_integralClosure_iff]

/-- **The constants of the normalized projective line.** Let `F` be a field over a field `K`
over `R`, for instance the function field of a curve over the fraction field `K` of `R`. The
global functions `A₀ ∩ A∞` of the normalization of `ℙ¹_R` in `F` are the integral closure of `R`
in the algebraic closure `K_c = algebraicClosure K F` of `K` inside `F`, as a subring of `F`. -/
theorem globalFunctions_eq_map_integralClosure (K : Type*) {F : Type u} [Field K] [Field F]
    [Algebra R K] [Algebra K F] [Algebra R F] [IsScalarTower R K F] (t : Fˣ) :
    globalFunctions R t = (integralClosure R (algebraicClosure K F)).map
      ((algebraicClosure K F).val.restrictScalars R) := by
  ext x
  rw [mem_globalFunctions_iff_isIntegral, Subalgebra.mem_map]
  refine ⟨fun hx ↦ ⟨⟨x, mem_algebraicClosure_iff'.2 hx.tower_top⟩, ?_, rfl⟩, ?_⟩
  · exact (isIntegral_algHom_iff ((algebraicClosure K F).val.restrictScalars R)
      Subtype.val_injective).1 hx
  · rintro ⟨y, hy, rfl⟩
    exact hy.map _

section FunctionField

variable [IsDomain B] [IsFractionRing (finiteChart R u) B]

/-- **Global functions inside the function field of the normalized projective line.** When `B`
is the function field, a rational function is a global function if and only if its image in `B`
is integral over `R`. -/
theorem mem_range_germToFunctionField_top_iff
    (a : (projectiveLineNormalization R u).functionField) :
    a ∈ ((projectiveLineNormalization R u).germToFunctionField ⊤).hom.range ↔
      IsIntegral R (functionFieldEquiv R u a) := by
  rw [← mem_globalFunctions_iff_isIntegral R u]
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [functionFieldEquiv_germToFunctionField_top]
    exact (globalSectionsEquiv R u g).property
  · refine ⟨(globalSectionsEquiv R u).symm ⟨_, ha⟩, (functionFieldEquiv R u).injective ?_⟩
    rw [functionFieldEquiv_germToFunctionField_top, RingEquiv.apply_symm_apply]

end FunctionField

/-- **The normalized projective line has constant global functions over `R` when `R` is
integrally closed in `B`**: the pullback of functions along the structure morphism to `Spec R`
is bijective onto the global functions. -/
theorem baseRingToGlobalSections_bijective [IsIntegrallyClosedIn R B] :
    Function.Bijective (baseRingToGlobalSections R (projectiveLineNormalization R u)) := by
  have h (r : R) : (globalSectionsEquiv R u (baseRingToGlobalSections R _ r) : B) =
      algebraMap R B r := by
    rw [globalSectionsEquiv_baseRingToGlobalSections, Subalgebra.coe_algebraMap]
  refine ⟨fun r s hrs ↦ IsIntegralClosure.algebraMap_injective R R B ?_, fun g ↦ ?_⟩
  · rw [← h, ← h, hrs]
  · obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      ((mem_globalFunctions_iff_isIntegral R u).1 (globalSectionsEquiv R u g).property)
    exact ⟨r, (globalSectionsEquiv R u).injective (Subtype.ext ((h r).trans hr))⟩

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
