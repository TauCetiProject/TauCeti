/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Images
import TauCeti.GroupTheory.Perm.Fin

/-!
# Relators `0` to `7` of the presentation of `Fi₂₂` at its images

The presentation of `Fi₂₂` (`TauCeti.Sporadic.fi22Presentation`) has thirteen relators. This file
checks the relators of index `0` to `7` at the images `Fi22.imageA` and `Fi22.imageB` of the two
standard generators, each as an equation between permutations of the `3510` points;
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Presentation` assembles all
thirteen. The relators are written as `Relator.eval` produces them, so a commutator `[x, y]` of
the source is Mathlib's `⁅x⁻¹, y⁻¹⁆ = x⁻¹ * y⁻¹ * x * y`.

Each relator is checked one row of `270` points at a time through `Equiv.Perm.eq_one_of_rows`: the
kernel evaluates the word at only `270` points per decision, so its cache of intermediate tables
stays small. The relators are split over two files so that the checks run in parallel.

## Main declarations

* `TauCeti.Sporadic.Fi22.relator_zero`: the relator `a²`.
* `TauCeti.Sporadic.Fi22.relator_one`: the relator `b¹³`.
* `TauCeti.Sporadic.Fi22.relator_two`: the relator `(ab)¹¹`.
* `TauCeti.Sporadic.Fi22.relator_three`: the relator `(ab²)²¹`.
* `TauCeti.Sporadic.Fi22.relator_four`: the relator `[a,b]³`.
* `TauCeti.Sporadic.Fi22.relator_five`: the relator `[a,b²]³`.
* `TauCeti.Sporadic.Fi22.relator_six`: the relator `[a,b³]³`.
* `TauCeti.Sporadic.Fi22.relator_seven`: the relator `[a,b⁴]²`.
-/

public section

namespace TauCeti.Sporadic

namespace Fi22

open scoped commutatorElement

/-- The relator `a²` of the presentation of `Fi₂₂`, of index `0`, holds at the images. -/
theorem relator_zero : imageA ^ 2 = 1 :=
  -- `imageA` has the same map as its forward and inverse functions, so it is its own inverse
  -- by definition and no row needs checking
  (pow_two imageA).trans (inv_mul_cancel imageA)

/-- The relator `b¹³` of the presentation of `Fi₂₂`, of index `1`, holds at the images. -/
theorem relator_one : imageB ^ 13 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `(ab)¹¹` of the presentation of `Fi₂₂`, of index `2`, holds at the images. -/
theorem relator_two : (imageA * imageB) ^ 11 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `(ab²)²¹` of the presentation of `Fi₂₂`, of index `3`, holds at the images. -/
theorem relator_three : (imageA * imageB ^ 2) ^ 21 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b]³` of the presentation of `Fi₂₂`, of index `4`, holds at the images. -/
theorem relator_four : ⁅imageA⁻¹, imageB⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b²]³` of the presentation of `Fi₂₂`, of index `5`, holds at the images. -/
theorem relator_five : ⁅imageA⁻¹, (imageB ^ 2)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b³]³` of the presentation of `Fi₂₂`, of index `6`, holds at the images. -/
theorem relator_six : ⁅imageA⁻¹, (imageB ^ 3)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b⁴]²` of the presentation of `Fi₂₂`, of index `7`, holds at the images. -/
theorem relator_seven : ⁅imageA⁻¹, (imageB ^ 4)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

end Fi22

end TauCeti.Sporadic
