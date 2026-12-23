/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Images
import TauCeti.GroupTheory.Perm.Fin

/-!
# Relators `8` to `12` of the presentation of `Fi₂₂` at its images

The presentation of `Fi₂₂` (`TauCeti.Sporadic.fi22Presentation`) has thirteen relators. This file
checks the relators of index `8` to `12` at the images `Fi22.imageA` and `Fi22.imageB` of the two
standard generators, each as an equation between permutations of the `3510` points;
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Presentation` assembles all
thirteen. The relators are written as `Relator.eval` produces them, so a commutator `[x, y]` of
the source is Mathlib's `⁅x⁻¹, y⁻¹⁆ = x⁻¹ * y⁻¹ * x * y`.

Each relator is checked one row of `270` points at a time through `Equiv.Perm.eq_one_of_rows`: the
kernel evaluates the word at only `270` points per decision, so its cache of intermediate tables
stays small. The relators are split over two files so that the checks run in parallel.

## Main declarations

* `TauCeti.Sporadic.Fi22.relator_eight`: the relator `[a,b⁵]³`.
* `TauCeti.Sporadic.Fi22.relator_nine`: the relator `[a,bab²]³`.
* `TauCeti.Sporadic.Fi22.relator_ten`: the relator `[a,b⁻¹ab⁻²]²`.
* `TauCeti.Sporadic.Fi22.relator_eleven`: the relator `[a,bab⁵]²`.
* `TauCeti.Sporadic.Fi22.relator_twelve`: the relator `[a,b²ab⁵]²`.
-/

public section

namespace TauCeti.Sporadic

namespace Fi22

open scoped commutatorElement

/-- The relator `[a,b⁵]³` of the presentation of `Fi₂₂`, of index `8`, holds at the images. -/
theorem relator_eight : ⁅imageA⁻¹, (imageB ^ 5)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,bab²]³` of the presentation of `Fi₂₂`, of index `9`, holds at the images. -/
theorem relator_nine : ⁅imageA⁻¹, (imageB * imageA * imageB ^ 2)⁻¹⁆ ^ 3 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b⁻¹ab⁻²]²` of the presentation of `Fi₂₂`, of index `10`, holds at the
images. -/
theorem relator_ten : ⁅imageA⁻¹, (imageB⁻¹ * imageA * imageB⁻¹ ^ 2)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,bab⁵]²` of the presentation of `Fi₂₂`, of index `11`, holds at the
images. -/
theorem relator_eleven : ⁅imageA⁻¹, (imageB * imageA * imageB ^ 5)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

/-- The relator `[a,b²ab⁵]²` of the presentation of `Fi₂₂`, of index `12`, holds at the
images. -/
theorem relator_twelve : ⁅imageA⁻¹, (imageB ^ 2 * imageA * imageB ^ 5)⁻¹⁆ ^ 2 = 1 :=
  Equiv.Perm.eq_one_of_rows (m := 13) (n := 270) _ fun i ↦ by fin_cases i <;> decide +kernel

end Fi22

end TauCeti.Sporadic
