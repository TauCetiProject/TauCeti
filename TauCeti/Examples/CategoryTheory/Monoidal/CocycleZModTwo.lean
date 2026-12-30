/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
public import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Scalar

/-!
# Normalized 3-cocycles on the group of order two

The group is `ℤ/2`, written multiplicatively in Lean. A normalized `3`-cocycle `ω` on it is
determined by `w = ω(1, 1, 1)` (`w_injective`), and the values of `w` are the units with square `1`
(`range_w`). The F-symbols of `ω` for the group fusion rules `N_{ab}^c = [a + b = c]` have
`F^{111}_1 = w` (`F_eq_w`), and all other entries are `1`.

The examples on pivotal structures and on R-symbols of the group of order two use this file.
-/

public section

open TauCeti.GradedObject TauCeti.FSymbols

namespace TauCeti.Examples.CocycleZModTwo

/-- The group of order two, written multiplicatively. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The nontrivial element of the group of order two. -/
abbrev g : C₂ := .ofAdd 1

section Monoid

variable {R : Type*} [Monoid R] (c : TwistingCocycle (Additive C₂) R)

/-- The value `ω(1, 1, 1)`. -/
abbrev w : Rˣ := c.ω (.ofMul g) (.ofMul g) (.ofMul g)

/-- The square of `ω(1, 1, 1)` is `1`. -/
@[simp]
theorem w_mul_w : w c * w c = 1 := by
  have hg : -(.ofMul g : Additive C₂) = .ofMul g := by
    rw [← ofMul_inv, inv_eq_of_mul_eq_one_right ofAdd_one_mul_ofAdd_one]
  simpa only [hg] using c.ω_mul_ω_neg_eq_one (.ofMul g)

/-- `ω(1, 1, 1)` is its own inverse. -/
@[simp]
theorem w_inv : (w c)⁻¹ = w c := inv_eq_of_mul_eq_one_right (w_mul_w c)

/-- Every unit `z` with `z² = 1` is the value `ω(1, 1, 1)` of a normalized `3`-cocycle on `ℤ/2`. -/
theorem exists_w_eq (z : Rˣ) (hz : z * z = 1) :
    ∃ c : TwistingCocycle (Additive C₂) R, w c = z :=
  ⟨{ ω := fun i j k ↦ groupCohomology.cyclicTwoScalar i.toMul j.toMul k.toMul z
     cocycle := fun i j k l ↦ by
      simpa only [toMul_add] using groupCohomology.cyclicTwoScalar_pentagon
        (by simp) hz i.toMul j.toMul k.toMul l.toMul
     ω_zero := fun i k ↦ by simp },
    by simp [w, one_ne_ofAdd_one.symm]⟩

/-- A normalized `3`-cocycle on `ℤ/2` is determined by `ω(1, 1, 1)`. -/
theorem w_injective : Function.Injective (w (R := R)) := by
  intro c d h
  ext i j k : 4
  obtain ⟨i, rfl⟩ := Additive.ofMul.surjective i
  obtain ⟨j, rfl⟩ := Additive.ofMul.surjective j
  obtain ⟨k, rfl⟩ := Additive.ofMul.surjective k
  obtain rfl | rfl := i.eq_one_or_eq_ofAdd_one
  · simp
  obtain rfl | rfl := j.eq_one_or_eq_ofAdd_one
  · simp
  obtain rfl | rfl := k.eq_one_or_eq_ofAdd_one
  · simp
  · exact h

/-- The values `ω(1, 1, 1)` of the normalized `3`-cocycles on `ℤ/2` are the units with square `1`.
With `w_injective`, this classifies the normalized `3`-cocycles. -/
theorem range_w : Set.range (w (R := R)) = {z | z * z = 1} :=
  Set.ext fun z ↦ ⟨by rintro ⟨c, rfl⟩; exact w_mul_w c, exists_w_eq z⟩

end Monoid

/-- `F^{111}_1 = ω(1, 1, 1)`. -/
theorem F_eq_w {R : Type*} [CommSemiring R] (c : TwistingCocycle (Additive C₂) R) (x y) :
    (ofTwistingCocycle c).F g g g g x y = w c := by
  rw [ofTwistingCocycle_F, w_inv]

end TauCeti.Examples.CocycleZModTwo
