/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.ImageAlgebra.Quaternion

/-!
# The image algebra of the two-dimensional representation of `Q₈` over `ℚ`

Let `ρ : Q₈ → GL₂(ℂ)` be the two-dimensional irreducible representation of the quaternion group
(`TauCeti.quaternionGroupTwoRep`) and `k = ℚ`. Its character takes the values `2`, `-2` and `0`, so
its character field `k(ρ)` is `ℚ`. The image algebra `B(ρ)`, the `ℚ`-span of `ρ(Q₈)`, lies in the
image of Hamilton's quaternions `ℍ` under the injective algebra map `ℍ → M₂(ℂ)`
(`Quaternion.toComplexEnd`), so it has no zero divisors. Being a central simple `ℚ`-algebra of
degree `2`, it is a division algebra, and the Schur index is `s(ρ) = 2`: the Brauer class `β(ρ)`
over `ℚ` is nontrivial.

This is the `ℚ` case of the third Check of `ArithmeticGaloisRepresentations` §5.5; the `ℝ` case is
`TauCeti.Examples.QuaternionImageAlgebra.schurIndex_eq_two`.

## Main results

* `TauCeti.Examples.QuaternionImageAlgebraRat.characterField_eq_bot`: `k(ρ) = ℚ`.
* `TauCeti.Examples.QuaternionImageAlgebraRat.mem_range_toComplexEnd`: every element of `B(ρ)` is
  the image of a real quaternion.
* `TauCeti.Examples.QuaternionImageAlgebraRat.schurIndex_eq_two`: `s(ρ) = 2` over `ℚ`.
* `TauCeti.Examples.QuaternionImageAlgebraRat.brauerClass_ne_one`: `β(ρ) ≠ 1` over `ℚ`.
-/

public section

open QuaternionGroup
open scoped Quaternion

namespace TauCeti.Examples.QuaternionImageAlgebraRat

/-- **The character field over `ℚ` is `ℚ`**: the character values `2`, `-2`, `0` are rational. -/
theorem characterField_eq_bot : quaternionGroupTwoRep.characterField ℚ = ⊥ := by
  refine le_bot_iff.mp ((Representation.characterField_le_iff _ _ _).mpr fun g ↦ ?_)
  rw [character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix]
  split_ifs
  · exact IntermediateField.mem_bot.mpr ⟨2, by norm_num⟩
  · exact IntermediateField.mem_bot.mpr ⟨-2, by norm_num⟩
  · exact zero_mem _

/-- **The image algebra over `ℚ` lies in the image of `ℍ`**: every element of the `ℚ`-span of the
`ρ(g)` is `Quaternion.toComplexEnd q` for a real quaternion `q`. -/
theorem mem_range_toComplexEnd {x : Module.End ℂ (Fin 2 → ℂ)}
    (hx : x ∈ quaternionGroupTwoRep.imageAlgebra ℚ) : x ∈ Quaternion.toComplexEnd.range := by
  -- `B(ρ)` is the `k(ρ)`-span of the `ρ(g)`, and `k(ρ) = ℚ`.
  have hx' : x ∈ Submodule.span (quaternionGroupTwoRep.characterField ℚ)
      (Set.range quaternionGroupTwoRep) := by
    rw [← Representation.toSubmodule_imageAlgebra, Subalgebra.mem_toSubmodule]
    exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨_, toComplexEnd_quaternionGroupTwoToQuaternion g⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    have hc : (c : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := characterField_eq_bot ▸ c.property
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hc
    have hrr : (c : ℂ) = algebraMap ℝ ℂ (r : ℝ) := by
      rw [← hr, eq_ratCast, Complex.coe_algebraMap, Complex.ofReal_ratCast]
    rw [← algebraMap_smul ℂ c y, IntermediateField.algebraMap_apply, hrr, algebraMap_smul]
    exact Subalgebra.smul_mem _ hy (r : ℝ)

/-- The image algebra over `ℚ` has no zero divisors, as it lies in a copy of `ℍ`. -/
instance instNoZeroDivisorsImageAlgebra :
    NoZeroDivisors (quaternionGroupTwoRep.imageAlgebra ℚ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    obtain ⟨p, hp⟩ := mem_range_toComplexEnd x.property
    obtain ⟨q, hq⟩ := mem_range_toComplexEnd y.property
    replace hp : Quaternion.toComplexEnd p = x := hp
    replace hq : Quaternion.toComplexEnd q = y := hq
    have hpq : p * q = 0 := Quaternion.toComplexEnd_injective <| by
      rw [map_mul, hp, hq, map_zero]
      exact congrArg Subtype.val hxy
    rcases mul_eq_zero.mp hpq with rfl | rfl
    · exact .inl (Subtype.ext (by rw [← hp, map_zero]; rfl))
    · exact .inr (Subtype.ext (by rw [← hq, map_zero]; rfl))

/-- **The Schur index over `ℚ` is `2`**: `B(ρ)` is a division algebra, not a matrix algebra over
`k(ρ) = ℚ`. -/
theorem schurIndex_eq_two : quaternionGroupTwoRep.schurIndex ℚ = 2 := by
  -- `B(ρ)` is a central division algebra over `k(ρ)`, so its index is its degree `2`.
  have := NoZeroDivisors.to_isDomain (quaternionGroupTwoRep.imageAlgebra ℚ)
  let := divisionRingOfFiniteDimensional (quaternionGroupTwoRep.characterField ℚ)
    (quaternionGroupTwoRep.imageAlgebra ℚ)
  rw [Representation.schurIndex_def, TauCeti.Algebra.index_eq_deg_of_divisionRing,
    Representation.deg_imageAlgebra (Fact.out)]
  simp

/-- **The Brauer class over `ℚ` is nontrivial.** -/
theorem brauerClass_ne_one : quaternionGroupTwoRep.brauerClass ℚ ≠ 1 := by
  rw [ne_eq, Representation.brauerClass_eq_one_iff_schurIndex_eq_one, schurIndex_eq_two]
  decide

end TauCeti.Examples.QuaternionImageAlgebraRat
