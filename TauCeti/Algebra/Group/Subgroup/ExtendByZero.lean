/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.GroupWithZero.Hom

/-!
# Extension of subgroup characters by zero

Extending a monoid homomorphism by zero produces a function on the ambient group. Although
it need not be multiplicative on the whole group, it is covariant under multiplication on
both sides by elements of the subgroup.
-/

public noncomputable section

namespace MonoidHom

variable {G M : Type*} [Group G] {H : Subgroup G} [MonoidWithZero M]

/-- Extend a subgroup homomorphism by zero off the subgroup. -/
def extendByZero (χ : H →* M) : G → M :=
  Function.extend ((↑) : H → G) χ 0

/-- The extension agrees with the homomorphism on the subgroup. -/
@[simp] theorem extendByZero_coe (χ : H →* M) (u : H) : χ.extendByZero (u : G) = χ u :=
  Subtype.coe_injective.extend_apply _ _ _

/-- The extension vanishes away from the subgroup. -/
@[simp] theorem extendByZero_eq_zero_of_notMem (χ : H →* M) {u : G} (hu : u ∉ H) :
    χ.extendByZero u = 0 :=
  Function.extend_apply' _ _ _ (by simpa using hu)

/-- Multiplication on the left by a subgroup element acts through the homomorphism. -/
theorem extendByZero_coe_mul (χ : H →* M) (u : H) (g : G) :
    χ.extendByZero ((u : G) * g) = χ u * χ.extendByZero g := by
  by_cases hg : g ∈ H
  · let v : H := ⟨g, hg⟩
    rw [← H.coe_mul u v, extendByZero_coe, map_mul, extendByZero_coe χ v]
  · have h : (u : G) * g ∉ H := mt (H.mul_mem_cancel_left u.property).mp hg
    simp [h, hg]

/-- Multiplication on the right by a subgroup element acts through the homomorphism. -/
theorem extendByZero_mul_coe (χ : H →* M) (g : G) (u : H) :
    χ.extendByZero (g * (u : G)) = χ.extendByZero g * χ u := by
  by_cases hg : g ∈ H
  · let v : H := ⟨g, hg⟩
    rw [← H.coe_mul v u, extendByZero_coe, map_mul, extendByZero_coe χ v]
  · have h : g * (u : G) ∉ H := mt (H.mul_mem_cancel_right u.property).mp hg
    simp [h, hg]

/-- For a nontrivial codomain, the support of the extension is exactly the subgroup. -/
@[simp] theorem extendByZero_ne_zero_iff [Nontrivial M] (χ : H →* M) (g : G) :
    χ.extendByZero g ≠ 0 ↔ g ∈ H := by
  by_cases hg : g ∈ H
  · lift g to H using hg
    have h : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hn : χ g ≠ 0 := by
      intro he
      rw [he, zero_mul] at h
      exact zero_ne_one h
    simp [hn]
  · simp [hg]

/-- Conjugating by a subgroup element leaves the zero extension unchanged when the values
commute. -/
theorem extendByZero_conj {A : Type*} [CommMonoidWithZero A] (χ : H →* A) (u : H) (g : G) :
    χ.extendByZero ((u : G) * g * (u : G)⁻¹) = χ.extendByZero g := by
  rw [← Subgroup.coe_inv, extendByZero_mul_coe, extendByZero_coe_mul, mul_right_comm,
    ← map_mul, mul_inv_cancel, map_one, one_mul]

end MonoidHom
