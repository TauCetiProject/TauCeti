/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group

/-!
# Powers that commute with the finite image of a normal subgroup

Let `π` be a homomorphism from a group `G` to a monoid, and let `N` be a normal subgroup of `G` with
finite image. Conjugation by the powers of an element `φ` permutes the finite image of `N`. So a
nonzero power of `φ` has an image that commutes with the image of `N`.

## Main results

* `MonoidHom.exists_zpow_commute_of_finite_image`: the existence of this power.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

namespace MonoidHom

/-- **A power of `φ` commuting with a finite normal image.** If `N` is a normal subgroup whose
image under `π` is finite, then for each `φ` some nonzero integer power `φ ^ d` has an image
that commutes with `π i` for every `i ∈ N`. -/
theorem exists_zpow_commute_of_finite_image {G H : Type*} [Group G] [Monoid H] (π : G →* H)
    (N : Subgroup G) [N.Normal] (hN : (π '' (N : Set G)).Finite) (φ : G) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i ∈ N, Commute (π (φ ^ d)) (π i) := by
  have : Finite (π '' (N : Set G)) := hN.to_subtype
  let f : ℤ → π '' (N : Set G) → π '' (N : Set G) := fun n s ↦
    ⟨π (φ ^ n) * s * π (φ ^ n)⁻¹, by
      obtain ⟨i, hi, hs⟩ := s.property
      refine ⟨φ ^ n * i * (φ ^ n)⁻¹, ‹N.Normal›.conj_mem i hi _, ?_⟩
      rw [map_mul, map_mul, hs]⟩
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨n₂ - n₁, sub_ne_zero.mpr hne.symm, fun i hi ↦ ?_⟩
  have h := congrArg Subtype.val (congrFun heq ⟨π i, i, hi, rfl⟩)
  simp only [f, ← map_mul] at h
  refine (commute_iff_eq _ _).mpr ?_
  calc π (φ ^ (n₂ - n₁)) * π i
      = π (φ ^ (-n₁)) * π (φ ^ n₂ * i * (φ ^ n₂)⁻¹) * π (φ ^ n₂) := by
        simp only [← map_mul]
        congr 1
        group
    _ = π (φ ^ (-n₁)) * π (φ ^ n₁ * i * (φ ^ n₁)⁻¹) * π (φ ^ n₂) := by rw [h]
    _ = π i * π (φ ^ (n₂ - n₁)) := by
        simp only [← map_mul]
        congr 1
        group

end MonoidHom
