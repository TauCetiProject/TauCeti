/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugation
public import TauCeti.Algebra.Lie.Solvable.Basic
public import TauCeti.Algebra.Lie.Solvable.NilpotentAction

/-!
# Solvable radicals in the ambient algebra

The radical and its bracket with the Lie algebra are subspaces of `A`. They are invariant
under conjugation, including conjugation by elements outside the identity
component. The bracket consists of nilpotent elements of `A`.

## References

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Definition 4.9.13 and Theorem 4.9.17, for the radical
  and the triangular form of solvable groups.
-/

public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H : Subgroup Aˣ} {x y : A} {g : Aˣ}

/-- The solvable radical of the Lie algebra in the ambient algebra. -/
noncomputable def linearLieSubalgebraRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (radical ℝ H.linearLieSubalgebra).toSubmodule.map H.linearLieSubalgebra.toSubmodule.subtype

/-- The bracket of the full Lie algebra with its solvable radical. -/
noncomputable def linearLieSubalgebraBracketRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆).toSubmodule.map
    H.linearLieSubalgebra.toSubmodule.subtype

theorem linearLieSubalgebraRadical_def (H : Subgroup Aˣ) :
    linearLieSubalgebraRadical H = (radical ℝ H.linearLieSubalgebra).toSubmodule.map
      H.linearLieSubalgebra.toSubmodule.subtype := (rfl)

theorem linearLieSubalgebraBracketRadical_def (H : Subgroup Aˣ) :
    linearLieSubalgebraBracketRadical H =
      (⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆).toSubmodule.map
        H.linearLieSubalgebra.toSubmodule.subtype := (rfl)

/-- Membership in the radical is membership of a representative in the abstract ideal. -/
@[simp] theorem mem_linearLieSubalgebraRadical_iff :
    x ∈ linearLieSubalgebraRadical H ↔ ∃ z ∈ radical ℝ H.linearLieSubalgebra, z.val = x := by
  rw [linearLieSubalgebraRadical_def]
  exact Submodule.mem_map

/-- The bracket with the radical is represented by the corresponding Lie ideal. -/
@[simp] theorem mem_linearLieSubalgebraBracketRadical_iff :
    x ∈ linearLieSubalgebraBracketRadical H ↔
    ∃ z ∈ ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆,
      z.val = x := by
  rw [linearLieSubalgebraBracketRadical_def]
  exact Submodule.mem_map

/-- The radical lies in the Lie algebra of the subgroup. -/
theorem linearLieSubalgebraRadical_le (H : Subgroup Aˣ) :
    linearLieSubalgebraRadical H ≤ H.linearLieSubalgebra.toSubmodule := by
  rw [linearLieSubalgebraRadical_def]
  exact Submodule.map_subtype_le _ _

/-- The bracket with the radical takes values in the radical. -/
theorem linearLieSubalgebraBracketRadical_le (H : Subgroup Aˣ) :
    linearLieSubalgebraBracketRadical H ≤ linearLieSubalgebraRadical H := by
  rw [linearLieSubalgebraBracketRadical_def, linearLieSubalgebraRadical_def]
  exact Submodule.map_mono (LieSubmodule.lie_le_right _ _)

/-- Commutators with the radical belong to the image of the bracket ideal. -/
theorem commutator_mem_linearLieSubalgebraBracketRadical (hx : x ∈ H.linearLieSubalgebra)
    (hy : y ∈ linearLieSubalgebraRadical H) :
    x * y - y * x ∈ linearLieSubalgebraBracketRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraRadical_iff.mp hy
  let u : H.linearLieSubalgebra := ⟨x, hx⟩
  refine mem_linearLieSubalgebraBracketRadical_iff.mpr ⟨⁅u, z⁆,
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hz, ?_⟩
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]

/-- Every element of the bracket with the radical is nilpotent. -/
theorem isNilpotent_of_mem_linearLieSubalgebraBracketRadical
    (hx : x ∈ linearLieSubalgebraBracketRadical H) :
    _root_.IsNilpotent x := by
  obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraBracketRadical_iff.mp hx
  exact H.linearLieSubalgebra.isNilpotent_of_mem_lie_solvable (radical ℝ _) hz

/-- Conjugation by the normalizer preserves the radical. -/
theorem conj_mem_linearLieSubalgebraRadical (hg : g ∈ Subgroup.normalizer (H : Set Aˣ))
    (hx : x ∈ linearLieSubalgebraRadical H) :
    g.val * x * ↑(g⁻¹) ∈ linearLieSubalgebraRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraRadical_iff.mp hx
  exact mem_linearLieSubalgebraRadical_iff.mpr ⟨linearLieSubalgebraAd hg z,
    LieIdeal.map_radical_le_of_surjective (f := (linearLieSubalgebraAd hg).toLieHom)
      (linearLieSubalgebraAd hg).surjective (LieIdeal.mem_map hz), linearLieSubalgebraAd_apply hg z⟩

/-- Conjugation by the normalizer preserves the bracket with the radical. -/
theorem conj_mem_linearLieSubalgebraBracketRadical (hg : g ∈ Subgroup.normalizer (H : Set Aˣ))
    (hx : x ∈ linearLieSubalgebraBracketRadical H) :
    g.val * x * ↑(g⁻¹) ∈ linearLieSubalgebraBracketRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraBracketRadical_iff.mp hx
  exact mem_linearLieSubalgebraBracketRadical_iff.mpr ⟨linearLieSubalgebraAd hg z,
    LieIdeal.map_lie_radical_le_of_surjective (f := (linearLieSubalgebraAd hg).toLieHom)
      (linearLieSubalgebraAd hg).surjective (LieIdeal.mem_map hz), linearLieSubalgebraAd_apply hg z⟩

end Subgroup
