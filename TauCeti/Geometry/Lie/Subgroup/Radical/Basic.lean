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
# Solvable radicals in matrix coordinates

The radical and its bracket with the ambient Lie algebra are invariant
under conjugation, including conjugation by elements outside the identity
component. The bracket consists of nilpotent matrices.
-/

public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H : Subgroup Aˣ} {x y : A} {g : Aˣ}

/-- The solvable radical of the Lie algebra in matrix coordinates. -/
noncomputable def matrixRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (radical ℝ H.linearLieSubalgebra).toSubmodule.map H.linearLieSubalgebra.toSubmodule.subtype

/-- The bracket of the full Lie algebra with its solvable radical. -/
noncomputable def matrixLieRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆).toSubmodule.map
    H.linearLieSubalgebra.toSubmodule.subtype

theorem matrixRadical_def (H : Subgroup Aˣ) :
    matrixRadical H = (radical ℝ H.linearLieSubalgebra).toSubmodule.map
      H.linearLieSubalgebra.toSubmodule.subtype := (rfl)

theorem matrixLieRadical_def (H : Subgroup Aˣ) :
    matrixLieRadical H =
      (⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆).toSubmodule.map
        H.linearLieSubalgebra.toSubmodule.subtype := (rfl)

/-- Membership in the radical is membership of a representative in the abstract ideal. -/
theorem mem_matrixRadical_iff :
    x ∈ matrixRadical H ↔ ∃ z ∈ radical ℝ H.linearLieSubalgebra, z.val = x := by
  rw [matrixRadical_def]
  exact Submodule.mem_map

/-- The bracket with the radical is represented by the corresponding Lie ideal. -/
theorem mem_matrixLieRadical_iff : x ∈ matrixLieRadical H ↔
    ∃ z ∈ ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆,
      z.val = x := by
  rw [matrixLieRadical_def]
  exact Submodule.mem_map

/-- The radical lies in the Lie algebra of the subgroup. -/
theorem matrixRadical_le (H : Subgroup Aˣ) :
    matrixRadical H ≤ H.linearLieSubalgebra.toSubmodule := by
  rw [matrixRadical_def]
  exact Submodule.map_subtype_le _ _

/-- The bracket with the radical takes values in the radical. -/
theorem matrixLieRadical_le (H : Subgroup Aˣ) :
    matrixLieRadical H ≤ matrixRadical H := by
  rw [matrixLieRadical_def, matrixRadical_def]
  exact Submodule.map_mono (LieSubmodule.lie_le_right _ _)

/-- Commutators with the radical belong to the image of the bracket ideal. -/
theorem commutator_mem_matrixLieRadical (hx : x ∈ H.linearLieSubalgebra)
    (hy : y ∈ matrixRadical H) : x * y - y * x ∈ matrixLieRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_matrixRadical_iff.mp hy
  let u : H.linearLieSubalgebra := ⟨x, hx⟩
  refine mem_matrixLieRadical_iff.mpr ⟨⁅u, z⁆,
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hz, ?_⟩
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]

/-- Every element of the bracket with the radical is nilpotent. -/
theorem isNilpotent_of_mem_matrixLieRadical (hx : x ∈ matrixLieRadical H) :
    _root_.IsNilpotent x := by
  obtain ⟨z, hz, rfl⟩ := mem_matrixLieRadical_iff.mp hx
  exact H.linearLieSubalgebra.isNilpotent_of_mem_lie_solvable (radical ℝ _) hz

/-- Conjugation by the normalizer preserves the radical. -/
theorem conj_mem_matrixRadical (hg : g ∈ Subgroup.normalizer (H : Set Aˣ))
    (hx : x ∈ matrixRadical H) : g.val * x * g.inv ∈ matrixRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_matrixRadical_iff.mp hx
  exact mem_matrixRadical_iff.mpr ⟨matrixAd hg z,
    LieIdeal.map_radical_le_of_surjective (f := (matrixAd hg).toLieHom)
      (matrixAd hg).surjective (LieIdeal.mem_map hz), matrixAd_apply hg z⟩

/-- Conjugation by the normalizer preserves the bracket with the radical. -/
theorem conj_mem_matrixLieRadical (hg : g ∈ Subgroup.normalizer (H : Set Aˣ))
    (hx : x ∈ matrixLieRadical H) : g.val * x * g.inv ∈ matrixLieRadical H := by
  obtain ⟨z, hz, rfl⟩ := mem_matrixLieRadical_iff.mp hx
  exact mem_matrixLieRadical_iff.mpr ⟨matrixAd hg z,
    LieIdeal.map_lie_radical_le_of_surjective (f := (matrixAd hg).toLieHom)
      (matrixAd hg).surjective (LieIdeal.mem_map hz), matrixAd_apply hg z⟩

end Subgroup
