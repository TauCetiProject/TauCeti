/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Algebra.Lie.Solvable.Complement
public import TauCeti.Algebra.Lie.Solvable.NilpotentAction

/-!
# Solvable radicals in matrix coordinates

The radical and its bracket with the ambient Lie algebra are invariant
under conjugation, including conjugation by elements outside the identity
component. The bracket consists of nilpotent matrices.
-/

@[expose] public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H : Subgroup Aˣ} {x y : A} {g : Aˣ}

/-- The solvable radical of the Lie algebra in matrix coordinates. -/
noncomputable def matrixRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (radical ℝ H.linearLieSubalgebra).toSubmodule.map H.linearLieSubalgebra.toSubmodule.subtype

/-- The bracket of the full Lie algebra with its solvable radical. -/
noncomputable def matrixDerivedRadical (H : Subgroup Aˣ) : Submodule ℝ A :=
  (⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆).toSubmodule.map
    H.linearLieSubalgebra.toSubmodule.subtype

/-- The radical lies in the Lie algebra of the subgroup. -/
theorem matrixRadical_le (H : Subgroup Aˣ) :
    matrixRadical H ≤ H.linearLieSubalgebra.toSubmodule := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

/-- The bracket with the radical takes values in the radical. -/
theorem matrixDerivedRadical_le (H : Subgroup Aˣ) :
    matrixDerivedRadical H ≤ matrixRadical H := by
  apply Submodule.map_mono
  apply (LieSubmodule.lie_le_iff _ _ _).mpr
  exact fun _ _ _ h ↦ LieSubmodule.lie_mem _ h

/-- A commutator with the radical belongs to the derived radical. -/
theorem commutator_mem_matrixDerivedRadical (hx : x ∈ H.linearLieSubalgebra)
    (hy : y ∈ matrixRadical H) : x * y - y * x ∈ matrixDerivedRadical H := by
  obtain ⟨z, hz, rfl⟩ := hy
  let u : H.linearLieSubalgebra := ⟨x, hx⟩
  exact ⟨⁅u, z⁆, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hz, rfl⟩

/-- Every element of the derived radical is nilpotent. -/
theorem isNilpotent_of_mem_matrixDerivedRadical (hx : x ∈ matrixDerivedRadical H) :
    _root_.IsNilpotent x := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact LieIdeal.isNilpotent_of_mem_lie_solvable H.linearLieSubalgebra (radical ℝ _) hz

private noncomputable def matrixAd (hg : g ∈ H) :
    H.linearLieSubalgebra →ₗ⁅ℝ⁆ H.linearLieSubalgebra where
  toFun x := ⟨_, Subgroup.conj_mem_linearLieSubalgebra hg x.property⟩
  map_add' x y := Subtype.ext (by
    change g.val * (x.val + y.val) * g.inv = _
    rw [mul_add, add_mul]
    rfl)
  map_smul' t x := Subtype.ext (by
    change g.val * (t • x.val) * g.inv = _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl)
  map_lie' {x y} := Subtype.ext (by
    change g.val * (x.val * y.val - y.val * x.val) * g.inv =
      g.val * x.val * g.inv * (g.val * y.val * g.inv) -
      g.val * y.val * g.inv * (g.val * x.val * g.inv)
    simp only [mul_sub, sub_mul, mul_assoc, ← mul_assoc g.inv g.val, Units.inv_val, one_mul])

private theorem matrixAd_surjective (hg : g ∈ H) : Function.Surjective (matrixAd hg) := by
  intro x
  refine ⟨matrixAd (H.inv_mem hg) x, Subtype.ext ?_⟩
  change g.val * (g.inv * x.val * g.val) * g.inv = x.val
  simp [mul_assoc]

/-- Conjugation by the subgroup preserves the radical. -/
theorem conj_mem_matrixRadical (hg : g ∈ H) (hx : x ∈ matrixRadical H) :
    g.val * x * g.inv ∈ matrixRadical H := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨matrixAd hg z,
    LieIdeal.map_radical_le_of_surjective (matrixAd_surjective hg)
    (LieIdeal.mem_map hz), rfl⟩

/-- Conjugation by the subgroup preserves the derived radical. -/
theorem conj_mem_matrixDerivedRadical (hg : g ∈ H) (hx : x ∈ matrixDerivedRadical H) :
    g.val * x * g.inv ∈ matrixDerivedRadical H := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨matrixAd hg z,
    LieIdeal.map_lie_radical_le_of_surjective (matrixAd_surjective hg)
    (LieIdeal.mem_map hz), rfl⟩

end Subgroup
