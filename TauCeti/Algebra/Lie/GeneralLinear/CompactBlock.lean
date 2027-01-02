/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The compact block of `gl n`

For a signature `ε : n → Bool`, the matrices with `A i j = 0` whenever `ε i ≠ ε j` form a Lie
subalgebra of `gl n R`, the compact block. It consists of the matrices that are block triangular for
`ε` and for the opposite order.

## Main definitions

* `TauCeti.glCompactBlock`: the compact block as a Lie subalgebra.
* `TauCeti.glCompactBlockSingle`: a matrix unit `E a b` with `ε a = ε b` as an element of it.

## Main results

* `TauCeti.mem_glCompactBlock_iff`: membership in terms of the entries.
* `TauCeti.map_mem_of_mem_glCompactBlock_of_compact_stable`: a submodule of a representation that is
  stable under the compact matrix units is stable under the whole compact block.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {ε : n → Bool}

/-- The Lie algebra of matrices supported on the equal-sign blocks. -/
def glCompactBlock (ε : n → Bool) : LieSubalgebra R (Matrix n n R) :=
  lieSubalgebraOfSubalgebra R (Matrix n n R)
    (blockTriangularSubalgebra R R ε ⊓ blockTriangularSubalgebra R R (OrderDual.toDual ∘ ε))

/-- A matrix belongs to the compact block precisely when its opposite-sign entries vanish. -/
@[simp]
theorem mem_glCompactBlock_iff {A : Matrix n n R} :
    A ∈ glCompactBlock (R := R) ε ↔ ∀ i j, ε i ≠ ε j → A i j = 0 :=
  ⟨fun h _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun hlt ↦ h.2 hlt) (fun hgt ↦ h.1 hgt),
    fun h ↦ ⟨fun i j hij ↦ h i j (ne_of_gt hij), fun i j hij ↦ h i j (ne_of_lt hij)⟩⟩

/-- A compact-block matrix vanishes on every opposite-sign pair. -/
theorem glCompactBlock_apply_eq_zero (A : glCompactBlock (R := R) ε) {a b : n} (hab : ε a ≠ ε b) :
    (A : Matrix n n R) a b = 0 :=
  (mem_glCompactBlock_iff.mp A.property) a b hab

/-- A compact matrix unit, considered as an element of the compact-block Lie algebra. -/
def glCompactBlockSingle (ε : n → Bool) (a b : n) (hab : ε a = ε b) :
    glCompactBlock (R := R) ε :=
  ⟨single a b 1, mem_glCompactBlock_iff.mpr fun i j hij ↦
    single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact hij hab)⟩

/-- A compact matrix unit has the ordinary matrix unit as its underlying matrix. -/
@[simp]
theorem coe_glCompactBlockSingle (a b : n) (hab : ε a = ε b) :
    (glCompactBlockSingle (R := R) ε a b hab : Matrix n n R) = single a b 1 := (rfl)

/-- A submodule stable under every compact matrix unit is stable under every matrix in the
compact block. -/
theorem map_mem_of_mem_glCompactBlock_of_compact_stable {M : Type*} [AddCommGroup M] [Module R M]
    {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M} {S : Submodule R M}
    (hS : ∀ a b, ε a = ε b → ∀ y ∈ S, ρ (single a b 1) y ∈ S)
    {A : Matrix n n R} (hA : A ∈ glCompactBlock ε) {y : M} (hy : y ∈ S) : ρ A y ∈ S := by
  rw [matrix_eq_sum_single A]
  simp only [map_sum, LinearMap.sum_apply]
  refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ?_
  by_cases hij : ε i = ε j
  · rw [← mul_one (A i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (hS i j hij y hy)
  · rw [mem_glCompactBlock_iff.mp hA i j hij, Matrix.single_zero, map_zero, LinearMap.zero_apply]
    exact S.zero_mem

end TauCeti
