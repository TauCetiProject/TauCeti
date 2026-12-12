/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.Algebra.Lie.Basic

/-!
# Complementary subalgebras inside a sum

Disjoint Lie subalgebras whose underlying submodules sum to a Lie subalgebra become
complementary inside it. This transports the Borel decompositions used by both the finite-type
and Kac–Moody triangular PBW constructions.
-/

public section

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {A B C : LieSubalgebra R L}

/-- Disjoint subalgebras summing to `C` are complementary when viewed inside `C`. -/
theorem isCompl_ofLe (hA : A ≤ C) (hB : B ≤ C)
    (hd : Disjoint A.toSubmodule B.toSubmodule)
    (hs : A.toSubmodule ⊔ B.toSubmodule = C.toSubmodule) :
    IsCompl (A.ofLe hA).toSubmodule (B.ofLe hB).toSubmodule := by
  rw [C.toSubmodule.mapIic.isCompl_iff, Set.Iic.isCompl_iff]
  simp only [Submodule.coe_mapIic_apply, LieSubalgebra.coe_ofLe,
    Submodule.map_subtype_range_inclusion]
  exact ⟨hd, hs⟩

/-- If an abelian subalgebra `A` normalizes `B`, brackets of elements of their vector-space
sum lie in `B`. -/
theorem lie_mem_of_mem_sup_of_mem_sup (B A : LieSubalgebra R L) [IsLieAbelian A]
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ⁅x, y⁆ ∈ B) {x y : L}
    (hx : x ∈ A.toSubmodule ⊔ B.toSubmodule)
    (hy : y ∈ A.toSubmodule ⊔ B.toSubmodule) : ⁅x, y⁆ ∈ B := by
  obtain ⟨h, hh, p, hp, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
  simp only [add_lie, lie_add, lie_eq_zero_of_mem hh hk, zero_add]
  rw [← lie_skew p k]
  exact add_mem (neg_mem (hAB k hk p hp)) (add_mem (hAB h hh q hq) (B.lie_mem hp hq))

end LieSubalgebra
