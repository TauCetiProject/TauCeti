/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Subalgebra

/-!
# Complementary subalgebras inside a sum

Disjoint Lie subalgebras whose underlying submodules sum to a Lie subalgebra become
complementary inside it. This transports the Borel decompositions used by both the finite-type
and Kac–Moody triangular PBW constructions.

The sum of a Lie subalgebra `𝔫` and an abelian subspace `𝔞` normalizing it is a Lie subalgebra,
`LieSubalgebra.supOfLieMem`, whose brackets lie in `𝔫`. It is the smallest Lie subalgebra containing
`𝔞` and `𝔫` (`LieSubalgebra.supOfLieMem_le_iff`), so it is the join `𝔞 ⊔ 𝔫` of Lie subalgebras when
`𝔞` is one (`LieSubalgebra.supOfLieMem_eq_sup`).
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

/-- If an abelian subspace `A` normalizes a Lie subalgebra `B`, brackets of elements of their
vector-space sum lie in `B`. -/
theorem lie_mem_of_mem_sup_of_mem_sup (B : LieSubalgebra R L) (A : Submodule R L)
    (hab : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ = 0) (hAB : ∀ x ∈ A, ∀ y ∈ B, ⁅x, y⁆ ∈ B) {x y : L}
    (hx : x ∈ A ⊔ B.toSubmodule) (hy : y ∈ A ⊔ B.toSubmodule) : ⁅x, y⁆ ∈ B := by
  obtain ⟨h, hh, p, hp, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
  simp only [add_lie, lie_add, hab h hh k hk, zero_add]
  rw [← lie_skew p k]
  exact add_mem (neg_mem (hAB k hk p hp)) (add_mem (hAB h hh q hq) (B.lie_mem hp hq))

/-- The sum `𝔞 + 𝔫` of a Lie subalgebra `𝔫` and an abelian subspace `𝔞` normalizing it, as a Lie
subalgebra. -/
def supOfLieMem (𝔞 : Submodule R L) (𝔫 : LieSubalgebra R L) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
    (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) : LieSubalgebra R L where
  toSubmodule := 𝔞 ⊔ 𝔫.toSubmodule
  lie_mem' hx hy := Submodule.mem_sup_right (𝔫.lie_mem_of_mem_sup_of_mem_sup 𝔞 hab h hx hy)

variable {𝔞 : Submodule R L} {𝔫 : LieSubalgebra R L} (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
  (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫)

@[simp]
theorem toSubmodule_supOfLieMem : (supOfLieMem 𝔞 𝔫 hab h).toSubmodule = 𝔞 ⊔ 𝔫.toSubmodule :=
  (rfl)

@[simp]
theorem mem_supOfLieMem {x : L} : x ∈ supOfLieMem 𝔞 𝔫 hab h ↔ x ∈ 𝔞 ⊔ 𝔫.toSubmodule := by
  rw [← mem_toSubmodule, toSubmodule_supOfLieMem]

/-- `𝔞` is contained in `𝔞 + 𝔫`. -/
theorem le_supOfLieMem_left : 𝔞 ≤ (supOfLieMem 𝔞 𝔫 hab h).toSubmodule :=
  le_sup_left.trans_eq (toSubmodule_supOfLieMem hab h).symm

/-- `𝔫` is contained in `𝔞 + 𝔫`. -/
theorem le_supOfLieMem_right : 𝔫 ≤ supOfLieMem 𝔞 𝔫 hab h :=
  fun _ hx ↦ (mem_supOfLieMem hab h).2 (Submodule.mem_sup_right hx)

/-- `𝔞 + 𝔫` is the smallest Lie subalgebra containing `𝔞` and `𝔫`. -/
@[simp]
theorem supOfLieMem_le_iff {C : LieSubalgebra R L} :
    supOfLieMem 𝔞 𝔫 hab h ≤ C ↔ 𝔞 ≤ C.toSubmodule ∧ 𝔫 ≤ C := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_supOfLieMem, sup_le_iff,
    toSubmodule_le_toSubmodule]

/-- For an abelian Lie subalgebra `A` normalizing `𝔫`, the sum `A + 𝔫` is the join `A ⊔ 𝔫` in the
lattice of Lie subalgebras. -/
theorem supOfLieMem_eq_sup (hab : ∀ x ∈ A.toSubmodule, ∀ y ∈ A.toSubmodule, ⁅x, y⁆ = 0)
    (h : ∀ x ∈ A.toSubmodule, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫) :
    supOfLieMem A.toSubmodule 𝔫 hab h = A ⊔ 𝔫 :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [supOfLieMem_le_iff, toSubmodule_le_toSubmodule, sup_le_iff]

/-- `[𝔞 + 𝔫, 𝔞 + 𝔫] ⊆ 𝔫`. -/
theorem lie_mem_of_mem_supOfLieMem {x y : L} (hx : x ∈ supOfLieMem 𝔞 𝔫 hab h)
    (hy : y ∈ supOfLieMem 𝔞 𝔫 hab h) : ⁅x, y⁆ ∈ 𝔫 :=
  𝔫.lie_mem_of_mem_sup_of_mem_sup 𝔞 hab h ((mem_supOfLieMem hab h).1 hx)
    ((mem_supOfLieMem hab h).1 hy)

end LieSubalgebra
