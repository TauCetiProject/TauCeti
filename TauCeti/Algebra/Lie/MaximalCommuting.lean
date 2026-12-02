/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic

import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Zorn

/-!
# Maximal commutative subspaces of a Lie algebra

A subspace `t` of a Lie algebra `L` is a **maximal commutative subspace** when its elements
commute with each other and every element of `L` commuting with all of `t` lies in `t`. For the
Lie algebra of a compact Lie group these are the Lie algebras of the maximal tori. More
generally, a submodule `𝔱` of a submodule `S` is a *maximal abelian subspace* of `S` when it is
maximal among the submodules of `S` on which the bracket vanishes; the maximal commutative
subspaces are the maximal abelian subspaces of `⊤`.

## Main definitions

* `Submodule.IsMaximalAbelianIn`: `𝔱` is maximal among the abelian subspaces of a submodule `S`.

## Main results

* `Submodule.IsMaximalAbelianIn.mk`, `Submodule.IsMaximalAbelianIn.le_of_ge`: constructing a
  maximal abelian subspace of `S`, and its maximality.
* `Submodule.IsMaximalAbelianIn.mem_of_forall_lie_eq_zero`,
  `Submodule.exists_isMaximalAbelianIn_ge`: a maximal abelian subspace of `S` is its own
  centralizer in `S`, and every abelian subspace of `S` lies in a maximal one.
* `Submodule.IsMaximalAbelianIn.eq_bot_iff`: a maximal abelian subspace of `S` is zero exactly
  when `S` is.
* `TauCeti.exists_maximal_commuting_submodule`: every Lie algebra has a maximal commutative
  subspace.
-/

public section

namespace Submodule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {x y : L}

/-! ### Maximal abelian subspaces of a submodule -/

/-- A maximal abelian subspace of `S`: a submodule `𝔱` of `S` on which the bracket vanishes,
maximal under inclusion among such submodules. -/
def IsMaximalAbelianIn (𝔱 S : Submodule R L) : Prop :=
  Maximal (fun 𝔟 : Submodule R L ↦ 𝔟 ≤ S ∧ ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) 𝔱

/-- `IsMaximalAbelianIn` is maximality among the abelian submodules of `S`. -/
theorem isMaximalAbelianIn_iff_maximal {𝔱 S : Submodule R L} :
    𝔱.IsMaximalAbelianIn S ↔
      Maximal (fun 𝔟 : Submodule R L ↦ 𝔟 ≤ S ∧ ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) 𝔱 :=
  Iff.rfl

namespace IsMaximalAbelianIn

variable {𝔱 S : Submodule R L}

/-- A submodule `𝔱` of `S` on which the bracket vanishes, and which contains every abelian
submodule of `S` containing it, is a maximal abelian subspace of `S`. -/
theorem mk (h𝔱 : 𝔱 ≤ S) (hab : ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, ⁅x, y⁆ = 0)
    (hmax : ∀ ⦃𝔟 : Submodule R L⦄, 𝔟 ≤ S → (∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) → 𝔱 ≤ 𝔟 → 𝔟 ≤ 𝔱) :
    𝔱.IsMaximalAbelianIn S :=
  ⟨⟨h𝔱, hab⟩, fun _ h𝔟 ↦ hmax h𝔟.1 h𝔟.2⟩

theorem le (h𝔱 : 𝔱.IsMaximalAbelianIn S) : 𝔱 ≤ S :=
  Maximal.prop h𝔱 |>.1

theorem lie_eq_zero (h𝔱 : 𝔱.IsMaximalAbelianIn S) (hx : x ∈ 𝔱) (hy : y ∈ 𝔱) : ⁅x, y⁆ = 0 :=
  (Maximal.prop h𝔱).2 x hx y hy

/-- **Maximality**: an abelian submodule of `S` containing a maximal abelian subspace `𝔱` of `S`
lies in `𝔱`. -/
theorem le_of_ge (h𝔱 : 𝔱.IsMaximalAbelianIn S) {𝔟 : Submodule R L} (h𝔟 : 𝔟 ≤ S)
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) (hle : 𝔱 ≤ 𝔟) : 𝔟 ≤ 𝔱 :=
  Maximal.le_of_ge h𝔱 ⟨h𝔟, hab⟩ hle

/-- **`𝔱` is its own centralizer in `S`**: an element of `S` commuting with every element of a
maximal abelian subspace `𝔱` of `S` lies in `𝔱`. -/
theorem mem_of_forall_lie_eq_zero (h𝔱 : 𝔱.IsMaximalAbelianIn S) (hx : x ∈ S)
    (hcomm : ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : x ∈ 𝔱 := by
  -- `𝔱 + R x` is abelian and contained in `S`, so it equals `𝔱` by maximality.
  have hab : ∀ a ∈ 𝔱 ⊔ span R {x}, ∀ b ∈ 𝔱 ⊔ span R {x}, ⁅a, b⁆ = 0 := by
    intro a' ha' b' hb'
    obtain ⟨a, ha, z, hr, rfl⟩ := mem_sup.mp ha'
    obtain ⟨b, hb, w, hs, rfl⟩ := mem_sup.mp hb'
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hr
    obtain ⟨s, rfl⟩ := mem_span_singleton.mp hs
    simp only [add_lie, lie_add, smul_lie, lie_smul, h𝔱.lie_eq_zero ha hb, lie_self,
      hcomm a ha, hcomm b hb, ← lie_skew x b, neg_zero, smul_zero, add_zero]
  exact h𝔱.le_of_ge (sup_le h𝔱.le ((span_singleton_le_iff_mem _ _).mpr hx)) hab le_sup_left
    (mem_sup_right (mem_span_singleton_self x))

/-- A maximal abelian subspace of `S` is zero exactly when `S` is. -/
theorem eq_bot_iff (h𝔱 : 𝔱.IsMaximalAbelianIn S) : 𝔱 = ⊥ ↔ S = ⊥ := by
  refine ⟨fun h ↦ Submodule.eq_bot_iff _ |>.mpr fun x hx ↦ ?_, fun h ↦ le_bot_iff.mp (h ▸ h𝔱.le)⟩
  rw [← Submodule.mem_bot R, ← h]
  exact h𝔱.mem_of_forall_lie_eq_zero hx fun t ht ↦ by
    rw [h, mem_bot] at ht
    rw [ht, zero_lie]

end IsMaximalAbelianIn

/-- Every abelian subspace of `S` lies in a maximal one, by Zorn's lemma. -/
theorem exists_isMaximalAbelianIn_ge {𝔟 S : Submodule R L} (h𝔟 : 𝔟 ≤ S)
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) : ∃ 𝔱, 𝔟 ≤ 𝔱 ∧ 𝔱.IsMaximalAbelianIn S := by
  refine zorn_le_nonempty₀ {𝔠 | 𝔠 ≤ S ∧ ∀ x ∈ 𝔠, ∀ y ∈ 𝔠, ⁅x, y⁆ = 0}
    (fun c hc hchain 𝔠 h𝔠 ↦ ⟨sSup c, ⟨sSup_le fun 𝔡 h𝔡 ↦ (hc h𝔡).1, fun x hx y hy ↦ ?_⟩,
      fun _ ↦ le_sSup⟩) 𝔟 ⟨h𝔟, hab⟩
  -- The union of a chain of abelian subspaces is abelian: `x` and `y` lie in a common member.
  have hdir := hchain.directedOn
  obtain ⟨𝔡, h𝔡, hx⟩ := (mem_sSup_of_directed ⟨𝔠, h𝔠⟩ hdir).mp hx
  obtain ⟨𝔢, h𝔢, hy⟩ := (mem_sSup_of_directed ⟨𝔠, h𝔠⟩ hdir).mp hy
  obtain ⟨𝔣, h𝔣, h𝔡𝔣, h𝔢𝔣⟩ := hdir 𝔡 h𝔡 𝔢 h𝔢
  exact (hc h𝔣).2 x (h𝔡𝔣 hx) y (h𝔢𝔣 hy)

end Submodule

namespace TauCeti

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Every Lie algebra has a maximal commutative subspace** `t`: the elements of `t` commute with
each other, and every element commuting with all of `t` lies in `t`. -/
theorem exists_maximal_commuting_submodule :
    ∃ t : Submodule R L, (∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0) ∧
      ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t := by
  obtain ⟨t, -, ht⟩ :=
    Submodule.exists_isMaximalAbelianIn_ge (𝔟 := ⊥) (S := (⊤ : Submodule R L)) bot_le (by simp)
  exact ⟨t, fun a ha b hb ↦ ht.lie_eq_zero ha hb,
    fun z hz ↦ ht.mem_of_forall_lie_eq_zero trivial fun x hx ↦ hz ⟨x, hx⟩⟩

end TauCeti
