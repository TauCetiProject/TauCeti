/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate

/-!
# Non-interleaving endpoint pairs in cyclic intervals

This file defines the `TauCeti.Grid.Noninterleaving` relation on pairs of endpoints in `Fin n`
(used to express the commutation-move hypothesis for rows and columns of a grid diagram) and
records its symmetry, reversal, adjacent-pair, and closed-arc exclusion properties.

## Main definitions

* `TauCeti.Grid.Noninterleaving`: two endpoint pairs lie on the same cyclic side of each other.

## Main results

* `TauCeti.Grid.noninterleaving_self`, `TauCeti.Grid.noninterleaving_comm`: reflexivity and
  symmetry of the non-interleaving relation.
* `TauCeti.Grid.noninterleaving_of_eq_finRotate`, `TauCeti.Grid.noninterleaving_of_finRotate_eq`:
  an endpoint pair of two cyclically adjacent points is non-interleaving with every endpoint pair
  that avoids its endpoints suitably.
* `TauCeti.Grid.noninterleaving_rev`: non-interleaving is preserved by reversing every endpoint
  with `Fin.rev`, exchanging the two endpoints within each pair.
* `TauCeti.Grid.notMem_cIco_of_noninterleaving`: cyclic-order exclusion for non-interleaving
  distinct endpoint pairs on opposite closed arcs.
-/

public section

namespace TauCeti

namespace Grid

variable {n : ℕ}

/-- Two oriented cyclic intervals have non-interleaving endpoint pairs.

The endpoints `a₀`, `a₁` lie on the same side of the pair `b₀`, `b₁`, and conversely. The arcs are
open and oriented, so a shared endpoint `a₁ = b₀` is accepted only when `a₀` is not in the arc from
`b₀` to `b₁`, which depends on the orientation. -/
@[expose] def Noninterleaving (a₀ a₁ b₀ b₁ : Fin n) : Prop :=
  (a₀ ∈ cIoo b₀ b₁ ↔ a₁ ∈ cIoo b₀ b₁) ∧
    (b₀ ∈ cIoo a₀ a₁ ↔ b₁ ∈ cIoo a₀ a₁)

/-- The defining endpoint-side conditions for `Grid.Noninterleaving`. -/
theorem noninterleaving_iff (a₀ a₁ b₀ b₁ : Fin n) :
    Noninterleaving a₀ a₁ b₀ b₁ ↔
      (a₀ ∈ cIoo b₀ b₁ ↔ a₁ ∈ cIoo b₀ b₁) ∧
        (b₀ ∈ cIoo a₀ a₁ ↔ b₁ ∈ cIoo a₀ a₁) :=
  Iff.rfl

/-- An endpoint pair is non-interleaving with itself. -/
@[simp]
theorem noninterleaving_self (a₀ a₁ : Fin n) : Noninterleaving a₀ a₁ a₀ a₁ := by
  simp [Noninterleaving]

/-- Non-interleaving is symmetric in the two endpoint pairs. -/
theorem noninterleaving_comm {a₀ a₁ b₀ b₁ : Fin n} :
    Noninterleaving a₀ a₁ b₀ b₁ ↔ Noninterleaving b₀ b₁ a₀ a₁ := by
  rw [Noninterleaving, Noninterleaving]
  exact and_comm

/-- An endpoint pair whose second point is the cyclic successor of its first is non-interleaving
with every endpoint pair whose first point avoids the first and whose second point avoids the
second. -/
theorem noninterleaving_of_eq_finRotate {a₀ a₁ b₀ b₁ : Fin n} (ha : a₁ = finRotate n a₀)
    (hb₀ : b₀ ≠ a₀) (hb₁ : b₁ ≠ a₁) : Noninterleaving a₀ a₁ b₀ b₁ := by
  subst ha
  refine ⟨(finRotate_mem_cIoo_iff hb₀ hb₁).symm, ?_⟩
  rw [cIoo_finRotate_eq_empty]
  simp

/-- An endpoint pair whose first point is the cyclic successor of its second is non-interleaving
with every endpoint pair disjoint from it. -/
theorem noninterleaving_of_finRotate_eq {a₀ a₁ b₀ b₁ : Fin n} (ha : a₀ = finRotate n a₁)
    (hb₀ : b₀ ≠ a₀) (hb₀' : b₀ ≠ a₁) (hb₁ : b₁ ≠ a₀) (hb₁' : b₁ ≠ a₁) :
    Noninterleaving a₀ a₁ b₀ b₁ := by
  subst ha
  refine ⟨finRotate_mem_cIoo_iff hb₀' hb₁, ?_⟩
  rw [mem_cIoo_finRotate_left_iff, mem_cIoo_finRotate_left_iff]
  exact ⟨fun _ ↦ ⟨hb₁', hb₁⟩, fun _ ↦ ⟨hb₀', hb₀⟩⟩

/-- Non-interleaving is preserved by reversing every endpoint with `Fin.rev`, with the cyclic
orientation reversal accounted for by exchanging the two endpoints within each pair. -/
theorem noninterleaving_rev (a₀ a₁ b₀ b₁ : Fin n) :
    Noninterleaving a₀.rev a₁.rev b₀.rev b₁.rev ↔ Noninterleaving a₁ a₀ b₁ b₀ := by
  rw [Noninterleaving, Noninterleaving]
  simp only [mem_cIoo_rev_rev]
  tauto

/-- Let the distinct points `c₀`, `c₁` lie on the closed arc from `b` to `a` and the distinct
points `d₀`, `d₁` on the closed arc from `a` to `b`. If the pairs do not interleave and `a ≠ d₁`,
then `d₀` is not on the half-open arc from `c₁` to `a`. -/
theorem notMem_cIco_of_noninterleaving {a b c₀ c₁ d₀ d₁ : Fin n}
    (hc₀ : c₀ ∈ insert a (cIco b a)) (hc₁ : c₁ ∈ insert a (cIco b a))
    (hd₀ : d₀ ∈ insert b (cIco a b)) (hd₁ : d₁ ∈ insert b (cIco a b))
    (hnon : Noninterleaving c₀ c₁ d₀ d₁) (hc : c₀ ≠ c₁) (hd : d₀ ≠ d₁) (ha : a ≠ d₁) :
    d₀ ∉ cIco c₁ a := by
  rw [noninterleaving_iff] at hnon
  simp only [Finset.mem_insert, mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

end Grid

end TauCeti
