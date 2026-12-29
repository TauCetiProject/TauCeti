/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
import TauCeti.Order.ModularLattice.Atomistic
import TauCeti.Order.ModularLattice.Basic

/-!
# Heights in upper modular lattices

In an upper modular (semimodular) lattice, the height of an element rises by exactly one along every
cover, so in the finite case the height is a rank function. This is a form of the Jordan–Dedekind
chain condition, and follows from the additivity of Krull dimension on intervals. It needs no
finiteness: the statements are equations in `ℕ∞`, whose two sides may be infinite.

In particular, joining an atom to an element that does not lie above it raises the height by one.

## Main results

* `CovBy.height_eq_add_one_of_isUpperModularLattice`: if `x ⋖ y` in an upper modular lattice,
  then the height of `y` is the height of `x` plus one.
* `IsAtom.height_sup`: the height of `a ⊔ x` for an atom `a` not below `x`.

## References

* G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967), Chapter II
  (the Jordan–Dedekind chain condition in semimodular lattices).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3, Proposition 3.3.2.
-/

public section

open Order Set

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] {a x y : L}

/-- In an upper modular lattice, the height rises by exactly one along every cover. Both heights may
be infinite. -/
theorem CovBy.height_eq_add_one_of_isUpperModularLattice (h : x ⋖ y) :
    height y = height x + 1 := by
  by_cases htop : height x = ⊤
  · rw [htop, top_add, ← top_le_iff, ← htop]
    exact height_mono h.le
  -- As the height of `x` is finite, there is a minimal element below `x`, which is the least one.
  have : FiniteDimensionalOrder (Iic x) := finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.2
    ⟨krullDim_ne_bot_iff.2 inferInstance, by
      rw [← height_eq_krullDim_Iic]; exact WithBot.coe_injective.ne htop⟩
  have := FiniteDimensionalOrder.wellFoundedLT (α := Iic x)
  obtain ⟨m, hm⟩ := exists_minimal_of_wellFoundedLT (fun _ : Iic x ↦ True) ⟨⟨x, le_rfl⟩, trivial⟩
  have hbot : IsBot (m : L) := IsMin.isBot fun c hc ↦
    (minimal_true.1 hm) (b := ⟨c, hc.trans m.property⟩) hc
  have hIic (z : L) : Icc (m : L) z = Iic z := by simp [← Ici_inter_Iic, hbot.Ici_eq]
  have key := h.krullDim_Icc_right_eq_add_one m.property
  rw [hIic, hIic, ← height_eq_krullDim_Iic, ← height_eq_krullDim_Iic] at key
  exact_mod_cast key

/-- In an upper modular lattice, joining an atom `a` to an element `x` that does not lie above `a`
raises the height by one. -/
theorem IsAtom.height_sup [OrderBot L] (ha : IsAtom a) (hax : ¬a ≤ x) :
    height (a ⊔ x) = height x + 1 :=
  (ha.covBy_sup_iff.2 hax).height_eq_add_one_of_isUpperModularLattice
