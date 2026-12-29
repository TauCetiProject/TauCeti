/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Dual
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Torsion
import TauCeti.Data.ZMod.MulCastHom

/-!
# Divisibility for the order of a cyclic-valued character group

## Main results

* `TauCeti.natCard_addMonoidHom_zmod_dvd`: the number of additive homomorphisms from `M` to
  `ZMod n` divides `Nat.card M`.
-/

public section

namespace TauCeti

/-- The order of the group of homomorphisms to `ZMod n` divides the order of the source.
Both orders are taken as `Nat.card`, which is zero for an infinite group. -/
theorem natCard_addMonoidHom_zmod_dvd (n : ℕ) (M : Type*) [AddCommGroup M] :
    Nat.card (M →+ ZMod n) ∣ Nat.card M := by
  rcases finite_or_infinite M with _ | _
  · rcases eq_or_ne n 0 with rfl | hn
    · let : Unique (M →+ ZMod 0) := uniqueOfSubsingleton 0
      rw [Nat.card_unique]
      exact one_dvd _
    · have hcard : Nat.card M ≠ 0 := Nat.card_pos.ne'
      let : NeZero (n * Nat.card M) := ⟨mul_ne_zero hn hcard⟩
      let i : ZMod n →+ ZMod (n * Nat.card M) := ZMod.mulCastHom (Nat.card M) rfl
      have hi : Function.Injective i := ZMod.mulCastHom_injective _ rfl hcard
      let postcomp : (M →+ ZMod n) →+ M →+ ZMod (n * Nat.card M) := AddMonoidHom.compHom i
      have hpostcomp : Function.Injective postcomp := by
        intro f g h
        ext x
        apply hi
        simpa only [postcomp, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply]
          using DFunLike.congr_fun h x
      have hann (x : M) : (n * Nat.card M) • x = 0 := by
        simp only [mul_nsmul, card_nsmul_eq_zero']
      rw [← natCard_addMonoidHom_zmod hann]
      exact AddSubgroup.card_dvd_of_injective postcomp hpostcomp
  · rw [Nat.card_eq_zero_of_infinite (α := M)]
    exact dvd_zero _

end TauCeti
