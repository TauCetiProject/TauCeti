/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Birkhoff
public import TauCeti.Order.UpperLower.WellFounded
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Interval.Set.Nat

/-!
# Failure of finitary Birkhoff representation for the natural numbers with a top

The finite lower sets of `ℕ` are its finite initial segments. Adjoining a greatest element
does not change their order type, since a lower set containing that element is infinite.
Both Birkhoff constructions applied to `WithTop ℕ` therefore lose the top element.
-/

public section

namespace TauCeti.Examples

-- The inverse takes n to the first n natural numbers.
example (n : ℕ) : ((finiteLowerSets.orderIsoNat ℕ).symm n : LowerSet ℕ) = LowerSet.Iio n := by
  let s : finiteLowerSets ℕ := ⟨LowerSet.Iio n, mem_finiteLowerSets.2 (Set.finite_Iio_nat n)⟩
  have hs : finiteLowerSets.orderIsoNat ℕ s = n := by simp [s]
  exact congrArg Subtype.val ((finiteLowerSets.orderIsoNat ℕ).symm_apply_eq.2 hs.symm)

example : (⊤ : LowerSet ℕ) ∉ finiteLowerSets ℕ := by simp [Set.infinite_univ]

local instance : Infinite (WithTop ℕ) := .of_injective _ WithTop.coe_injective

example : Nonempty (finiteLowerSets (WithTop ℕ) ≃o ℕ) :=
  ⟨finiteLowerSets.orderIsoNat _⟩

-- The nonempty finite initial segments correspond to the positive integers.
example : Nonempty ({s : finiteLowerSets (WithTop ℕ) // SupIrred s} ≃o ℕ) := by
  let e := finiteLowerSets.orderIsoNat (WithTop ℕ)
  have h (s : finiteLowerSets (WithTop ℕ)) : SupIrred s ↔ 0 < e s := by
    rw [supIrred_iff_not_isMin, ← e.isMin_apply, isMin_iff_eq_bot, Nat.bot_eq_zero,
      Nat.pos_iff_ne_zero]
  -- ℕ+ is by definition {n : ℕ // 0 < n} with the order inherited from ℕ,
  -- so subtypeEquiv h has the required target and e.le_iff_le compares the underlying values.
  let f : {s : finiteLowerSets (WithTop ℕ) // SupIrred s} ≃o ℕ+ :=
    { toEquiv := e.toEquiv.subtypeEquiv h
      map_rel_iff' := e.le_iff_le }
  exact ⟨f.trans OrderIso.pnatIsoNat⟩

example : ¬ Nonempty (WithTop ℕ ≃o {s : finiteLowerSets (WithTop ℕ) // SupIrred s}) := by
  rw [nonempty_orderIsoSupIrredFiniteLowerSets_iff]
  intro h
  exact Set.infinite_univ (α := WithTop ℕ) (by simpa using h ⊤)

-- In the other direction the sup-irreducibles are the positive integers together with top.
example (x : WithTop ℕ) : SupIrred x ↔ x ≠ 0 := by
  simp [isMin_iff_eq_bot]

example : Nonempty (finiteLowerSets {a : WithTop ℕ // SupIrred a} ≃o ℕ) := by
  have : Infinite {a : WithTop ℕ // SupIrred a} := by
    suffices h : {a : WithTop ℕ | SupIrred a}.Infinite from h.to_subtype
    apply Set.infinite_of_finite_compl
    simp [isMin_iff_eq_bot]
  exact ⟨finiteLowerSets.orderIsoNat _⟩

example : ¬ Nonempty (WithTop ℕ ≃o finiteLowerSets {a : WithTop ℕ // SupIrred a}) := by
  rw [nonempty_orderIsoFiniteLowerSetsSupIrred_iff]
  intro h
  exact Set.infinite_univ (α := WithTop ℕ) (by simpa using h ⊤)

end TauCeti.Examples
