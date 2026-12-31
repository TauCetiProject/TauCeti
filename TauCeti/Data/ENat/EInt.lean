/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.WithBotTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Extended natural numbers with bottom as extended integers

Krull dimensions take values in `WithBot ℕ∞`. Dimensions of algebraic stacks may be negative, and
take values in `EInt = WithBot (WithTop ℤ)`. This file embeds the first type into the second by
`ENat.WithBot.toEInt`, an additive map which is an order embedding and preserves suprema.

## Main declarations

* `ENat.WithBot.toEInt`: the embedding `WithBot ℕ∞ → EInt`.
* `ENat.WithBot.toEInt_add`, `ENat.WithBot.toEInt_le_toEInt`: it preserves sums and the order.
* `ENat.WithBot.coe_add_intCast_natCast`: adding a natural number commutes with the coercion of
  `ℤ ∪ {∞}` to the extended integers.
* `ENat.WithBot.toEInt_iSup`: it preserves suprema.
* `WithBotTop.coe_add`, `WithBotTop.coe_zero`: the coercion to `WithBotTop ι` preserves sums and
  zero.
* `WithBotTop.add_intCast_neg_cancel_right`: adding an integer can be undone.
* `WithBotTop.iSup_add_intCast`: adding an integer preserves suprema of extended integers.
-/

public section

namespace WithBotTop

/-- The coercion `ι → WithBotTop ι` preserves sums. -/
@[simp]
theorem coe_add {ι : Type*} [Add ι] (a b : ι) : ((a + b : ι) : WithBotTop ι) = a + b := (rfl)

/-- The coercion `ι → WithBotTop ι` preserves zero. -/
@[simp]
theorem coe_zero {ι : Type*} [Zero ι] : ((0 : ι) : WithBotTop ι) = 0 := (rfl)

/-- Adding an integer to an extended integer and subtracting it again. -/
theorem add_intCast_neg_cancel_right (e : EInt) (n : ℤ) :
    e + (n : EInt) + ((-n : ℤ) : EInt) = e := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

/-- Adding an integer preserves suprema of extended integers. -/
theorem iSup_add_intCast {ι : Sort*} (e : ι → EInt) (n : ℤ) :
    (⨆ i, e i) + (n : EInt) = ⨆ i, (e i + (n : EInt)) := by
  -- Adding `n` is left adjoint to adding `-n`.
  have h : GaloisConnection (fun a : EInt ↦ a + (n : EInt)) (fun a ↦ a + ((-n : ℤ) : EInt)) := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← add_intCast_neg_cancel_right a n]
      exact add_le_add_left h _
    · have hb := add_intCast_neg_cancel_right b (-n)
      rw [neg_neg] at hb
      rw [← hb]
      exact add_le_add_left h _
  exact h.l_iSup

end WithBotTop

namespace ENat.WithBot

/-- The embedding of `WithBot ℕ∞` into the extended integers. -/
def toEInt (d : WithBot ℕ∞) : EInt :=
  d.map (ENat.map ((↑) : ℕ → ℤ))

/-- Unfolds the embedding to the maps of `WithBot` and `ℕ∞`. -/
theorem toEInt_def (d : WithBot ℕ∞) : toEInt d = d.map (ENat.map ((↑) : ℕ → ℤ)) := (rfl)

@[simp]
theorem toEInt_bot : toEInt ⊥ = ⊥ := (rfl)

@[simp]
theorem toEInt_top : toEInt ⊤ = ⊤ := (rfl)

@[simp]
theorem toEInt_natCast (n : ℕ) : toEInt n = ((n : ℤ) : EInt) := (rfl)

/-- On natural numbers the embedding is the composite of the coercions to `ℤ`, `ℤ ∪ {∞}` and the
extended integers. -/
theorem toEInt_natCast_eq_coe_coe (n : ℕ) :
    toEInt n = (((n : ℤ) : WithTop ℤ) : EInt) := (rfl)

/-- On extended natural numbers the embedding is the map `ℕ∞ → ℤ ∪ {∞}`. -/
@[simp]
theorem toEInt_coe_enat (n : ℕ∞) :
    toEInt n = ((n.map ((↑) : ℕ → ℤ) : WithTop ℤ) : EInt) := (rfl)

@[simp]
theorem toEInt_zero : toEInt 0 = 0 := (rfl)

@[simp]
theorem toEInt_one : toEInt 1 = 1 := (rfl)

@[simp]
theorem toEInt_ofNat (n : ℕ) [n.AtLeastTwo] : toEInt ofNat(n) = ofNat(n) := (rfl)

@[simp]
theorem toEInt_add (d e : WithBot ℕ∞) : toEInt (d + e) = toEInt d + toEInt e := by
  -- The map `ENat.map` of the cast is the function of an additive map, so `WithBot.map_add`
  -- applies.
  have h : ENat.map ((↑) : ℕ → ℤ) = (Nat.castAddMonoidHom ℤ).ENatMap := by
    rw [AddMonoidHom.ENatMap_apply, Nat.coe_castAddMonoidHom]
  simp_rw [toEInt_def, h]
  exact WithBot.map_add _ d e

/-- Adding a natural number in `ℤ ∪ {∞}` and in the extended integers. -/
theorem coe_add_intCast_natCast (d : WithTop ℤ) (n : ℕ) :
    ((d + ((n : ℤ) : WithTop ℤ) : WithTop ℤ) : EInt) = (d : EInt) + toEInt n := by
  rw [toEInt_natCast_eq_coe_coe, WithBot.coe_add]

@[simp]
theorem toEInt_le_toEInt {d e : WithBot ℕ∞} : toEInt d ≤ toEInt e ↔ d ≤ e :=
  WithBot.map_le_map_iff _ ENat.map_natCast_strictMono.le_iff_le

theorem toEInt_strictMono : StrictMono toEInt :=
  strictMono_of_le_iff_le fun _ _ ↦ toEInt_le_toEInt.symm

@[simp]
theorem toEInt_lt_toEInt {d e : WithBot ℕ∞} : toEInt d < toEInt e ↔ d < e :=
  toEInt_strictMono.lt_iff_lt

theorem toEInt_injective : Function.Injective toEInt :=
  toEInt_strictMono.injective

@[simp]
theorem toEInt_inj {d e : WithBot ℕ∞} : toEInt d = toEInt e ↔ d = e :=
  toEInt_injective.eq_iff

@[simp]
theorem toEInt_eq_bot_iff {d : WithBot ℕ∞} : toEInt d = ⊥ ↔ d = ⊥ := by
  rw [← toEInt_bot, toEInt_inj]

@[simp]
theorem toEInt_eq_top_iff {d : WithBot ℕ∞} : toEInt d = ⊤ ↔ d = ⊤ := by
  rw [← toEInt_top, toEInt_inj]

/-- The embedding has an upper adjoint, sending negative integers to bottom. -/
private theorem exists_forall_toEInt_le_iff (e : EInt) :
    ∃ e' : WithBot ℕ∞, ∀ d, toEInt d ≤ e ↔ d ≤ e' := by
  cases e using WithBotTop.rec with
  | bot => exact ⟨⊥, fun d ↦ by rw [← toEInt_bot, toEInt_le_toEInt]⟩
  | top => exact ⟨⊤, fun d ↦ by rw [← toEInt_top, toEInt_le_toEInt]⟩
  | coe n =>
    obtain hn | hn := lt_or_ge n 0
    · refine ⟨⊥, fun d ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · by_contra hd
        have h0 : ((0 : ℕ) : WithBot ℕ∞) ≤ d := by
          obtain ⟨d, rfl⟩ := WithBot.ne_bot_iff_exists.1 fun h ↦ hd h.le
          exact WithBot.coe_le_coe.2 zero_le
        have h' := (toEInt_le_toEInt.2 h0).trans h
        rw [toEInt_natCast, WithBotTop.coe_le_coe] at h'
        exact hn.not_ge h'
      · rw [le_bot_iff.1 h, toEInt_bot]
        exact bot_le
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact ⟨m, fun d ↦ by rw [← toEInt_natCast, toEInt_le_toEInt]⟩

/-- The embedding of `WithBot ℕ∞` into the extended integers preserves suprema. -/
theorem toEInt_iSup {ι : Sort*} (d : ι → WithBot ℕ∞) : toEInt (⨆ i, d i) = ⨆ i, toEInt (d i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ toEInt_le_toEInt.2 (le_iSup d i))
  obtain ⟨e, he⟩ := exists_forall_toEInt_le_iff (⨆ i, toEInt (d i))
  exact (he _).2 (iSup_le fun i ↦ (he _).1 (le_iSup (fun i ↦ toEInt (d i)) i))

end ENat.WithBot
