/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Order and the real part of extended reals

`EReal.abs_le_abs_toReal_add_abs` bounds a real number squeezed between an extended real `a ≠ ⊥`
and a real `M`: it satisfies `|b| ≤ |a.toReal| + |M|`. This is the domination used to pass
integrals of approximations from above of a function with values in `[-∞, ∞)` to the limit.

`EReal.image_coe_preimage_Ioo` says that every open interval of `EReal` is the image of the set of
real numbers in it, whatever its ends are; Mathlib's `EReal.image_coe_Ioo` and its variants treat
real and infinite ends one at a time.

`EReal.strictMono_rec` says that a strictly increasing function on `ℝ`, extended to `EReal` by a
strict lower bound at `⊥` and a strict upper bound at `⊤`, is strictly increasing.

`Set.OrdConnected.image_realToEReal` says that the image in `EReal` of an order-connected set of
real numbers is order-connected.

`EReal.iUnion_inter_setOf_le_natCast` exhausts a set on which an extended-real function is finite
by its natural-number sublevels.
-/

public section

namespace EReal

open Set

/-- A real `b` between an extended real `a ≠ ⊥` and a real `M` satisfies
`|b| ≤ |a.toReal| + |M|`. -/
theorem abs_le_abs_toReal_add_abs {a : EReal} {b M : ℝ} (ha : a ≠ ⊥) (hab : a ≤ b)
    (hbM : b ≤ M) : |b| ≤ |a.toReal| + |M| := by
  rw [← coe_toReal (ne_top_of_le_ne_top (coe_ne_top b) hab) ha, EReal.coe_le_coe_iff] at hab
  exact (abs_le_max_abs_abs hab hbM).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- An open interval of `EReal` contains neither `⊥` nor `⊤`, so it is the image of the set of real
numbers in it. -/
theorem image_coe_preimage_Ioo (a b : EReal) :
    Real.toEReal '' (Real.toEReal ⁻¹' Ioo a b) = Ioo a b :=
  image_preimage_eq_of_subset <| range_coe_eq_Ioo ▸ Ioo_subset_Ioo bot_le le_top

/-- A strictly increasing function `f` on `ℝ` with values strictly between `a` and `b` extends to a
strictly increasing function on `EReal` with the values `a` at `⊥` and `b` at `⊤`. -/
theorem strictMono_rec {α : Type*} [Preorder α] {f : ℝ → α} {a b : α} (hf : StrictMono f)
    (ha : ∀ x, a < f x) (hb : ∀ x, f x < b) :
    StrictMono fun d : EReal ↦ (EReal.rec a f b d : α) := by
  intro d e h
  induction d with
  | top => exact absurd h not_top_lt
  | bot =>
    induction e with
    | bot => exact absurd h (lt_irrefl _)
    | top => exact (ha 0).trans (hb 0)
    | coe y => exact ha y
  | coe x =>
    induction e with
    | bot => exact absurd h not_lt_bot
    | top => exact hb x
    | coe y => exact hf (EReal.coe_lt_coe_iff.1 h)

/-- The natural-number sublevels of an extended-real function exhaust any set on which it is
finite. -/
theorem iUnion_inter_setOf_le_natCast {X : Type*} {V : X → EReal} {K : Set X}
    (hK : K ⊆ {x | V x < ⊤}) : (⋃ n : ℕ, K ∩ {x | V x ≤ (n : EReal)}) = K := by
  apply (Set.iUnion_subset fun _ ↦ Set.inter_subset_left).antisymm
  intro x hx
  have htop := hK hx
  induction hval : V x using EReal.rec with
  | bot => exact Set.mem_iUnion.mpr ⟨0, hx, by simp [hval]⟩
  | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hn' : (r : EReal) ≤ (n : EReal) := by exact_mod_cast hn.le
      exact Set.mem_iUnion.mpr ⟨n, hx, by simpa [hval] using hn'⟩
  | top => simp [hval] at htop

end EReal

/-- The image in `EReal` of an order-connected set of real numbers is order-connected. -/
theorem Set.OrdConnected.image_realToEReal {s : Set ℝ} (hs : s.OrdConnected) :
    (Real.toEReal '' s).OrdConnected := by
  rw [← EReal.coe_orderEmbedding]
  exact EReal.orderEmbedding.ordConnected_image
    (by rw [EReal.coe_orderEmbedding, EReal.range_coe_eq_Ioo]; exact Set.ordConnected_Ioo) hs
