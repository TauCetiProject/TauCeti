/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finitely many strict inequalities in a small parameter

Over a linearly ordered field, finitely many strict inequalities `ε * c i < d i` with `0 < d i`
hold for every small enough positive `ε` (`TauCeti.exists_pos_forall_mul_lt`). This is the
perturbation step of genericity arguments: a strict inequality that holds at `ε = 0` survives a
small perturbation. It follows from Mathlib's `Pi.exists_forall_pos_add_lt`.

`TauCeti.exists_pos_forall_pos_add_mul` also allows initial zeros with positive slope. Over any
linear order with a zero and no greatest element, `TauCeti.exists_pos_forall_of_forall_exists_pos`
combines finitely many conditions, each of which holds for all small positive `ε`.
-/

public section

namespace TauCeti

/-- If each of finitely many conditions holds for all small positive `ε`, then all of them hold
together for all small positive `ε`. -/
theorem exists_pos_forall_of_forall_exists_pos {α ι : Type*} [LinearOrder α] [Zero α]
    [NoMaxOrder α] [Finite ι] {p : ι → α → Prop}
    (h : ∀ i, ∃ δ : α, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → p i ε) :
    ∃ δ : α, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ i, p i ε := by
  choose d hd h using h
  obtain ⟨⟨δ, hδ⟩, hle⟩ := Finite.exists_ge fun i => (⟨d i, hd i⟩ : Set.Ioi (0 : α))
  exact ⟨δ, hδ, fun ε hε hεδ i => h i ε hε (hεδ.trans_le (hle i))⟩

variable {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Finite ι]

/-- Finitely many strict inequalities `ε * c i < d i` with `0 < d i` hold for all small positive
`ε`. -/
theorem exists_pos_forall_mul_lt (c : ι → 𝕜) {d : ι → 𝕜} (hd : ∀ i, 0 < d i) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ i, ε * c i < d i := by
  have hc (i : ι) : 0 < |c i| + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0)
    (y := fun i => d i / (|c i| + 1)) fun i => div_pos (hd i) (hc i)
  refine ⟨δ, hδ, fun ε hε hεδ i => ?_⟩
  have h1 : ε * (|c i| + 1) < d i := (lt_div_iff₀ (hc i)).1 (hεδ.trans (by simpa using h i))
  nlinarith [le_abs_self (c i)]

/-- A single positive step makes every affine function in a finite family positive
if it starts positive or starts at zero with positive slope. -/
theorem exists_pos_forall_pos_add_mul (b a : ι → 𝕜) :
    ∃ t : 𝕜, 0 < t ∧ ∀ i, (0 < b i ∨ b i = 0 ∧ 0 < a i) → 0 < b i + t * a i := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mul_lt (fun i : {i // 0 < b i} ↦ -a i)
    (d := fun i ↦ b i) (fun i ↦ i.property)
  obtain ⟨t, ht, htδ⟩ := exists_between hδ
  refine ⟨t, ht, fun i hi ↦ ?_⟩
  rcases hi with hi | ⟨hi, ha⟩
  · simpa only [mul_neg, sub_neg_eq_add] using sub_pos.mpr (h t ht htδ ⟨i, hi⟩)
  simpa only [hi, zero_add] using mul_pos ht ha

end TauCeti
