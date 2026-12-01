/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting incidences with translates

Summing the counts of selected points over all cyclic windows counts each point once
for each offset. The identity only uses that each translation permutes the points.
-/

public section

namespace Finset

/-- Over all translates of a finite family in a finite right-cancellative additive type,
each index of the family hits each point of `t` once. Repeated offsets count with multiplicity. -/
theorem sum_card_filter_add_mem_eq_mul_card {ι G : Type*} [Add G] [IsRightCancelAdd G]
    [Fintype G] [DecidableEq G] (s : Finset ι) (t : Finset G) (f : ι → G) :
    ∑ a : G, (s.filter fun i ↦ a + f i ∈ t).card = s.card * t.card := by
  have h (i : ι) : (∑ a : G, if a + f i ∈ t then (1 : ℕ) else 0) = t.card := by
    have hb := (add_left_injective (f i)).bijective_of_finite
    calc
      _ = ∑ a : G, if a ∈ t then (1 : ℕ) else 0 :=
        hb.sum_comp (fun a ↦ if a ∈ t then (1 : ℕ) else 0)
      _ = _ := by simp
  simp only [card_filter, sum_comm (s := univ), h, sum_const, Nat.nsmul_eq_mul]

/-- If every cyclic `l`-window contains at most `k` points of `s`, then `l · |s| ≤ n · k`.
Every point is counted in exactly `l` windows, including windows crossing the origin. -/
theorem mul_card_le_of_card_filter_cyclic_window_le {n l k : ℕ} (s : Finset (Fin n))
    (hl : l ≤ n)
    (h : ∀ a : Fin n, (univ.filter fun i : Fin l ↦ a + Fin.castLE hl i ∈ s).card ≤ k) :
    l * s.card ≤ n * k := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.eq_zero_of_le_zero hl]
  let : NeZero n := ⟨hn.ne'⟩
  calc
    l * s.card = ∑ a : Fin n, (univ.filter fun i : Fin l ↦ a + Fin.castLE hl i ∈ s).card := by
      simpa only [card_univ, Fintype.card_fin] using
        (univ.sum_card_filter_add_mem_eq_mul_card s (Fin.castLE hl)).symm
    _ ≤ ∑ _ : Fin n, k := sum_le_sum fun a _ ↦ h a
    _ = n * k := by simp

end Finset
