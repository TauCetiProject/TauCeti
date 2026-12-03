/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Factorial iterates of finite self-maps

The finite pigeonhole principle and `Nat.dvd_factorial` give
`Function.factorial_iterate_idempotent_of_card_le`. Divisibility of factorials then gives
`Function.factorial_iterate_eq_of_card_le`.
-/

public section

namespace Function

/-- If `n` bounds the cardinality of the finite type `X`, the `n!`-fold iterate of `f` is
idempotent under composition. -/
theorem factorial_iterate_idempotent_of_card_le {X : Type*} [Finite X] (f : X → X) {n : ℕ}
    (hn : Nat.card X ≤ n) : f^[n.factorial] ∘ f^[n.factorial] = f^[n.factorial] := by
  let _ : Fintype X := Fintype.ofFinite X
  funext x
  have hcard : Fintype.card X < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le hn
  have hrepeat : ∃ i j : Fin (n + 1), i < j ∧ f^[i.val] x = f^[j.val] x := by
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ f^[i.val] x) hcard
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hrepeat
  have hij' : i.val < j.val := Fin.lt_def.mp hij
  have hperiod : IsPeriodicPt f (j.val - i.val) (f^[i.val] x) := by
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij'.le]
    exact heq.symm
  have hdvd : j.val - i.val ∣ n.factorial :=
    Nat.dvd_factorial (Nat.sub_pos_of_lt hij') ((Nat.sub_le ..).trans (Nat.le_of_lt_succ j.isLt))
  have hi : i.val ≤ n.factorial := (Nat.le_of_lt_succ i.isLt).trans (Nat.self_le_factorial n)
  have hfixed : IsPeriodicPt f n.factorial (f^[n.factorial] x) := by
    simpa only [← iterate_add_apply, Nat.sub_add_cancel hi] using
      (hperiod.trans_dvd hdvd).apply_iterate (n.factorial - i.val)
  exact hfixed.isFixedPt

/-- Once `n` reaches the cardinality of the finite type `X`, the `n!`-fold iterate of `f`
agrees with the `|X|!`-fold iterate. -/
theorem factorial_iterate_eq_of_card_le {X : Type*} [Finite X] (f : X → X) {n : ℕ}
    (hn : Nat.card X ≤ n) : f^[n.factorial] = f^[(Nat.card X).factorial] := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hn
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.factorial_ne_zero] at hk
  | succ k =>
    rw [hk, iterate_mul]
    funext x
    rw [iterate_succ_apply]
    have hx : f^[(Nat.card X).factorial] (f^[(Nat.card X).factorial] x) =
        f^[(Nat.card X).factorial] x :=
      congrFun (factorial_iterate_idempotent_of_card_le f (le_refl (Nat.card X))) x
    exact iterate_fixed hx k

end Function
