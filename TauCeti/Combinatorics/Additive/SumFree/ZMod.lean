/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.SumFree.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic

/-!
# Sum-free intervals of residues

## Main results

* `TauCeti.isSumFree_image_natCast_Icc_of_lt`: the residues of `a, …, b` form a sum-free subset
  of `ZMod p` when `b < 2 * a` and `2 * b < p + a`.
-/

public section

open Finset

namespace TauCeti

/-- The residues of `a, …, b` form a sum-free subset of `ZMod p` when `b < 2 * a` and
`2 * b < p + a`. -/
theorem isSumFree_image_natCast_Icc_of_lt {p a b : ℕ} (hba : b < 2 * a) (hb : 2 * b < p + a) :
    (((Icc a b).image ((↑) : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p)).IsSumFree := by
  refine Set.isSumFree_iff.mpr fun x hx y hy hxy ↦ ?_
  simp only [coe_image, coe_Icc, Set.mem_image, Set.mem_Icc] at hx hy hxy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨w, hw, hwuv⟩ := hxy
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega)] at hwuv
  -- The sum `u + v` lies in `{2a, …, 2b}`; reduced modulo `p` it is either itself, above `b`,
  -- or `u + v - p ≤ 2b - p`, below `a`.
  rcases lt_or_ge (u + v) p with h | h
  · rw [Nat.mod_eq_of_lt h] at hwuv
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hwuv
    omega

end TauCeti
