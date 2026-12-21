/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Basic
import Mathlib.Data.Fintype.Lattice
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# One choice of constants for exponential bounds on finitely many ends

Bounds `h_{r,k}(s, t) ≤ C_r e^{-κ_r s}` for `s ≥ ρ_r`, holding along a filter in `k`, with rates
`κ_r > 0` and heights `ρ_r ≥ 0`, on the members `r` of a set `E` of a finite type, all hold with
one constant, one rate and one height: the largest constant `max C_r 0`, the slowest rate and the
largest height over `E`. These are, for instance, the exponential bounds on the ends of a punctured
surface that do not break, read in their end charts.

## Main results

* `TauCeti.exists_pos_eventually_le_mul_exp_of_ends`: the combination of finitely many such bounds
  into one.

It sits beside `TauCeti.exists_pos_eventually_forall_le_mul_exp`, which combines finitely many
bounds that hold for all large `s` with no filter in `k`, and
`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`, which merges the bounds on a neck and
beyond it with those on a set of ends, both in `TauCeti.Analysis.SpecialFunctions.Exp.Bounds`.
-/

public section

open Filter Set Real

namespace TauCeti

/-- **One choice of constants on finitely many ends.** Bounds `h_{r,k}(s, t) ≤ C_r e^{-κ_r s}` for
`s ≥ ρ_r`, with rates `κ_r > 0` and heights `ρ_r ≥ 0`, on every end `r` of a set `E` of ends of a
finite type, such as the bounds of `TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end` on the ends
of a punctured surface that do not break, all hold with one constant, one rate and one height: the
largest constant `max C_r 0`, the slowest rate and the largest height over `E`. -/
theorem exists_pos_eventually_le_mul_exp_of_ends {ι α : Type*} [Finite α] {l : Filter ι}
    {E : Set α} {h : α → ι → ℝ → ℝ → ℝ}
    (hB : ∀ r ∈ E, ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s)) := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨r₀⟩⟩
  · exact ⟨0, 1, one_pos, 0, le_rfl, fun r ↦ isEmptyElim r⟩
  cases nonempty_fintype α
  choose! CB κB hκB ρB hρB hB using hB
  -- The slowest rate, the largest constant and the largest height over the ends of `E`; the
  -- ends outside `E` contribute the neutral values `1` and `0`.
  have hne : (Finset.univ : Finset α).Nonempty := ⟨r₀, Finset.mem_univ _⟩
  set κ := Finset.univ.inf' hne fun r ↦ if r ∈ E then κB r else 1
  set C := Finset.univ.sup' hne fun r ↦ if r ∈ E then max (CB r) 0 else 0
  set ρ := Finset.univ.sup' hne fun r ↦ if r ∈ E then ρB r else 0
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).2 fun r _ ↦ by
    split_ifs with hr
    exacts [hκB r hr, one_pos]
  have hC : 0 ≤ C := (Finset.le_sup'_iff _).2 ⟨r₀, Finset.mem_univ _, by split_ifs <;> simp⟩
  have hρ : 0 ≤ ρ := (Finset.le_sup'_iff _).2 ⟨r₀, Finset.mem_univ _, by
    split_ifs with hr
    exacts [hρB _ hr, le_rfl]⟩
  refine ⟨C, κ, hκ, ρ, hρ, fun r hr ↦ ?_⟩
  have hκr : κ ≤ κB r := by
    simpa only [hr, ↓reduceIte] using Finset.inf'_le (fun r ↦ if r ∈ E then κB r else 1)
      (Finset.mem_univ r)
  have hCr : max (CB r) 0 ≤ C := by
    simpa only [hr, ↓reduceIte] using
      Finset.le_sup' (fun r ↦ if r ∈ E then max (CB r) 0 else 0) (Finset.mem_univ r)
  have hρr : ρB r ≤ ρ := by
    simpa only [hr, ↓reduceIte] using Finset.le_sup' (fun r ↦ if r ∈ E then ρB r else 0)
      (Finset.mem_univ r)
  filter_upwards [hB r hr] with k hk s hs t ht
  exact (hk s (hρr.trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
    ((le_max_left _ _).trans hCr) hC hκr ((hρB r hr).trans (hρr.trans hs)))

end TauCeti
