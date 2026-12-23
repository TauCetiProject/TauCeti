/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Two-ended `Lᵖ` limits of telescoping sums over integer intervals

Let `x : ℤ → α → E` be a sequence of functions that converges in `Lᵖ` to `l` as the index tends
to `-∞` and to `u` as it tends to `+∞`. Then `l` plus the partial sums
`∑_{a < j ≤ b} (x j - x (j - 1))` of its backward differences converges to `u` in `Lᵖ` as
`a → -∞` and `b → +∞` independently (`TauCeti.tendsto_eLpNorm_add_sum_Ioc_sub_sub_one_sub`).

This is the norm counterpart of the pathwise statement `TauCeti.tendsto_sum_Ioc_sub_sub_one`. It
is stated with the seminorm `eLpNorm`, so it needs no measurability of the functions and holds for
every exponent `p`, including the quasi-normed range `0 < p < 1`, where the triangle inequality
holds up to the constant `ENNReal.LpAddConst p`.

If the increments `x b - x a` of a sequence indexed by a linear order are within `δ` of a fixed
`w` in `Lᵖ` whenever `a ≤ A` and `B ≤ b`, then cutting `x` off to the window `[A, B]`, that is
subtracting `x (min k B) - x (min k A)`, leaves a sequence all of whose increments are at most
`4 C² δ` in `Lᵖ`, where `C = ENNReal.LpAddConst p` (so `4 δ` for `1 ≤ p`)
(`TauCeti.eLpNorm_sub_window_sub_le`). This makes the window cutoffs of a sequence whose
increments converge in `Lᵖ` approximate it uniformly in its increments.
-/

public section

open MeasureTheory Filter Topology Finset

open scoped ENNReal

namespace TauCeti

/-- **Two-ended `Lᵖ` limit of a telescoping sum.** If `x j → l` in `Lᵖ` as `j → -∞` and
`x j → u` in `Lᵖ` as `j → +∞`, then `l + ∑_{a < j ≤ b} (x j - x (j - 1))` converges to `u` in
`Lᵖ` as `a → -∞` and `b → +∞` independently. -/
theorem tendsto_eLpNorm_add_sum_Ioc_sub_sub_one_sub {α E : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {x : ℤ → α → E} {l u : α → E}
    (hl : Tendsto (fun j ↦ eLpNorm (x j - l) p μ) atBot (𝓝 0))
    (hu : Tendsto (fun j ↦ eLpNorm (x j - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (l + ∑ j ∈ Ioc t.1 t.2, (x j - x (j - 1)) - u) p μ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  -- Once `a ≤ b` the sum telescopes, and the quasi-triangle inequality bounds the error by the
  -- two endpoint errors.
  have hbound : ∀ᶠ t : ℤ × ℤ in atBot ×ˢ atTop,
      eLpNorm (l + ∑ j ∈ Ioc t.1 t.2, (x j - x (j - 1)) - u) p μ ≤
        ENNReal.LpAddConst p * (eLpNorm (x t.2 - u) p μ + eLpNorm (x t.1 - l) p μ) := by
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot 0),
      tendsto_snd.eventually (eventually_ge_atTop 0)] with t ha hb
    have heq : l + ∑ j ∈ Ioc t.1 t.2, (x j - x (j - 1)) - u = (x t.2 - u) - (x t.1 - l) := by
      rw [sum_Ioc_sub_sub_one x (ha.trans hb)]
      abel
    rw [heq]
    exact eLpNorm_sub_le' p
  have hlim : Tendsto (fun t : ℤ × ℤ ↦
      ENNReal.LpAddConst p * (eLpNorm (x t.2 - u) p μ + eLpNorm (x t.1 - l) p μ))
      (atBot ×ˢ atTop) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((hu.comp tendsto_snd).add (hl.comp tendsto_fst))
      (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) hbound

/-- Let `x b - x a - w` be at most `δ` in `Lᵖ` whenever `a ≤ A` and `B ≤ b`. Then the difference
between `x` and its window cutoff `x (min k B) - x (min k A)` on `[A, B]` has all its increments at
most `4 C² δ` in `Lᵖ`, where `C = ENNReal.LpAddConst p` is the constant of the quasi-triangle
inequality (`C = 1` for `1 ≤ p`): up to the constant `x A`, it is `x j - x A` before the window,
`0` on it, and `x j - x B` after it. -/
theorem eLpNorm_sub_window_sub_le {ι α E : Type*} [LinearOrder ι] {m : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {x : ι → α → E} {A B : ι} (hAB : A ≤ B)
    {w : α → E} {δ : ℝ≥0∞} (hδ : ∀ a ≤ A, ∀ b, B ≤ b → eLpNorm (x b - x a - w) p μ ≤ δ)
    (a b : ι) :
    eLpNorm ((x - fun k ↦ x (min k B) - x (min k A)) b -
      (x - fun k ↦ x (min k B) - x (min k A)) a) p μ ≤ 4 * ENNReal.LpAddConst p ^ 2 * δ := by
  set h : ι → α → E := x - fun k ↦ x (min k B) - x (min k A)
  have hj (j : ι) : eLpNorm (h j - x A) p μ ≤ ENNReal.LpAddConst p * (δ + δ) := by
    rcases le_total j A with hjA | hAj
    · have he : h j - x A = (x B - x A - w) - (x B - x j - w) := by
        simp only [h, Pi.sub_apply, min_eq_left hjA, min_eq_left (hjA.trans hAB)]
        abel
      rw [he]
      exact (eLpNorm_sub_le' p).trans
        (by gcongr; exacts [hδ A le_rfl B le_rfl, hδ j hjA B le_rfl])
    rcases le_total j B with hjB | hBj
    · have he : h j - x A = 0 := by
        simp only [h, Pi.sub_apply, min_eq_left hjB, min_eq_right hAj]
        abel
      simp [he]
    · have he : h j - x A = (x j - x A - w) - (x B - x A - w) := by
        simp only [h, Pi.sub_apply, min_eq_right hBj, min_eq_right (hAB.trans hBj)]
        abel
      rw [he]
      exact (eLpNorm_sub_le' p).trans
        (by gcongr; exacts [hδ A le_rfl j hBj, hδ A le_rfl B le_rfl])
  rw [← sub_sub_sub_cancel_right (h b) (h a) (x A)]
  calc _ ≤ ENNReal.LpAddConst p * (eLpNorm (h b - x A) p μ + eLpNorm (h a - x A) p μ) :=
        eLpNorm_sub_le' p
    _ ≤ ENNReal.LpAddConst p *
          (ENNReal.LpAddConst p * (δ + δ) + ENNReal.LpAddConst p * (δ + δ)) := by
        gcongr <;> exact hj _
    _ = 4 * ENNReal.LpAddConst p ^ 2 * δ := by ring

end TauCeti
