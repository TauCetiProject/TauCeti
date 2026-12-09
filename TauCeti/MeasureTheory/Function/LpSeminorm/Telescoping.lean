/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Algebra.BigOperators.Intervals.Telescoping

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

end TauCeti
