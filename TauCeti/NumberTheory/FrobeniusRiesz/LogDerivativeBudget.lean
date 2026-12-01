/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ZeroFreeBox
import TauCeti.NumberTheory.FrobeniusRiesz.AuxiliaryPrimeScales

/-!
# Logarithmic derivative budgets in the two auxiliary prime searches

The zero-free box estimate at `1` has coefficient arbitrarily close to `2 / δ` in front of
`log log Q`. At the heights used in the two searches, `log log Q` is bounded above by
`b * log Y` for every `b > ε / 5`. This gives the common budget `4 * log Y` for the pole
compensations of the selected twists, without a threshold depending on the character.

The two search scales and the common budget are from Levent Alpöge's `UpperTheory.Top.GChi`
in [`CharacterBoxes/Supply.lean`][supply].

[supply]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- For sufficiently large `Y`, the bound `4 * log Y` at `1` holds uniformly for all nonprincipal
Dirichlet characters admitting a zero-free box of width `δ` and a height between their level and
the second search's upper height. This includes the first search's height
`N * exp (Y ^ (ε / 5))`, which is smaller than the second. -/
theorem eventually_norm_logDeriv_one_le_four_log_of_auxiliary_box
    {ε δ : ℝ} (hε : 0 < ε) (hε₅ : ε < 5) (hδ : ε / 10 < δ) (N : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ {Q : ℝ}, (q : ℝ) ≤ Q →
          Q ≤ (N : ℝ) * exp (Y ^ (ε / 5)) * exp (Y ^ (ε / 5) * log Y ^ 2) →
          (∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ Q → χ.LFunction s ≠ 0) →
          ‖logDeriv χ.LFunction 1‖ ≤ 4 * log Y := by
  let d := min δ (1 / 2)
  have hd : ε / 10 < d := lt_min hδ (by linarith)
  have hd₀ : 0 < d := (by positivity : 0 < ε / 10).trans hd
  have hα : 0 < ε / 5 := by positivity
  -- Choose slack in both the box coefficient and the upper bound for the double logarithm.
  have hslack : 2 < 4 * d / (ε / 5) := (lt_div_iff₀ hα).2 (by linarith)
  obtain ⟨a, ha, ha'⟩ := exists_between hslack
  have had : 0 < a / d := div_pos (by linarith) hd₀
  have hmargin : ε / 5 < 4 / (a / d) := by
    apply (lt_div_iff₀ had).2
    rw [← mul_div_assoc, div_lt_iff₀ hd₀]
    simpa only [mul_comm] using (lt_div_iff₀ hα).1 ha'
  obtain ⟨b, hb, hb'⟩ := exists_between hmargin
  have hcoef : 0 < 4 - a / d * b := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ had).mp hb'
  obtain ⟨C, hC⟩ := exists_norm_logDeriv_one_le_log_log_of_zeroFree_box
    hd₀ (min_le_right _ _) (sub_pos.mpr ha)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine Eventually.of_forall fun _ {q} _ _ _ {Q} hq hQ _ ↦ ?_
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hQ₀ : Q ≤ 0 := by simpa only [Nat.cast_zero, zero_mul] using hQ
    exact (hq₀.not_ge (hq.trans hQ₀)).elim
  filter_upwards [eventually_second_twist_selection_height hε hb hN,
    eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (C / (4 - a / d * b))]
    with Y hY hx hlog q _ χ hχ Q hq hQ hzero
  have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
  have hlogQ : 0 < log Q := log_pos (by linarith)
  have hloglog : log (log Q) ≤ b * log Y := by
    rw [← log_rpow (by positivity : 0 < Y)]
    exact log_le_log hlogQ
      ((log_le_log (by linarith : 0 < Q) hQ).trans hY.2.2)
  calc
    ‖logDeriv χ.LFunction 1‖ ≤ (2 + (a - 2)) / d * log (log Q) + C :=
      hC χ hχ hq fun s hs ↦ hzero s ((sub_le_sub_left (min_le_left _ _) 1).trans_lt hs)
    _ ≤ a / d * (b * log Y) + C := by
      rw [add_sub_cancel]
      gcongr
    _ ≤ 4 * log Y := by
      have h := (div_le_iff₀ hcoef).mp hlog
      linarith only [h, mul_assoc (a / d) b (log Y)]

end TauCeti
