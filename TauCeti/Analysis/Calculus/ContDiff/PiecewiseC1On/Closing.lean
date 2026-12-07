/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Closing a piecewise-`C¹` arc through an open set

A piecewise-`C¹` arc `γ` on `[a, b]` whose end `γ b` is joined to its start `γ a` by a path in an
open set `U` closes up to a piecewise-`C¹` closed curve on `[a, b + 1]` that follows `γ` on `[a, b]`
and returns through `U` on `[b, b + 1]`
(`TauCeti.IsPiecewiseC1On.exists_isPiecewiseC1On_eqOn_mapsTo_of_joinedIn`). The return leg is a
smooth curve inside `U` (`JoinedIn.exists_contDiff_mapsTo`), run after `γ`.

Closing an arc this way, through the complement of a set the arc meets, is how winding numbers
detect that the two ends of the arc lie in different components of that complement.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {a b : ℝ} {U : Set E}

/-- **Closing a piecewise-`C¹` arc through an open set.** If `γ` is piecewise `C¹` on `[a, b]` and
its end `γ b` is joined to its start `γ a` by a path in an open set `U`, there is a piecewise-`C¹`
closed curve `Γ` on `[a, b + 1]` that agrees with `γ` on `[a, b]` and maps `[b, b + 1]` into `U`. -/
theorem IsPiecewiseC1On.exists_isPiecewiseC1On_eqOn_mapsTo_of_joinedIn (hγ : IsPiecewiseC1On γ a b)
    (hU : IsOpen U) (hj : JoinedIn U (γ b) (γ a)) :
    ∃ Γ : ℝ → E, IsPiecewiseC1On Γ a (b + 1) ∧ Γ a = Γ (b + 1) ∧ EqOn Γ γ (Icc a b) ∧
      MapsTo Γ (Icc b (b + 1)) U := by
  classical
  -- For `b < a` there is no arc to follow: the constant curve at `γ a ∈ U` is closed.
  rcases lt_or_ge b a with hba | hab
  · exact ⟨fun _ ↦ γ a, .of_contDiffOn contDiffOn_const, rfl,
      fun t ht ↦ absurd (ht.1.trans ht.2) hba.not_ge, fun _ _ ↦ hj.mem.2⟩
  obtain ⟨g, hg, hg0, hg1, hgU⟩ := hj.exists_contDiff_mapsTo hU
  -- `Γ` follows `γ` up to time `b`, then the smooth return `g`, shifted to start at time `b`.
  have hbb : b ≤ b + 1 := by linarith
  have hΓg : EqOn (fun t ↦ if t ≤ b then γ t else g (t - b)) (fun t ↦ g (t - b)) (Ici b) :=
    eqOn_ite_le_Ici (by simp [hg0])
  refine ⟨fun t ↦ if t ≤ b then γ t else g (t - b), hγ.if_le
    (.of_contDiffOn ((hg.of_le le_top).comp (contDiff_id.sub contDiff_const)).contDiffOn) hab hbb
    (by simp [hg0]), ?_, fun t ht ↦ ite_eq_left ht.2, fun t ht ↦ ?_⟩
  · dsimp only
    rw [ite_eq_left hab, ite_eq_right (by linarith : ¬ b + 1 ≤ b), add_sub_cancel_left, hg1]
  · rw [hΓg ht.1]
    exact hgU ⟨by linarith [ht.1], by linarith [ht.2]⟩

end TauCeti
