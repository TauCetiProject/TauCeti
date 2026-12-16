/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes of time for successive stages of a deformation

A deformation run in `m` successive stages uses, for its `i`-th stage, the change of time
`TauCeti.stageTime m i t = Real.smoothTransition (m * t - i)`, a smooth function of `t` running
from `0` to `1` while `t` runs from `i / m` to `(i + 1) / m`. Composing the stages with these
changes of time keeps the whole deformation smooth jointly in the time and the point.

At every time at most one stage time lies strictly between `0` and `1`: once a stage has started,
every earlier stage has finished (`TauCeti.stageTime_eq_one_of_ne_zero`). Joining two jointly
`C^n` families `A`, `B` of maps into a vector space, the first ending where the second begins, as
`A(σ₀(t)) + (B(σ₁(t)) - B(0))` for the stage times `σᵢ = stageTime 2 i` therefore gives a jointly
`C^n` family from `A 0` to `B 1` whose every map is one of the maps `A s` or `B s` with
`s ∈ [0, 1]` (`TauCeti.exists_contDiff_join_two`).

## Main declarations

* `TauCeti.stageTime m i`: the change of time of the `i`-th of `m` stages.
* `TauCeti.contDiff_stageTime`: it is smooth.
* `TauCeti.stageTime_mem_Icc`, `TauCeti.stageTime_zero`, `TauCeti.stageTime_one`: it takes values
  in `[0, 1]`, vanishes at time `0` and equals `1` at time `1` for `i < m`.
* `TauCeti.stageTime_eq_zero_of_le`, `TauCeti.stageTime_eq_one_of_le`: it is `0` before its
  stage and `1` after it.
* `TauCeti.stageTime_eq_one_of_ne_zero`: a stage has finished once the next one has started.
* `TauCeti.stageTime_three_cases`: the three cases for the times of three consecutive stages.
* `TauCeti.exists_contDiff_join_two`: two jointly `C^n` families, the first ending where the
  second begins, join into one jointly `C^n` family through maps of the two families.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The change of time of the `i`-th of `m` successive stages of a deformation, a smooth
function running from `0` to `1` while `t` runs from `i / m` to `(i + 1) / m`. -/
def stageTime (m i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (m * t - i)

/-- The defining formula of the change of time of a stage. -/
theorem stageTime_def (m i : ℕ) (t : ℝ) : stageTime m i t = Real.smoothTransition (m * t - i) :=
  (rfl)

theorem stageTime_mem_Icc (m i : ℕ) (t : ℝ) : stageTime m i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stageTime {n : ℕ∞} (m i : ℕ) : ContDiff ℝ n (stageTime m i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- A stage time is `0` before its stage starts. -/
theorem stageTime_eq_zero_of_le {m i : ℕ} {t : ℝ} (h : m * t ≤ i) : stageTime m i t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A stage time is `1` after its stage ends. -/
theorem stageTime_eq_one_of_le {m i : ℕ} {t : ℝ} (h : i + 1 ≤ m * t) : stageTime m i t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp]
theorem stageTime_zero (m i : ℕ) : stageTime m i 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

theorem stageTime_one {m i : ℕ} (hi : i < m) : stageTime m i 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    linarith)

/-- A stage has finished once the next one has started. -/
theorem stageTime_eq_one_of_ne_zero {m i : ℕ} {t : ℝ} (h : stageTime m (i + 1) t ≠ 0) :
    stageTime m i t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra hlt
  exact h (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))

/-- Of three consecutive stages, at every time either the last two have not started, or the
first has finished and the last has not started, or the first two have finished. -/
theorem stageTime_three_cases (t : ℝ) :
    (stageTime 3 1 t = 0 ∧ stageTime 3 2 t = 0) ∨ (stageTime 3 0 t = 1 ∧ stageTime 3 2 t = 0) ∨
      (stageTime 3 0 t = 1 ∧ stageTime 3 1 t = 1) := by
  rcases eq_or_ne (stageTime 3 1 t) 0 with h1 | h1
  · refine .inl ⟨h1, ?_⟩
    by_contra h2
    exact zero_ne_one (h1 ▸ stageTime_eq_one_of_ne_zero h2)
  rcases eq_or_ne (stageTime 3 2 t) 0 with h2 | h2
  · exact .inr (.inl ⟨stageTime_eq_one_of_ne_zero h1, h2⟩)
  · exact .inr (.inr ⟨stageTime_eq_one_of_ne_zero h1, stageTime_eq_one_of_ne_zero h2⟩)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Joining two smooth families.** Two jointly `C^n` families `A`, `B` of maps `E → F`, the
first ending where the second begins, through maps with a property `Q` on the times `[0, 1]`, join
into one jointly `C^n` family from `A 0` to `B 1` through maps with the property `Q`: the family
`t ↦ A(σ₀(t)) + (B(σ₁(t)) - B(0))` for the stage times `σᵢ = TauCeti.stageTime 2 i`. -/
theorem exists_contDiff_join_two {n : ℕ∞} {A B : ℝ → E → F}
    (hA : ContDiff ℝ n fun q : ℝ × E ↦ A q.1 q.2) (hB : ContDiff ℝ n fun q : ℝ × E ↦ B q.1 q.2)
    (hAB : A 1 = B 0) {Q : (E → F) → Prop} (hQA : ∀ s ∈ Icc (0 : ℝ) 1, Q (A s))
    (hQB : ∀ s ∈ Icc (0 : ℝ) 1, Q (B s)) :
    ∃ H : ℝ → E → F, (ContDiff ℝ n fun q : ℝ × E ↦ H q.1 q.2) ∧ H 0 = A 0 ∧ H 1 = B 1 ∧
      ∀ t, Q (H t) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → E → F, ∀ t p,
      H t p = A (stageTime 2 0 t) p + (B (stageTime 2 1 t) p - B 0 p) := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨H, ?_, funext fun p ↦ ?_, funext fun p ↦ ?_, fun t ↦ ?_⟩
  · simp only [hH]
    exact (hA.comp (((contDiff_stageTime 2 0).comp contDiff_fst).prodMk contDiff_snd)).add
      ((hB.comp (((contDiff_stageTime 2 1).comp contDiff_fst).prodMk contDiff_snd)).sub
        (hB.comp (contDiff_const.prodMk contDiff_snd)))
  · simp [hH]
  · rw [hH, stageTime_one (by norm_num), stageTime_one (by norm_num), hAB]
    abel
  -- At every time the family is one of `A` and `B`, at a time in `[0, 1]`.
  rcases eq_or_ne (stageTime 2 1 t) 0 with h1 | h1
  · convert hQA _ (stageTime_mem_Icc 2 0 t) using 1
    funext p
    rw [hH, h1]
    abel
  · convert hQB _ (stageTime_mem_Icc 2 1 t) using 1
    funext p
    rw [hH, stageTime_eq_one_of_ne_zero h1, hAB]
    abel

end TauCeti
