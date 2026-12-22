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
# Running smooth families one after another

To run `N` smooth families of maps one after another as a single smooth family parametrized by
`[0, 1]`, the time `t` is split into `N` stages: the `i`-th stage time
`TauCeti.stageTime N i t = smoothTransition (N t - i)` runs from `0` to `1` while `N t` runs from
`i` to `i + 1`, and is constant outside that interval. Because `Real.smoothTransition` is smooth,
the stage times are smooth in `t`, so a family evaluated at a stage time stays jointly smooth.

At every time at most one stage time lies strictly between `0` and `1`: once a stage has started,
every earlier stage has finished (`TauCeti.stageTime_eq_one_of_ne_zero`). Joining three jointly
`C^n` families `A`, `B`, `C` of maps into a vector space, each ending where the next begins, as
`A(σ₀(t)) + (B(σ₁(t)) - B(0)) + (C(σ₂(t)) - C(0))` for the stage times `σᵢ = stageTime 3 i`
therefore gives a jointly `C^n` family from `A 0` to `C 1` whose every map is one of the maps
`A s`, `B s` or `C s` with `s ∈ [0, 1]` (`TauCeti.exists_contDiff_join_three`).

## Main declarations

* `TauCeti.stageTime`: the time of the `i`-th of `N` consecutive stages.
* `TauCeti.stageTime_eq_one_of_ne_zero`: a stage has finished once the next one has started.
* `TauCeti.stageTime_three_cases`: the three cases for the times of three consecutive stages.
* `TauCeti.exists_contDiff_join_three`: three jointly `C^n` families, each ending where the next
  begins, join into one jointly `C^n` family through maps of the three families.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The time of the `i`-th of `N` consecutive stages: it runs smoothly from `0` to `1` while
`N t` runs from `i` to `i + 1`, and is `0` before and `1` after. -/
def stageTime (N i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (N * t - i)

/-- Every stage time lies in `[0, 1]`. -/
theorem stageTime_mem_Icc (N i : ℕ) (t : ℝ) : stageTime N i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The stage times are smooth. -/
theorem contDiff_stageTime {n : ℕ∞} (N i : ℕ) : ContDiff ℝ n (stageTime N i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The defining formula of the stage times. -/
theorem stageTime_def (N i : ℕ) (t : ℝ) : stageTime N i t = Real.smoothTransition (N * t - i) :=
  (rfl)

/-- A stage time is `0` before its stage starts. -/
theorem stageTime_eq_zero_of_le {N i : ℕ} {t : ℝ} (h : N * t ≤ i) : stageTime N i t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A stage time is `1` after its stage ends. -/
theorem stageTime_eq_one_of_le {N i : ℕ} {t : ℝ} (h : i + 1 ≤ N * t) : stageTime N i t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Every stage time is `0` at the time `0`. -/
@[simp]
theorem stageTime_zero (N i : ℕ) : stageTime N i 0 = 0 :=
  stageTime_eq_zero_of_le (by simp)

/-- Each of the `N` stage times is `1` at the time `1`. -/
theorem stageTime_one {N i : ℕ} (hi : i < N) : stageTime N i 1 = 1 :=
  stageTime_eq_one_of_le (by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    simpa using this)

/-- A stage has finished once the next one has started. -/
theorem stageTime_eq_one_of_ne_zero {N i : ℕ} {t : ℝ} (h : stageTime N (i + 1) t ≠ 0) :
    stageTime N i t = 1 := by
  refine stageTime_eq_one_of_le ?_
  by_contra hlt
  exact h (stageTime_eq_zero_of_le (by push_cast; linarith))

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

/-- **Joining three smooth families.** Three jointly `C^n` families `A`, `B`, `C` of maps
`E → F`, each ending where the next begins, through maps with a property `Q` on the times
`[0, 1]`, join into one jointly `C^n` family from `A 0` to `C 1` through maps with the property
`Q`: the family `t ↦ A(σ₀(t)) + (B(σ₁(t)) - B(0)) + (C(σ₂(t)) - C(0))` for the stage times
`σᵢ = TauCeti.stageTime 3 i`. -/
theorem exists_contDiff_join_three {n : ℕ∞} {A B C : ℝ → E → F}
    (hA : ContDiff ℝ n fun q : ℝ × E ↦ A q.1 q.2) (hB : ContDiff ℝ n fun q : ℝ × E ↦ B q.1 q.2)
    (hC : ContDiff ℝ n fun q : ℝ × E ↦ C q.1 q.2) (hAB : A 1 = B 0) (hBC : B 1 = C 0)
    {Q : (E → F) → Prop} (hQA : ∀ s ∈ Icc (0 : ℝ) 1, Q (A s))
    (hQB : ∀ s ∈ Icc (0 : ℝ) 1, Q (B s)) (hQC : ∀ s ∈ Icc (0 : ℝ) 1, Q (C s)) :
    ∃ H : ℝ → E → F, (ContDiff ℝ n fun q : ℝ × E ↦ H q.1 q.2) ∧ H 0 = A 0 ∧ H 1 = C 1 ∧
      ∀ t, Q (H t) := by
  -- A family evaluated at a stage time, as a jointly `C^n` map.
  have hstage (G : ℝ → E → F) (hG : ContDiff ℝ n fun q : ℝ × E ↦ G q.1 q.2) (i : ℕ) :
      ContDiff ℝ n fun q : ℝ × E ↦ G (stageTime 3 i q.1) q.2 :=
    hG.comp (((contDiff_stageTime 3 i).comp contDiff_fst).prodMk contDiff_snd)
  have hstart (G : ℝ → E → F) (hG : ContDiff ℝ n fun q : ℝ × E ↦ G q.1 q.2) :
      ContDiff ℝ n fun q : ℝ × E ↦ G 0 q.2 :=
    hG.comp (contDiff_const.prodMk contDiff_snd)
  obtain ⟨H, hH⟩ : ∃ H : ℝ → E → F, ∀ t p, H t p = A (stageTime 3 0 t) p +
      (B (stageTime 3 1 t) p - B 0 p) + (C (stageTime 3 2 t) p - C 0 p) := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨H, ?_, funext fun p ↦ ?_, funext fun p ↦ ?_, fun t ↦ ?_⟩
  · simp only [hH]
    exact ((hstage A hA 0).add ((hstage B hB 1).sub (hstart B hB))).add
      ((hstage C hC 2).sub (hstart C hC))
  · simp [hH]
  · rw [hH, stageTime_one (by norm_num), stageTime_one (by norm_num), stageTime_one (by norm_num),
      hAB, hBC]
    abel
  -- At every time the family is one of `A`, `B` and `C`, at a time in `[0, 1]`.
  rcases stageTime_three_cases t with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · convert hQA _ (stageTime_mem_Icc 3 0 t) using 1
    funext p
    rw [hH, h1, h2]
    abel
  · convert hQB _ (stageTime_mem_Icc 3 1 t) using 1
    funext p
    rw [hH, h0, h2, hAB]
    abel
  · convert hQC _ (stageTime_mem_Icc 3 2 t) using 1
    funext p
    rw [hH, h0, h1, hAB, hBC]
    abel

end TauCeti
