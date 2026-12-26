/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Indicator functions in `ℓ^∞`

The indicator function of a set `s` is a bounded function `lp.indicatorOne 𝕜 s` of norm at most `1`,
and disjoint unions become sums.

## Main definitions

* `lp.indicatorOne`: the indicator function of a set in `ℓ^∞`.
-/

public section

open Set
open scoped ENNReal

namespace lp

variable {ι : Type*} (𝕜 : Type*) [NormedField 𝕜]

/-- The indicator function of `s`, as an element of `ℓ^∞`. -/
noncomputable def indicatorOne (s : Set ι) : lp (fun _ : ι => 𝕜) ∞ :=
  ⟨s.indicator 1, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact (norm_indicator_le_norm_self _ k).trans (by simp)⟩⟩

@[simp]
theorem indicatorOne_apply (s : Set ι) (k : ι) : indicatorOne 𝕜 s k = s.indicator 1 k := (rfl)

@[simp]
theorem indicatorOne_empty : indicatorOne 𝕜 (∅ : Set ι) = 0 :=
  lp.ext <| funext fun k => by simp

@[simp]
theorem indicatorOne_univ : indicatorOne 𝕜 (univ : Set ι) = 1 :=
  lp.ext <| funext fun k => by simp

/-- The indicator function of a point is the unit vector at that point. -/
theorem indicatorOne_singleton [DecidableEq ι] (i : ι) :
    indicatorOne 𝕜 {i} = lp.single ∞ i (1 : 𝕜) :=
  lp.ext <| funext fun k => by
    by_cases h : k = i
    · subst h; simp
    · simp [h]

theorem indicatorOne_union {s t : Set ι} (h : Disjoint s t) :
    indicatorOne 𝕜 (s ∪ t) = indicatorOne 𝕜 s + indicatorOne 𝕜 t :=
  lp.ext <| funext fun k => by simp [indicator_union_of_disjoint h]

theorem norm_indicatorOne_le (s : Set ι) : ‖indicatorOne 𝕜 s‖ ≤ 1 :=
  norm_le_of_forall_le zero_le_one fun k => by
    rw [indicatorOne_apply]
    exact (norm_indicator_le_norm_self _ k).trans (by simp)

end lp
