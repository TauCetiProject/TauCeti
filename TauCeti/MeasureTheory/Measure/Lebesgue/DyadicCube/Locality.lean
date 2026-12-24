/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average

/-!
# Locality of dyadic averages and differences

The level-`j` dyadic average `E_j f` at `x` depends only on the values of `f` on the level-`j`
dyadic cube containing `x`, and the level-`k` dyadic difference `D_k f` at `x` depends only on the
values of `f` on the level-`(k + 1)` dyadic cube containing `x`. Consequently, at the points of a
dyadic cube of level `K`, the averages of level `j ≤ K` and the differences of level `k < K` of
`(dyadicCube K m).indicator f` agree with those of `f`.

## Main results

* `TauCeti.dyadicExpectation_congr_fun`, `TauCeti.dyadicDifference_congr_fun`: the dyadic
  average and difference at `x` depend only on the values of the function on the dyadic cube of
  the corresponding level containing `x`.
* `TauCeti.dyadicExpectation_indicator_dyadicCube`,
  `TauCeti.dyadicDifference_indicator_dyadicCube`: on a cube of level `K`, the averages `E_j f` with
  `j ≤ K` and the differences `D_k f` with `k < K` depend only on the values of `f` on that cube.
* `TauCeti.dyadicDifference_eq_zero_of_isEmpty`: in dimension zero all differences vanish.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In dimension zero every dyadic difference vanishes, as the only dyadic cube is the whole
space. -/
@[simp]
theorem dyadicDifference_eq_zero_of_isEmpty [IsEmpty ι] (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k f x = 0 := by
  simp [dyadicDifference_def, dyadicExpectation_def]


/-- The level-`j` dyadic average at `x` depends only on the values of the function on the
level-`j` dyadic cube containing `x`. -/
theorem dyadicExpectation_congr_fun {j : ℤ} {x : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : ∀ᵐ y, y ∈ dyadicCube j (dyadicIndex j x) → f y = g y) :
    dyadicExpectation j f x = dyadicExpectation j g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def]
  exact setAverage_congr_fun (measurableSet_dyadicCube _ _) h

/-- The level-`k` dyadic difference at `x` depends only on the values of the function on the
level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_congr_fun {k : ℤ} {x : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : ∀ᵐ y, y ∈ dyadicCube (k + 1) (dyadicIndex (k + 1) x) → f y = g y) :
    dyadicDifference k f x = dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_congr_fun (h.mono fun y hy hyk ↦ hy (hsub hyk)),
    dyadicExpectation_congr_fun h]

/-- At the points of a dyadic cube of level `K`, the averages of level `j ≤ K` ignore the values of
the function outside that cube. -/
theorem dyadicExpectation_indicator_dyadicCube {j K : ℤ} (hj : j ≤ K) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube K m) (f : (ι → ℝ) → E) :
    dyadicExpectation j ((dyadicCube K m).indicator f) x = dyadicExpectation j f x := by
  have hsub := dyadicCube_subset_dyadicCube hj (mem_dyadicCube_dyadicIndex j x)
  rw [mem_dyadicCube.1 hx] at hsub
  exact dyadicExpectation_congr_fun (.of_forall fun y hy ↦ indicator_of_mem (hsub hy) f)

/-- At the points of a dyadic cube of level `K`, the differences of level `k < K` ignore the values
of the function outside that cube. -/
theorem dyadicDifference_indicator_dyadicCube {k K : ℤ} (hk : k < K) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube K m) (f : (ι → ℝ) → E) :
    dyadicDifference k ((dyadicCube K m).indicator f) x = dyadicDifference k f x := by
  have hsub := dyadicCube_subset_dyadicCube (Int.add_one_le_iff.2 hk)
    (mem_dyadicCube_dyadicIndex (k + 1) x)
  rw [mem_dyadicCube.1 hx] at hsub
  exact dyadicDifference_congr_fun (.of_forall fun y hy ↦ indicator_of_mem (hsub hy) f)

end TauCeti
