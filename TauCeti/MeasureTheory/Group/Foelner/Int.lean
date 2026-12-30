/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Group.Foelner.Count
import TauCeti.MeasureTheory.Group.Foelner.Pi

/-!
# Følner families of integer intervals and boxes

Translating an integer interval by `k` changes at most `2 * |k|` of its elements, whatever its
endpoints. Hence intervals `{a i, …, b i}` whose lengths tend to infinity have relative boundaries
tending to zero, and form an additive Følner family of `ℤ` for counting measure
(`TauCeti.isAddFoelner_int_Icc_of_tendsto`); the intervals `{0, …, n}` are the special case
`TauCeti.isAddFoelner_int_Icc`. Products of such intervals, the boxes of `κ → ℤ` for a finite `κ`
with all side lengths tending to infinity, form an additive Følner family of `κ → ℤ`
(`TauCeti.isAddFoelner_pi_int_Icc`). The rates at which the sides grow are unrelated.

## References

* A. Garrido, *An introduction to amenable groups*, Example 3.5.
* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Example G.5.4.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped Pointwise symmDiff

variable {ι : Type*} {l : Filter ι}

namespace Int

/-- Integer intervals whose lengths tend to infinity have vanishing relative translation
boundary. -/
theorem tendsto_card_image_add_left_Icc_symmDiff_div_card {a b : ι → ℤ}
    (h : Tendsto (fun i => b i - a i) l atTop) (k : ℤ) :
    Tendsto (fun i => (#(((Icc (a i) (b i)).image (k + ·)) ∆ Icc (a i) (b i)) : ℝ) /
      #(Icc (a i) (b i))) l (𝓝 0) := by
  have hcard : Tendsto (fun i => (#(Icc (a i) (b i)) : ℝ)) l atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_intCast_atTop_atTop.comp h)
    have : b i - a i ≤ #(Icc (a i) (b i)) := by
      rw [Int.card_Icc]
      lia
    rw [Function.comp_apply]
    exact_mod_cast this
  exact squeeze_zero (fun i => by positivity)
    (fun i => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_image_add_left_Icc_symmDiff_le k (a i) (b i))) (by positivity))
    (hcard.const_div_atTop _)

end Int

namespace TauCeti

/-- Integer intervals `{a i, …, b i}` whose lengths tend to infinity form an additive Følner family
for counting measure. -/
theorem isAddFoelner_int_Icc_of_tendsto {a b : ι → ℤ} (h : Tendsto (fun i => b i - a i) l atTop) :
    IsAddFoelner ℤ Measure.count l (fun i => (Icc (a i) (b i) : Set ℤ)) := by
  refine isAddFoelner_count_iff.2 ⟨?_, fun k => ?_⟩
  · filter_upwards [h.eventually_ge_atTop 0] with i hi
    exact nonempty_Icc.2 (Int.sub_nonneg.1 hi)
  · simpa only [vadd_finset_def, vadd_eq_add] using
      Int.tendsto_card_image_add_left_Icc_symmDiff_div_card h k

/-- The integer intervals `{0, …, n}` form an additive Følner sequence for counting measure. -/
theorem isAddFoelner_int_Icc :
    IsAddFoelner ℤ Measure.count atTop (fun n : ℕ => (Icc 0 (n : ℤ) : Set ℤ)) :=
  isAddFoelner_int_Icc_of_tendsto (by simpa using tendsto_natCast_atTop_atTop)

/-- **Integer boxes are Følner.** Boxes `∏ j, {a i j, …, b i j}` in `κ → ℤ`, for a finite `κ`, all
of whose side lengths tend to infinity form an additive Følner family for counting measure. -/
theorem isAddFoelner_pi_int_Icc {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : ι → κ → ℤ}
    (h : ∀ j, Tendsto (fun i => b i j - a i j) l atTop) :
    IsAddFoelner (κ → ℤ) Measure.count l (fun i => (Icc (a i) (b i) : Set (κ → ℤ))) := by
  simp only [Pi.Icc_eq]
  exact IsAddFoelner.piFinset fun j => isAddFoelner_int_Icc_of_tendsto (h j)

end TauCeti
