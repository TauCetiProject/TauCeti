/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Counting the distinct values of countably many measurable functions

For countably many measurable functions `J i : Ω → Y` into a space with measurable diagonal, the
number of distinct values `J i ω` in a measurable set is a measurable function of `ω`: enumerating
the index set, a value is counted at its first occurrence.

## Main results

* `TauCeti.measurable_encard_inter_range`: the number of points of `B ∩ {J i ω | i}` depends
  measurably on `ω`.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

/-- **Counting distinct values.** For countably many measurable functions `J i` into a space with
measurable diagonal and a measurable set `B`, the number of distinct values of `i ↦ J i ω` in `B`
is a measurable function of `ω`. -/
theorem measurable_encard_inter_range {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableEq Y] [Countable ι] {J : ι → Ω → Y} (hJ : ∀ i, Measurable (J i)) {B : Set Y}
    (hB : MeasurableSet B) :
    Measurable fun ω ↦ ((B ∩ range fun i ↦ J i ω).encard : ℝ≥0∞) := by
  classical
  cases isEmpty_or_nonempty ι
  · simp [range_eq_empty]
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  -- The indices of first occurrences.
  let I (ω : Ω) : Set ℕ := {n | J (f n) ω ∈ B ∧ ∀ m < n, J (f m) ω ≠ J (f n) ω}
  have himage (ω : Ω) : (fun n ↦ J (f n) ω) '' I ω = B ∩ range fun i ↦ J i ω := by
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn.1, f n, rfl⟩
    · rintro ⟨hy, i, rfl⟩
      have hex : ∃ n, J (f n) ω = J i ω := (hf i).imp fun n hn ↦ by rw [hn]
      refine ⟨Nat.find hex, ⟨?_, fun m hm ↦ ?_⟩, Nat.find_spec hex⟩
      · rwa [Nat.find_spec hex]
      · rw [Nat.find_spec hex]
        exact Nat.find_min hex hm
  have hinj (ω : Ω) : InjOn (fun n ↦ J (f n) ω) (I ω) := fun m hm n hn h ↦ by
    rcases lt_trichotomy m n with hmn | hmn | hmn
    exacts [(hn.2 m hmn h).elim, hmn, (hm.2 n hmn h.symm).elim]
  have hsum (ω : Ω) : ((B ∩ range fun i ↦ J i ω).encard : ℝ≥0∞) =
      ∑' n, {ω | n ∈ I ω}.indicator 1 ω := by
    rw [← himage, (hinj ω).encard_image, ← ENNReal.tsum_set_one,
      tsum_subtype (I ω) fun _ ↦ (1 : ℝ≥0∞)]
    exact tsum_congr fun n ↦ by simp [indicator_apply]
  simp only [hsum]
  refine Measurable.tsum fun n ↦ measurable_one.indicator ?_
  have h : {ω | n ∈ I ω} = J (f n) ⁻¹' B ∩ ⋂ m, ⋂ _ : m < n, {ω | J (f m) ω = J (f n) ω}ᶜ := by
    ext ω
    simp [I]
  rw [h]
  exact (hJ _ hB).inter (.iInter fun m ↦ .iInter fun _ ↦
    (measurableSet_eq_fun (hJ _) (hJ _)).compl)

end TauCeti
