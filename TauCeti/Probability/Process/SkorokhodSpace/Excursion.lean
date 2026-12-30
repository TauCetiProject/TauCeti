/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Lifetime

import TauCeti.Probability.Process.SkorokhodSpace.Evaluation

/-!
# The space of excursions away from zero

`TauCeti.Cadlag.excursionSet` is the set of the nonnegative real càdlàg paths `x` on `ℝ≥0` whose
lifetime `TauCeti.Cadlag.lifetime x`, the supremum of the times at which `x` is not zero, is
positive and finite. By right-continuity such a path vanishes from its lifetime on. The excursions
of finite length of a real càdlàg process above its running infimum, extended by zero after their
end, are such paths, so this is a natural space for their excursion measure.

An element of `excursionSet` need not start at zero: an excursion can start by a jump. It can also
vanish, or have left limit zero, at times strictly between `0` and its lifetime. The stronger
property of having a positive infimum over each compact subinterval of `(0, lifetime x)` is not part
of the definition.

## Main declarations

* `TauCeti.Cadlag.excursionSet`: the nonnegative paths with positive finite lifetime.
* `TauCeti.Cadlag.mem_excursionSet_iff_exists`: these are the nonnegative paths which take a
  positive value and vanish from some finite time on.
* `TauCeti.Cadlag.measurableSet_excursionSet`: these paths form a Borel set.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Definition 6.13, p. 168.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013), 537–558,
  p. 546. The excursions considered there also start at zero.
-/

public section

open Set

namespace TauCeti.Cadlag

variable {x : Cadlag ℝ}

/-- The space of excursions away from zero: the nonnegative real càdlàg paths with positive and
finite lifetime. Such a path need not start at zero, and it may vanish before its lifetime. -/
def excursionSet : Set (Cadlag ℝ) :=
  {x | 0 < lifetime x ∧ lifetime x < ⊤ ∧ ∀ t, 0 ≤ x t}

/-- A path is in the excursion space exactly when it is nonnegative with positive and finite
lifetime. -/
@[simp] theorem mem_excursionSet_iff :
    x ∈ excursionSet ↔ 0 < lifetime x ∧ lifetime x < ⊤ ∧ ∀ t, 0 ≤ x t := Iff.rfl

/-- A path is in the excursion space exactly when it is nonnegative, takes a positive value and
vanishes from some finite time on. -/
theorem mem_excursionSet_iff_exists :
    x ∈ excursionSet ↔ (∀ t, 0 ≤ x t) ∧ (∃ t, 0 < x t) ∧ ∃ T, ∀ t, T ≤ t → x t = 0 := by
  rw [mem_excursionSet_iff, lifetime_lt_top_iff, ← and_assoc, and_comm]
  refine and_congr_right fun hx ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, -, ht⟩ := lt_lifetime_iff.1 h
    exact ⟨t, (hx t).lt_of_ne' ht⟩
  · exact zero_le.trans_lt (coe_lt_lifetime_of_apply_ne_zero ht.ne')

/-- The excursion space is a Borel subset of the Skorokhod space. -/
@[measurability]
theorem measurableSet_excursionSet : MeasurableSet excursionSet :=
  (measurableSet_lt measurable_const measurable_lifetime).inter <|
    (measurableSet_lt measurable_lifetime measurable_const).inter
      isClosed_Ici.cadlag_setOf_forall_apply_mem.measurableSet

end TauCeti.Cadlag
