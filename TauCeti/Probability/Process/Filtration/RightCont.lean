/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping

/-!
# Bounds for right-continuous filtrations

The right-continuation of a filtration at a time is contained in its sigma-algebra at
any strictly later time. This bound allows independence and measurability statements
at later times to be applied to the right-continuous past. In particular, delaying a stopping time
for the right-continuation by a positive constant gives a stopping time for the filtration itself
(`MeasureTheory.IsStoppingTime.add_const_of_rightCont`). Consequently, delaying a stopping time by a
nonnegative constant gives a stopping time, for uncountable sets of times such as `ℝ≥0` too
(`MeasureTheory.IsStoppingTime.add_const_of_nonneg`).

If the measure is σ-finite on every σ-algebra of a filtration, then the same holds for its
right-continuation.
-/

public section

namespace MeasureTheory.Filtration

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- The right-continuation at `i` is contained in the filtration at every later time `j`. -/
theorem rightCont_le_of_lt [PartialOrder ι]
    (ℱ : Filtration ι m) {i j : ι} (hij : i < j) : ℱ.rightCont i ≤ ℱ j := by
  classical
  -- Use the order topology underlying `rightCont` to apply its pointwise formula.
  let := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  rw [rightCont_apply]
  split_ifs
  · exact iInf₂_le j hij
  · exact ℱ.mono hij.le

/-- A measure which is σ-finite on every σ-algebra of a filtration is σ-finite on every σ-algebra
of its right-continuation, since these are larger. -/
instance [PartialOrder ι] {μ : Measure Ω} (ℱ : Filtration ι m) [SigmaFiniteFiltration μ ℱ] :
    SigmaFiniteFiltration μ ℱ.rightCont :=
  ⟨fun i ↦ sigmaFiniteTrim_mono _ (ℱ.le_rightCont i)⟩

end MeasureTheory.Filtration

/-- If `τ` is a stopping time for the right-continuation `ℱ.rightCont`, then the later time `τ + c`,
`c > 0`, is a stopping time for `ℱ` itself. -/
theorem MeasureTheory.IsStoppingTime.add_const_of_rightCont {Ω ι : Type*} {m : MeasurableSpace Ω}
    [AddCommMonoid ι] [PartialOrder ι] [IsOrderedCancelAddMonoid ι] [ExistsAddOfLE ι]
    {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ.rightCont τ) {c : ι}
    (hc : 0 < c) : IsStoppingTime ℱ (fun ω ↦ τ ω + c) := by
  intro t
  by_cases hct : ∃ d, t = c + d
  · obtain ⟨d, rfl⟩ := hct
    have heq : {ω | τ ω + c ≤ ((c + d : ι) : WithTop ι)} = {ω | τ ω ≤ d} := by
      ext ω
      cases h : τ ω <;> simp [h, ← WithTop.coe_add, add_comm c d]
    rw [heq]
    exact ℱ.rightCont_le_of_lt (lt_add_of_pos_left d hc) _ (hτ d)
  -- If `t` is not of the form `c + d`, then `τ + c ≤ t` never happens.
  · have heq : {ω | τ ω + c ≤ (t : WithTop ι)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hct ?_
      rw [Set.mem_ofPred_eq] at hω
      cases h : τ ω with
      | top => simp [h] at hω
      | coe a =>
        rw [h, ← WithTop.coe_add, WithTop.coe_le_coe] at hω
        obtain ⟨e, rfl⟩ := exists_add_of_le hω
        exact ⟨a + e, by rw [add_comm a c, add_assoc]⟩
    rw [heq]
    exact @MeasurableSet.empty Ω (ℱ t)

/-- Delaying a stopping time by a constant `c ≥ 0` gives a stopping time. Mathlib's
`MeasureTheory.IsStoppingTime.add_const` assumes that the times form a group, and
`MeasureTheory.IsStoppingTime.add_const'` that they are countable; this statement applies to `ℝ≥0`
as well. -/
theorem MeasureTheory.IsStoppingTime.add_const_of_nonneg {Ω ι : Type*} {m : MeasurableSpace Ω}
    [AddCommMonoid ι] [PartialOrder ι] [IsOrderedCancelAddMonoid ι] [ExistsAddOfLE ι]
    {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {c : ι} (hc : 0 ≤ c) :
    IsStoppingTime ℱ (fun ω ↦ τ ω + c) := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hτ
  · exact IsStoppingTime.add_const_of_rightCont (fun t ↦ ℱ.le_rightCont t _ (hτ t)) hc
