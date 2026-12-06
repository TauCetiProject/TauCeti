/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import Mathlib.Order.Interval.Basic

/-!
# Outward rounding of intervals

Floating-point interval arithmetic replaces the exact result of each interval operation by the
smallest interval with endpoints in the format that contains it: the lower endpoint is rounded
down and the upper endpoint up. For a set `S` of reals and directed roundings `rd`, `ru` with
values in `EReal`, the outward rounding `outward rd ru S` is the set of reals `z` with
`rd s ≤ z ≤ ru t` for some `s, t ∈ S`. For an interval `[a, b]` and monotone roundings it is the
set of reals between `rd a` and `ru b`; when `ru b = ⊤` (overflow) it is unbounded, which
records the overflow without a junk value.

For the directed roundings of a floating-point format, an interval within `[-Ω, Ω]` rounds to the
interval `[RD a, RU b]`, which is the least interval with endpoints in the format containing
`[a, b]` (`FloatingPointFormat.outward_isLeast`). An interval reaching beyond `[-Ω, Ω]` rounds to
an unbounded set, and no interval with endpoints in the format contains it.

## Main definitions

* `TauCeti.outward rd ru S`: the outward rounding of a set of reals.

## Main results

* `TauCeti.subset_outward`, `TauCeti.outward_mono`: a set lies in its outward rounding for
  faithful roundings, and outward rounding is monotone.
* `TauCeti.outward_Icc`: for monotone roundings, `[a, b]` rounds to the reals between `rd a` and
  `ru b`.
* `TauCeti.FloatingPointFormat.outward_isLeast`: for an interval within `[-Ω, Ω]`, the outward
  rounding is the interval `[RD a, RU b]`, the least interval with endpoints in the format
  containing the given one.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*, Acta
  Numerica 19 (2010), (4.1)–(4.2), p. 308, and (5.14), p. 313.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed. (2018), §12.3.1, p. 465.

The proof of `FloatingPointFormat.outward_isLeast` is adapted from
`FloatingPointFormat.exists_least_outwardInterval` in
`NASC/VerifiedComputation/IntervalArithmetic.lean` of B. Braams, `lean-NASC`
<https://github.com/bjbraams/lean-NASC>.
-/

public section

noncomputable section

namespace TauCeti

/-- The outward rounding of a set `S` of reals by the roundings `rd` and `ru`: the reals `z` with
`rd s ≤ z ≤ ru t` for some `s, t ∈ S`. For an interval `[a, b]` and monotone roundings it is the
set of reals between `rd a` and `ru b` (`outward_Icc`), unbounded when a rounding overflows. -/
def outward (rd ru : ℝ → EReal) (S : Set ℝ) : Set ℝ :=
  {z | ∃ s ∈ S, ∃ t ∈ S, rd s ≤ (z : EReal) ∧ (z : EReal) ≤ ru t}

variable {rd ru : ℝ → EReal} {S T : Set ℝ}

/-- Membership in the outward rounding. -/
theorem mem_outward_iff {z : ℝ} :
    z ∈ outward rd ru S ↔ ∃ s ∈ S, ∃ t ∈ S, rd s ≤ (z : EReal) ∧ (z : EReal) ≤ ru t :=
  Iff.rfl

/-- The outward rounding of the empty set is empty. -/
@[simp]
theorem outward_empty : outward rd ru ∅ = ∅ := by
  ext z
  simp [mem_outward_iff]

/-- Outward rounding is monotone in the set. -/
theorem outward_mono (h : S ⊆ T) : outward rd ru S ⊆ outward rd ru T := by
  rintro z ⟨s, hs, t, ht, hsz, hzt⟩
  exact ⟨s, h hs, t, h ht, hsz, hzt⟩

/-- For faithful roundings, `rd x ≤ x ≤ ru x`, every set lies in its outward rounding. -/
theorem subset_outward (hrd : ∀ x : ℝ, rd x ≤ (x : EReal)) (hru : ∀ x : ℝ, (x : EReal) ≤ ru x) :
    S ⊆ outward rd ru S :=
  fun z hz ↦ ⟨z, hz, z, hz, hrd z, hru z⟩

/-- For monotone roundings and `a ≤ b`, the outward rounding of `[a, b]` is the set of reals
between `rd a` and `ru b`. -/
theorem outward_Icc (hrd : Monotone rd) (hru : Monotone ru) {a b : ℝ} (hab : a ≤ b) :
    outward rd ru (Set.Icc a b) = {z : ℝ | rd a ≤ (z : EReal) ∧ (z : EReal) ≤ ru b} := by
  ext z
  refine ⟨fun ⟨s, hs, t, ht, hsz, hzt⟩ ↦ ⟨(hrd hs.1).trans hsz, hzt.trans (hru ht.2)⟩,
    fun ⟨hz₁, hz₂⟩ ↦ ⟨a, ⟨le_rfl, hab⟩, b, ⟨hab, le_rfl⟩, hz₁, hz₂⟩⟩

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- **The rounded interval is best possible.** For an interval `I` within `[-Ω, Ω]`, the outward
rounding of `I` by the directed roundings of the format is the interval `[RD I.fst, RU I.snd]`,
whose endpoints are numbers of the format, and it is the least interval with endpoints in the
format that contains `I`. -/
theorem outward_isLeast {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) (I : NonemptyInterval ℝ)
    (hI : -F.maxFinite ≤ I.fst ∧ I.snd ≤ F.maxFinite) :
    ∃ Z : NonemptyInterval ℝ, (Z : Set ℝ) = outward rd ru I ∧
      (Z.fst : EReal) = rd I.fst ∧ (Z.snd : EReal) = ru I.snd ∧
      IsLeast {W : NonemptyInterval ℝ | I ≤ W ∧ W.fst ∈ F.numbers ∧ W.snd ∈ F.numbers} Z := by
  -- `-Ω ≤ RD I.fst` and `RU I.snd ≤ Ω`, since `±Ω` are numbers of the format
  have hlo : ((-F.maxFinite : ℝ) : EReal) ≤ rd I.fst :=
    ((F.isRounding_down_iff).1 hd I.fst).2 ⟨(F.coe_mem_extendedNumbers_iff).2 F.isLeast_numbers.1,
      EReal.coe_le_coe_iff.2 hI.1⟩
  have hhi : ru I.snd ≤ (F.maxFinite : EReal) :=
    ((F.isRounding_up_iff).1 hu I.snd).2 ⟨(F.coe_mem_extendedNumbers_iff).2 F.maxFinite_mem_numbers,
      EReal.coe_le_coe_iff.2 hI.2⟩
  obtain ⟨l, hl, hld⟩ : ∃ l ∈ F.numbers, (l : EReal) = rd I.fst := by
    rcases (F.mem_extendedNumbers_iff).1 (hd.mem_extendedNumbers I.fst) with h | h | h
    · exact h
    · exact ((EReal.bot_lt_coe _).not_ge (h ▸ hlo)).elim
    · exact ((EReal.coe_lt_top _).not_ge (h ▸ hd.down_le I.fst)).elim
  obtain ⟨r, hr, hru⟩ : ∃ r ∈ F.numbers, (r : EReal) = ru I.snd := by
    rcases (F.mem_extendedNumbers_iff).1 (hu.mem_extendedNumbers I.snd) with h | h | h
    · exact h
    · exact ((EReal.bot_lt_coe _).not_ge (h ▸ hu.le_up I.snd)).elim
    · exact ((EReal.coe_lt_top _).not_ge (h ▸ hhi)).elim
  have hlI : l ≤ I.fst := EReal.coe_le_coe_iff.1 (hld ▸ hd.down_le I.fst)
  have hIr : I.snd ≤ r := EReal.coe_le_coe_iff.1 (hru ▸ hu.le_up I.snd)
  refine ⟨⟨(l, r), hlI.trans (I.fst_le_snd.trans hIr)⟩, ?_, hld, hru,
    ⟨⟨hlI, hIr⟩, hl, hr⟩, ?_⟩
  · rw [NonemptyInterval.coe_def, NonemptyInterval.coe_def,
      outward_Icc hd.monotone hu.monotone I.fst_le_snd, ← hld, ← hru]
    ext z
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
  · rintro W ⟨hIW, hWl, hWr⟩
    refine ⟨?_, ?_⟩
    · rw [← EReal.coe_le_coe_iff, hld]
      exact ((F.isRounding_down_iff).1 hd I.fst).2
        ⟨(F.coe_mem_extendedNumbers_iff).2 hWl, EReal.coe_le_coe_iff.2 hIW.1⟩
    · rw [← EReal.coe_le_coe_iff, hru]
      exact ((F.isRounding_up_iff).1 hu I.snd).2
        ⟨(F.coe_mem_extendedNumbers_iff).2 hWr, EReal.coe_le_coe_iff.2 hIW.2⟩

end FloatingPointFormat

end TauCeti
