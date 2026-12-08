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

Floating-point interval arithmetic replaces the exact result of each interval operation by an
enclosing interval whose endpoints are obtained by rounding the lower endpoint down and the upper
endpoint up. For a set `S` of reals and roundings `rd`, `ru` with values in `EReal`, the outward
rounding `outward rd ru S` is the set of reals `z` with `rd s ≤ z ≤ ru t` for some `s, t ∈ S`.
For a nonempty interval `[a, b]` (that is, `a ≤ b`) and roundings monotone on it, it is the set of
reals between `rd a` and `ru b`.

For the directed roundings of a floating-point format, a nonempty interval `[a, b]` within
`[-Ω, Ω]` rounds to the interval `[RD a, RU b]` with endpoints in the format, the least interval
with endpoints in the format containing `[a, b]` (`FloatingPointFormat.outward_isLeast`). If
`[a, b]` reaches beyond `[-Ω, Ω]`, then `RD a = ⊥` or `RU b = ⊤`: the outward rounding is an
unbounded set of reals, which records the overflow without a junk value, and no interval with
endpoints in the format contains `[a, b]`.

## Main definitions

* `TauCeti.outward rd ru S`: the outward rounding of a set of reals, with `outward_def` and
  `mem_outward_iff`.

## Main results

* `TauCeti.subset_outward`, `TauCeti.outward_mono`: a set lies in its outward rounding for
  faithful roundings, and outward rounding is monotone.
* `TauCeti.outward_singleton`: a constant `c` rounds to the reals between `rd c` and `ru c`.
* `TauCeti.outward_Icc`: for `a ≤ b` and roundings monotone on `[a, b]`, `[a, b]` rounds to the
  reals between `rd a` and `ru b`.
* `TauCeti.FloatingPointFormat.outward_isLeast`: for a nonempty interval `[a, b]` within
  `[-Ω, Ω]`, the outward rounding is the interval `[RD a, RU b]`, the least interval with
  endpoints in the format containing `[a, b]`.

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
`rd s ≤ z ≤ ru t` for some `s, t ∈ S`. For a nonempty interval `[a, b]` (`a ≤ b`) and roundings
monotone on it, it is the set of reals between `rd a` and `ru b` (`outward_Icc`); for the
directed roundings of a format it is unbounded when `RD a = ⊥` or `RU b = ⊤` (overflow). -/
def outward (rd ru : ℝ → EReal) (S : Set ℝ) : Set ℝ :=
  {z | ∃ s ∈ S, ∃ t ∈ S, rd s ≤ (z : EReal) ∧ (z : EReal) ≤ ru t}

variable {rd ru : ℝ → EReal} {S T : Set ℝ}

/-- Unfolding `outward` as a set. -/
theorem outward_def (rd ru : ℝ → EReal) (S : Set ℝ) :
    outward rd ru S = {z : ℝ | ∃ s ∈ S, ∃ t ∈ S, rd s ≤ (z : EReal) ∧ (z : EReal) ≤ ru t} :=
  (rfl)

/-- Membership in the outward rounding. -/
@[simp, grind =]
theorem mem_outward_iff {z : ℝ} :
    z ∈ outward rd ru S ↔ ∃ s ∈ S, ∃ t ∈ S, rd s ≤ (z : EReal) ∧ (z : EReal) ≤ ru t :=
  Iff.rfl

/-- The outward rounding of the empty set is empty. -/
@[simp]
theorem outward_empty : outward rd ru ∅ = ∅ := by
  ext z
  simp

/-- A constant `c` rounds to the reals between `rd c` and `ru c`. -/
@[simp]
theorem outward_singleton (c : ℝ) :
    outward rd ru {c} = Real.toEReal ⁻¹' Set.Icc (rd c) (ru c) := by
  ext z
  simp

/-- Outward rounding is monotone in the set. -/
theorem outward_mono (h : S ⊆ T) : outward rd ru S ⊆ outward rd ru T := by
  rintro z ⟨s, hs, t, ht, hsz, hzt⟩
  exact ⟨s, h hs, t, h ht, hsz, hzt⟩

/-- For roundings faithful on `S`, `rd x ≤ x ≤ ru x` for `x ∈ S`, the set `S` lies in its
outward rounding. -/
theorem subset_outward (hrd : ∀ x ∈ S, rd x ≤ (x : EReal)) (hru : ∀ x ∈ S, (x : EReal) ≤ ru x) :
    S ⊆ outward rd ru S :=
  fun z hz ↦ ⟨z, hz, z, hz, hrd z hz, hru z hz⟩

/-- For `a ≤ b` and roundings monotone on `[a, b]`, the outward rounding of `[a, b]` is the set of
reals between `rd a` and `ru b`. -/
theorem outward_Icc {a b : ℝ} (hrd : MonotoneOn rd (Set.Icc a b))
    (hru : MonotoneOn ru (Set.Icc a b)) (hab : a ≤ b) :
    outward rd ru (Set.Icc a b) = Real.toEReal ⁻¹' Set.Icc (rd a) (ru b) := by
  ext z
  refine ⟨fun ⟨s, hs, t, ht, hsz, hzt⟩ ↦ ⟨(hrd ⟨le_rfl, hab⟩ hs hs.1).trans hsz,
    hzt.trans (hru ht ⟨hab, le_rfl⟩ ht.2)⟩,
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
  obtain ⟨l, hl, hld⟩ := hd.exists_down_eq_coe hI.1
  obtain ⟨r, hr, hru⟩ := hu.exists_up_eq_coe hI.2
  have hlI : l ≤ I.fst := EReal.coe_le_coe_iff.1 (hld ▸ hd.down_le I.fst)
  have hIr : I.snd ≤ r := EReal.coe_le_coe_iff.1 (hru ▸ hu.le_up I.snd)
  refine ⟨⟨(l, r), hlI.trans (I.fst_le_snd.trans hIr)⟩, ?_, hld, hru,
    ⟨NonemptyInterval.le_def.2 ⟨hlI, hIr⟩, hl, hr⟩, fun W ⟨hIW, hWl, hWr⟩ ↦ ?_⟩
  · rw [NonemptyInterval.coe_def, NonemptyInterval.coe_def,
      outward_Icc (hd.monotone.monotoneOn _) (hu.monotone.monotoneOn _) I.fst_le_snd, ← hld, ← hru,
      EReal.preimage_coe_Icc]
  · obtain ⟨hW₁, hW₂⟩ := NonemptyInterval.le_def.1 hIW
    exact NonemptyInterval.le_def.2 ⟨EReal.coe_le_coe_iff.1 (hld ▸ hd.le_down_of_mem hWl hW₁),
      EReal.coe_le_coe_iff.1 (hru ▸ hu.up_le_of_mem hWr hW₂)⟩

end FloatingPointFormat

end TauCeti
