/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import Mathlib.Algebra.Order.Interval.Basic
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.RelativeError
import Mathlib.Tactic.Linarith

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

Outward rounding widens an interval only by a relative amount on the normal range: if both
endpoints of `[a, b]` lie in the normal range or in the format, the rounded interval has width at
most `(b - a) + 2u (|a| + |b|)`, with `u = β ^ (1 - p) / 2` the unit roundoff of rounding to
nearest (`FloatingPointFormat.outward_length_le`). For `0 ≤ a` this is `(b - a) + 4u m` with
`m = (a + b) / 2` the midpoint, the bound of Muller et al. for a sum of nonnegative intervals.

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
* `TauCeti.FloatingPointFormat.outward_length_le`,
  `TauCeti.FloatingPointFormat.outward_length_le_of_nonneg`: if both endpoints of `I` lie in the
  normal range or in the format, outward rounding adds at most `2u (|I.fst| + |I.snd|)` to the
  width, that is `4u` times the midpoint when `0 ≤ I.fst`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*, Acta
  Numerica 19 (2010), (4.1)–(4.2), p. 308, and (5.14), p. 313.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed. (2018), §12.3.1, p. 465,
  and §12.4.1, p. 469 (the width of a rounded sum).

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

/-- **Width of an outward-rounded interval.** If both endpoints of `I` lie in the normal range or
in the format, the outward rounding of `I` by the directed roundings of the format is the interval
`[RD I.fst, RU I.snd]`, and its width exceeds that of `I` by at most `2u (|I.fst| + |I.snd|)`,
where `u = β ^ (1 - p) / 2` is the unit roundoff of rounding to nearest. -/
theorem outward_length_le {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) (I : NonemptyInterval ℝ)
    (hlo : I.fst ∈ F.normalRange ∪ F.numbers) (hhi : I.snd ∈ F.normalRange ∪ F.numbers) :
    ∃ Z : NonemptyInterval ℝ, (Z : Set ℝ) = outward rd ru I ∧
      (Z.fst : EReal) = rd I.fst ∧ (Z.snd : EReal) = ru I.snd ∧
      Z.length ≤ I.length + 2 * F.unitRoundoff .nearest * (|I.fst| + |I.snd|) := by
  have hΩ {x : ℝ} (hx : x ∈ F.normalRange ∪ F.numbers) : |x| ≤ F.maxFinite :=
    hx.elim (fun h ↦ (F.mem_normalRange_iff.1 h).2) F.abs_le_maxFinite
  obtain ⟨Z, hZ, hZl, hZr, -⟩ :=
    F.outward_isLeast hd hu I ⟨(abs_le.1 (hΩ hlo)).1, (abs_le.1 (hΩ hhi)).2⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := hd.up_sub_down_le hu hlo
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := hd.up_sub_down_le hu hhi
  -- `Z = [RD I.fst, RU I.snd]`, `I.fst ≤ RU I.fst` and `RD I.snd ≤ I.snd`
  have hZ₁ : Z.fst = a₁ := EReal.coe_injective (hZl.trans ha₁)
  have hZ₂ : Z.snd = b₂ := EReal.coe_injective (hZr.trans hb₂)
  have ha₂' : I.fst ≤ a₂ := EReal.coe_le_coe_iff.1 (ha₂ ▸ hu.le_up I.fst)
  have hb₁' : b₁ ≤ I.snd := EReal.coe_le_coe_iff.1 (hb₁ ▸ hd.down_le I.snd)
  refine ⟨Z, hZ, hZl, hZr, ?_⟩
  simp only [NonemptyInterval.length, hZ₁, hZ₂]
  linarith

/-- **Width of an outward-rounded nonnegative interval.** If `0 ≤ I.fst` and both endpoints of
`I` lie in the normal range or in the format, the outward rounding of `I` is an interval of width
at most `w(I) + 4u m`, with `m = (I.fst + I.snd) / 2` the midpoint of `I` and `u = β ^ (1 - p) / 2`.
For a sum `I = X + Y` of intervals in `[0, ∞)` this is the bound of Muller et al. for a rounded
interval sum. -/
theorem outward_length_le_of_nonneg {rd ru : ℝ → EReal} (hd : F.IsRounding .down rd)
    (hu : F.IsRounding .up ru) (I : NonemptyInterval ℝ) (h₀ : 0 ≤ I.fst)
    (hlo : I.fst ∈ F.normalRange ∪ F.numbers) (hhi : I.snd ∈ F.normalRange ∪ F.numbers) :
    ∃ Z : NonemptyInterval ℝ, (Z : Set ℝ) = outward rd ru I ∧
      Z.length ≤ I.length + 4 * F.unitRoundoff .nearest * ((I.fst + I.snd) / 2) := by
  obtain ⟨Z, hZ, -, -, hlen⟩ := F.outward_length_le hd hu I hlo hhi
  rw [abs_of_nonneg h₀, abs_of_nonneg (h₀.trans I.fst_le_snd)] at hlen
  exact ⟨Z, hZ, by linarith⟩

end FloatingPointFormat

end TauCeti
