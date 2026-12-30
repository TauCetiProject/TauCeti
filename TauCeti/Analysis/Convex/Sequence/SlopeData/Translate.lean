/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.SlopeData.TerminalRay

/-!
# Horizontal translation of slope presentations

Moving an anchor to the right preserves the relative unit slopes and their multiplicities.
For compressed polygons and terminal rays, translation commutes with expansion, so the
same height formula applies in all four presentations. The guard at the left boundary
prevents truncated subtraction from copying the old height at zero into the gap.
-/

public section

namespace TauCeti

variable {Γ : Type*}

namespace FiniteSlopeData

variable [Preorder Γ] (d : FiniteSlopeData Γ) (k : ℕ)

/-- Move the anchor of a finite polygon to the right by `k`. -/
def translate : FiniteSlopeData Γ := { d with start := d.start + k }

@[simp] theorem translate_start : (d.translate k).start = d.start + k := (rfl)

@[simp] theorem translate_initialHeight :
    (d.translate k).initialHeight = d.initialHeight := (rfl)

@[simp] theorem translate_length : (d.translate k).length = d.length := (rfl)

@[simp] theorem translate_slope (i : Fin (d.translate k).length) :
    (d.translate k).slope i = d.slope (i.cast (d.translate_length k)) := (rfl)

/-- Horizontal translation preserves all finite slope multiplicities. -/
@[simp] theorem slopeMultiset_translate : (d.translate k).slopeMultiset = d.slopeMultiset := by
  rw [slopeMultiset_def, slopeMultiset_def, translate]

/-- The translated heights are infinite on the vacated indices. -/
@[simp] theorem heights_translate [AddCommMonoid Γ] (n : ℕ) :
    (d.translate k).heights n = if k ≤ n then d.heights (n - k) else ⊤ := by
  rw [heights_def, heights_def, translate]
  dsimp only
  rw [← Nat.sub_sub, Nat.sub_right_comm]
  split_ifs <;> first | rfl | omega

end FiniteSlopeData

namespace InfiniteSlopeData

variable [Preorder Γ] (d : InfiniteSlopeData Γ) (k : ℕ)

/-- Move the anchor of a half-line polygon to the right by `k`. -/
def translate : InfiniteSlopeData Γ := { d with start := d.start + k }

@[simp] theorem translate_start : (d.translate k).start = d.start + k := (rfl)

@[simp] theorem translate_initialHeight :
    (d.translate k).initialHeight = d.initialHeight := (rfl)

@[simp] theorem translate_slope (i : ℕ) : (d.translate k).slope i = d.slope i := (rfl)

/-- The translated heights are infinite on the vacated indices. -/
@[simp] theorem heights_translate [AddCommMonoid Γ] (n : ℕ) :
    (d.translate k).heights n = if k ≤ n then d.heights (n - k) else ⊤ := by
  rw [heights_def, heights_def, translate]
  dsimp only
  rw [← Nat.sub_sub, Nat.sub_right_comm]
  split_ifs <;> first | rfl | omega

end InfiniteSlopeData

namespace FiniteCompressedSlopeData

variable (d : FiniteCompressedSlopeData Γ) (k : ℕ)

/-- Move the anchor without changing the length at any slope. -/
def translate : FiniteCompressedSlopeData Γ := { d with start := d.start + k }

@[simp] theorem translate_start : (d.translate k).start = d.start + k := (rfl)

@[simp] theorem translate_initialHeight :
    (d.translate k).initialHeight = d.initialHeight := (rfl)

@[simp] theorem translate_lengths : (d.translate k).lengths = d.lengths := (rfl)

variable [LinearOrder Γ]

/-- Expanding a translated polygon gives the translated unit-slope presentation. -/
@[simp] theorem expand_translate : (d.translate k).expand = d.expand.translate k := by
  apply FiniteSlopeData.eq_of_slopeMultiset_eq <;> simp

/-- Translation shifts the compressed polygon with infinite padding on the left. -/
@[simp] theorem heights_translate [AddCommMonoid Γ] (n : ℕ) :
    (d.translate k).heights n = if k ≤ n then d.heights (n - k) else ⊤ := by
  rw [heights_def, expand_translate, FiniteSlopeData.heights_translate, heights_def]

end FiniteCompressedSlopeData

namespace TerminalRaySlopeData

variable [LinearOrder Γ] (d : TerminalRaySlopeData Γ) (k : ℕ)

/-- Translate the prefix and carry the terminal ray along with its endpoint. -/
def translate : TerminalRaySlopeData Γ where
  «prefix» := d.prefix.translate k
  raySlope := d.raySlope
  lt_raySlope := by simpa using d.lt_raySlope

@[simp] theorem translate_prefix : (d.translate k).prefix = d.prefix.translate k := (rfl)

@[simp] theorem translate_raySlope : (d.translate k).raySlope = d.raySlope := (rfl)

/-- Translation preserves the entire expanded slope sequence, including the ray. -/
@[simp] theorem expand_translate : (d.translate k).expand = d.expand.translate k := by
  ext i
  · simp
  · simp
  · rw [InfiniteSlopeData.translate_slope]
    by_cases hi : i < d.prefix.expand.length
    · rw [expand_slope_of_lt _ (by simpa using hi), expand_slope_of_lt _ hi]
      have he : (d.translate k).prefix.expand = d.prefix.expand.translate k := by simp
      -- Abstract the index bound so that rewriting also transports its dependent type.
      generalize_proofs h
      revert h
      rw [he]
      intro h
      rw [FiniteSlopeData.translate_slope, Fin.cast_mk]
    · rw [expand_slope_of_le _ (by simpa using le_of_not_gt hi),
        expand_slope_of_le _ (le_of_not_gt hi), translate_raySlope]

/-- Translation shifts both the finite prefix and the infinite ray. -/
@[simp] theorem heights_translate [AddCommMonoid Γ] (n : ℕ) :
    (d.translate k).heights n = if k ≤ n then d.heights (n - k) else ⊤ := by
  rw [heights_def, expand_translate, InfiniteSlopeData.heights_translate, heights_def]

end TerminalRaySlopeData

end TauCeti
