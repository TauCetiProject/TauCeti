/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import TauCeti.Data.ENat.LeastBound

/-!
# Resolution dimension relative to a class of objects

For a nonzero object, the resolution dimension is the least length of a finite
resolution by objects satisfying `P`, or infinity if none exists. The zero object
has dimension `⊥`, as for projective and injective dimension. Applying the same
construction to `P.op` measures coresolution length.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)
  {X Y : C} {d : ℕ}

open scoped Classical in
/-- The least length of a `P`-resolution, with value `⊥` on zero objects and
`⊤` on nonzero objects admitting no finite `P`-resolution. -/
noncomputable def resolutionDimension (X : C) : WithBot ℕ∞ :=
  if IsZero X then ⊥ else ↑(leastENatBound fun n ↦ P.hasFiniteResolutionOfLength n X)

open scoped Classical in
/-- On nonzero objects the resolution dimension is the infimum in `ℕ∞` of the
possible resolution lengths. On zero objects it is `⊥`. -/
theorem resolutionDimension_def (X : C) :
    P.resolutionDimension X =
      if IsZero X then ⊥ else ↑(leastENatBound fun n ↦ P.hasFiniteResolutionOfLength n X) := (rfl)

/-- Only zero objects have resolution dimension `⊥`. -/
@[simp]
theorem resolutionDimension_eq_bot_iff : P.resolutionDimension X = ⊥ ↔ IsZero X := by
  simp [resolutionDimension_def]

/-- A natural value is the least length of a resolution of a nonzero object. -/
theorem resolutionDimension_eq_natCast_iff :
    P.resolutionDimension X = d ↔ ¬ IsZero X ∧
      IsLeast {n : ℕ | P.hasFiniteResolutionOfLength n X} d := by
  rw [resolutionDimension_def, ← WithBot.coe_natCast]
  split
  · next hX => simp [hX]
  · next hX =>
      rw [WithBot.coe_inj, leastENatBound_eq_natCast_iff, and_iff_right hX]
      exact ⟨fun ⟨hd, hlt⟩ ↦ ⟨hd, fun m hm ↦ le_of_not_gt fun h ↦ hlt m h hm⟩,
        fun ⟨hd, hl⟩ ↦ ⟨hd, fun _ h hm ↦ h.not_ge (hl hm)⟩⟩

/-- For a nonempty class, infinite resolution dimension detects the absence
of a finite resolution. -/
@[simp]
theorem resolutionDimension_eq_top_iff [P.Nonempty] :
    P.resolutionDimension X = ⊤ ↔ ¬ P.hasFiniteResolution X := by
  rw [resolutionDimension_def, hasFiniteResolution_iff]
  split
  · next hX =>
      exact iff_of_false bot_ne_top
        (not_not.mpr ⟨1, P.hasFiniteResolutionOfLength_one_of_isZero hX⟩)
  · rw [← WithBot.coe_top, WithBot.coe_inj, leastENatBound_eq_top_iff, not_exists]

/-- For an arbitrary class, a natural bound means that the object is zero or
admits a resolution of at most the given length. The zero object need not
admit a resolution by objects of the class. -/
theorem resolutionDimension_le_iff_isZero_or_exists :
    P.resolutionDimension X ≤ d ↔ IsZero X ∨ ∃ n ≤ d, P.hasFiniteResolutionOfLength n X := by
  rw [resolutionDimension_def, ← WithBot.coe_natCast]
  split
  · next hX => exact iff_of_true bot_le (.inl hX)
  · next hX => rw [or_iff_right hX, WithBot.coe_le_coe, leastENatBound_le_iff]

variable [P.IsClosedUnderIsomorphisms]

/-- Resolution dimension is invariant under isomorphism when `P` is. -/
theorem resolutionDimension_eq_of_iso (e : X ≅ Y) :
    P.resolutionDimension X = P.resolutionDimension Y := by
  rw [resolutionDimension_def, resolutionDimension_def, e.isZero_iff]
  congr 3
  exact funext fun _ ↦ propext (prop_iff_of_iso _ e)

variable [P.ContainsZero]

/-- A natural upper bound means that some resolution has at most that length. -/
theorem resolutionDimension_le_iff :
    P.resolutionDimension X ≤ d ↔ ∃ n ≤ d, P.hasFiniteResolutionOfLength n X := by
  rw [resolutionDimension_le_iff_isZero_or_exists]
  exact or_iff_right_of_imp fun hX ↦ ⟨0, Nat.zero_le _, .zero _ (P.prop_of_isZero hX)⟩

/-- Resolution dimension at most zero detects membership in the class. -/
@[simp]
theorem resolutionDimension_le_zero_iff : P.resolutionDimension X ≤ 0 ↔ P X := by
  rw [← Nat.cast_zero (R := WithBot ℕ∞), resolutionDimension_le_iff]
  simp [← hasFiniteResolutionOfLength.property]

end CategoryTheory.ObjectProperty
