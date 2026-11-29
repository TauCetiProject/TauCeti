/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Peaks of bounded functions into a normed group

A **peak** (`TauCeti.IsPeak`) of a bounded function `F : X → E` into a seminormed additive group
`E` is a point `x : X` where `‖F x‖` strictly exceeds half of the supremum `⨆ y, ‖F y‖`. Any
bounded function into a seminormed additive group that attains a strictly positive norm has a peak
(`TauCeti.exists_isPeak_of_norm_pos`), and in particular every nonzero bounded function into a
normed additive group attains a peak (`TauCeti.exists_isPeak`). At any peak `x`, we have `F x ≠ 0`
and `‖F y‖ ≤ 2 * ‖F x‖` for all `y : X`.

## Main definitions

* `TauCeti.IsPeak`: a point `x` where a bounded function `F : X → E` satisfies
  `(⨆ y, ‖F y‖) / 2 < ‖F x‖`.

## Main results

* `TauCeti.isPeak_iff`: characterization of `IsPeak F x` as boundedness of `y ↦ ‖F y‖` together
  with `(⨆ y, ‖F y‖) / 2 < ‖F x‖`.
* `TauCeti.IsPeak.norm_le`: at a peak `x`, every value has norm at most `2 * ‖F x‖`.
* `TauCeti.IsPeak.ne_zero`: a function is nonzero at any peak.
* `TauCeti.IsPeak.of_norm_le`: any point with norm at least that of a peak is a peak.
* `TauCeti.exists_isPeak_of_norm_pos`: every bounded function into a seminormed additive group
  taking a value of strictly positive norm attains a peak.
* `TauCeti.exists_isPeak`: every nonzero bounded function into a normed additive group attains a
  peak.

## Attribution

Adapted from `New.Rows.IsPeak` and `New.Rows.exists_isPeak` in
`src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary (possibly noncommutative) seminormed and normed additive groups.
-/

public section

namespace TauCeti

/-- A **peak** of a bounded function `F : X → E` is a point `x : X` where `‖F x‖` exceeds half
of `⨆ y, ‖F y‖`. -/
structure IsPeak {X E : Type*} [SeminormedAddGroup E] (F : X → E) (x : X) : Prop where
  /-- The norms `‖F y‖` are bounded above. -/
  bddAbove : BddAbove (Set.range fun y : X ↦ ‖F y‖)
  /-- The norm at `x` strictly exceeds half of the supremum. -/
  half_lt : (⨆ y : X, ‖F y‖) / 2 < ‖F x‖

/-- A point `x` is a peak of `F` if and only if `y ↦ ‖F y‖` is bounded above and
`(⨆ y, ‖F y‖) / 2 < ‖F x‖`. -/
theorem isPeak_iff {X E : Type*} [SeminormedAddGroup E] {F : X → E} {x : X} :
    IsPeak F x ↔ BddAbove (Set.range fun y : X ↦ ‖F y‖) ∧ (⨆ y : X, ‖F y‖) / 2 < ‖F x‖ :=
  ⟨fun h ↦ ⟨h.bddAbove, h.half_lt⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsPeak

variable {X E : Type*} [SeminormedAddGroup E] {F : X → E} {x y : X}

/-- At a peak `x` of `F`, every value has norm at most `2 * ‖F x‖`. -/
theorem norm_le (hx : IsPeak F x) (y : X) : ‖F y‖ ≤ 2 * ‖F x‖ := by
  linarith [le_ciSup hx.bddAbove y, hx.half_lt]

/-- A function is nonzero at any peak. -/
@[grind →]
theorem ne_zero (hx : IsPeak F x) : F x ≠ 0 :=
  ne_zero_of_norm_ne_zero (by linarith [le_ciSup hx.bddAbove x, hx.half_lt])

/-- Any point where `‖F‖` is at least as large as at a peak is also a peak. -/
theorem of_norm_le (hx : IsPeak F x) (hxy : ‖F x‖ ≤ ‖F y‖) : IsPeak F y :=
  ⟨hx.bddAbove, hx.half_lt.trans_le hxy⟩

end IsPeak

/-- Every bounded function `F : X → E` into a seminormed additive group that takes a value of
strictly positive norm has a peak. -/
theorem exists_isPeak_of_norm_pos {X E : Type*} [SeminormedAddGroup E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hpos : ∃ y : X, 0 < ‖F y‖) :
    ∃ x : X, IsPeak F x := by
  obtain ⟨y, hy⟩ := hpos
  have hsup : 0 < ⨆ y : X, ‖F y‖ := hy.trans_le (le_ciSup hbdd y)
  have _ : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (half_lt_self hsup)
  exact ⟨x, hbdd, hx⟩

/-- Every nonzero bounded function `F : X → E` into a normed additive group has a peak. -/
theorem exists_isPeak {X E : Type*} [NormedAddGroup E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x :=
  exists_isPeak_of_norm_pos hbdd <| by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hF₀
    exact ⟨y, norm_pos_iff.mpr hy⟩

end TauCeti
