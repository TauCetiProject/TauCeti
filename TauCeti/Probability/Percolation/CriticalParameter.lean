/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The critical parameter of a nondecreasing function on the unit interval

A percolation model has a percolation probability `θ(p)`, a nondecreasing function of the parameter
`p ∈ [0, 1]` with `θ(0) = 0`, and its critical probability is the supremum of the parameters with
`θ(p) = 0`. This file has the part of the theory that only uses these properties of `θ`, for a
function `f` on the unit interval. The critical probabilities of bond percolation on `ℤ^d`
(`TauCeti.criticalProb`) and on trees (`TauCeti.LocallyFiniteTree.criticalProb`) are instances.

## Main definitions

* `TauCeti.criticalParam f`: the supremum of the parameters `p ∈ [0, 1]` with `f p = 0`.

## Main statements

* `TauCeti.le_criticalParam`, `TauCeti.criticalParam_le`: the characterisation as a supremum.
* `TauCeti.eq_zero_of_lt_criticalParam`, `TauCeti.pos_of_criticalParam_lt`: a nondecreasing `f` with
  `f 0 = 0` vanishes below the critical parameter and is positive above it.
-/

public section

open unitInterval

namespace TauCeti

variable {α : Type*} [Zero α] {f : I → α} {p : I}

/-- The critical parameter of `f`: the supremum of the parameters `p ∈ [0, 1]` with `f p = 0`. -/
noncomputable def criticalParam (f : I → α) : ℝ :=
  sSup (Subtype.val '' {p : I | f p = 0})

theorem criticalParam_def (f : I → α) :
    criticalParam f = sSup (Subtype.val '' {p : I | f p = 0}) :=
  (rfl)

/-- Every zero of `f` is at most its critical parameter. -/
theorem le_criticalParam (hp : f p = 0) : (p : ℝ) ≤ criticalParam f :=
  le_csSup ⟨1, by rintro _ ⟨q, -, rfl⟩; exact unitInterval.le_one q⟩ ⟨p, hp, rfl⟩

/-- If `f 0 = 0`, the critical parameter of `f` is at most every bound on the zeros of `f`. -/
theorem criticalParam_le (h0 : f 0 = 0) {a : ℝ} (h : ∀ p : I, f p = 0 → (p : ℝ) ≤ a) :
    criticalParam f ≤ a :=
  csSup_le ⟨0, 0, h0, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

/-- The critical parameter is nonnegative. -/
theorem criticalParam_nonneg (f : I → α) : 0 ≤ criticalParam f :=
  Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact unitInterval.nonneg q)

/-- The critical parameter is at most one. -/
theorem criticalParam_le_one (f : I → α) : criticalParam f ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨q, -, rfl⟩; exact unitInterval.le_one q) zero_le_one

variable [PartialOrder α]

/-- A nondecreasing function with `f 0 = 0` vanishes below its critical parameter. -/
theorem eq_zero_of_lt_criticalParam (hf : Monotone f) (h0 : f 0 = 0) (hp : p < criticalParam f) :
    f p = 0 := by
  rw [criticalParam_def] at hp
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup (.image _ ⟨0, h0⟩) hp
  exact le_antisymm (hq ▸ hf hpq.le) (h0 ▸ hf unitInterval.nonneg')

/-- A nondecreasing function with `f 0 = 0` is positive above its critical parameter. -/
theorem pos_of_criticalParam_lt (hf : Monotone f) (h0 : f 0 = 0) (hp : criticalParam f < p) :
    0 < f p :=
  (h0 ▸ hf unitInterval.nonneg' : 0 ≤ f p).lt_of_ne' fun h ↦ (le_criticalParam h).not_gt hp

end TauCeti
