/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LineEnsemble.Ordering

/-!
# Restriction of line configurations

A line configuration on a set of times `Λ` is a continuous map on `ι × Λ`. It can be restricted to
some of its curves and to a smaller set of times.

## Main definitions

* `TauCeti.restrictLines`: the restriction of a configuration to some curves and times.
* `TauCeti.restrictTime`: the restriction of a configuration to some times.

## Main results

* `ContinuousMap.IsStrictlyOrdered.restrictLines`, `ContinuousMap.IsStrictlyOrdered.restrictTime`:
  both restrictions preserve strict ordering.
* `TauCeti.restrictLines_restrictTime`: restricting twice is a single restriction.
-/

public section

open Set

namespace TauCeti

variable {ι : Type*} [TopologicalSpace ι] {T R : Type*}
  [TopologicalSpace T] [TopologicalSpace R] {Λ Λ' : Set T}

/-- The restriction of a line configuration to the curves in `K` and the times in `Λ'`. -/
def restrictLines (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) : C(K × Λ', R) :=
  L.comp (.prodMap ⟨Subtype.val, continuous_subtypeVal⟩ (.inclusion h))

/-- The restricted configuration has the same values. -/
@[simp]
theorem restrictLines_apply (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) (p : K × Λ') :
    restrictLines K h L p = L (p.1, inclusion h p.2) := (rfl)

/-- Restriction to some curves and times is continuous. -/
@[fun_prop]
theorem continuous_restrictLines (K : Set ι) (h : Λ' ⊆ Λ) :
    Continuous (restrictLines (R := R) K h) :=
  ContinuousMap.continuous_precomp _

/-- Restriction to some curves and times preserves strict ordering. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.restrictLines [Preorder ι] [Preorder R]
    {L : C(ι × Λ, R)} (hL : L.IsStrictlyOrdered) (K : Set ι) (h : Λ' ⊆ Λ) :
    (restrictLines K h L).IsStrictlyOrdered := by
  unfold TauCeti.restrictLines
  exact hL.comp ⟨Subtype.val, continuous_subtypeVal⟩ (.inclusion h) (Subtype.val_strictMono _)

/-- The restriction of a line configuration to the times in `Λ'`, with all its curves. -/
def restrictTime (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) : C(ι × Λ', R) :=
  L.comp (.prodMap (.id ι) (.inclusion h))

/-- The restricted configuration has the same values. -/
@[simp]
theorem restrictTime_apply (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) (p : ι × Λ') :
    restrictTime h L p = L (p.1, inclusion h p.2) := (rfl)

/-- Restriction in time is continuous. -/
@[fun_prop]
theorem continuous_restrictTime (h : Λ' ⊆ Λ) : Continuous (restrictTime (ι := ι) (R := R) h) :=
  ContinuousMap.continuous_precomp _

/-- Restriction in time preserves strict ordering. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.restrictTime [Preorder ι] [Preorder R]
    {L : C(ι × Λ, R)} (hL : L.IsStrictlyOrdered) (h : Λ' ⊆ Λ) :
    (restrictTime h L).IsStrictlyOrdered := by
  unfold TauCeti.restrictTime
  exact hL.comp (.id ι) (.inclusion h) strictMono_id

/-- Restricting in time first and then to some curves and times is a single restriction. -/
@[simp]
theorem restrictLines_restrictTime {Λ'' : Set T} (K : Set ι) (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ)
    (L : C(ι × Λ, R)) :
    restrictLines K h (restrictTime h' L) = restrictLines K (h.trans h') L := by
  ext p
  simp

end TauCeti
