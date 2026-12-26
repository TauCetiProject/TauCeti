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

* `TauCeti.restrictBlock`: the restriction of a configuration to a block `K × Λ'` of curves and
  times.
* `TauCeti.restrictTime`: the restriction of a configuration to some times.

## Main results

* `ContinuousMap.IsStrictlyOrdered.restrictBlock`, `ContinuousMap.IsStrictlyOrdered.restrictTime`:
  both restrictions preserve strict ordering.
* `TauCeti.restrictTime_restrictTime`, `TauCeti.restrictBlock_restrictTime`,
  `TauCeti.restrictTime_restrictBlock`: restricting twice is a single restriction.
-/

public section

open Set

namespace TauCeti

variable {ι : Type*} [TopologicalSpace ι] {T R : Type*}
  [TopologicalSpace T] [TopologicalSpace R] {Λ Λ' Λ'' : Set T}

/-- The restriction of a line configuration to the block `K × Λ'`, that is, to the curves in `K` and
the times in `Λ'`. -/
def restrictBlock (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) : C(K × Λ', R) :=
  L.comp (.prodMap ⟨Subtype.val, continuous_subtypeVal⟩ (.inclusion h))

/-- The restricted configuration has the same values. -/
@[simp]
theorem restrictBlock_apply (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, R)) (p : K × Λ') :
    restrictBlock K h L p = L (p.1, inclusion h p.2) := (rfl)

/-- Restriction to some curves and times is continuous. -/
@[fun_prop]
theorem continuous_restrictBlock (K : Set ι) (h : Λ' ⊆ Λ) :
    Continuous (restrictBlock (R := R) K h) :=
  ContinuousMap.continuous_precomp _

/-- Restriction to some curves and times preserves strict ordering. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.restrictBlock [Preorder ι] [Preorder R]
    {L : C(ι × Λ, R)} (hL : L.IsStrictlyOrdered) (K : Set ι) (h : Λ' ⊆ Λ) :
    (restrictBlock K h L).IsStrictlyOrdered := by
  unfold TauCeti.restrictBlock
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

/-- Restricting to the same set of times changes nothing. -/
@[simp]
theorem restrictTime_self (h : Λ ⊆ Λ) (L : C(ι × Λ, R)) : restrictTime h L = L := by
  ext p
  simp

/-- Restricting twice in time is a single restriction in time. -/
@[simp]
theorem restrictTime_restrictTime (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ) (L : C(ι × Λ, R)) :
    restrictTime h (restrictTime h' L) = restrictTime (h.trans h') L := by
  ext p
  simp

/-- The composition of two restrictions in time is a single restriction in time. -/
@[simp]
theorem restrictTime_comp_restrictTime (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ) :
    restrictTime (ι := ι) (R := R) h ∘ restrictTime h' = restrictTime (h.trans h') :=
  funext (restrictTime_restrictTime h h')

/-- Restricting to some curves and times first and then further in time is a single restriction. -/
@[simp]
theorem restrictTime_restrictBlock (K : Set ι) (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ) (L : C(ι × Λ, R)) :
    restrictTime h (restrictBlock K h' L) = restrictBlock K (h.trans h') L := by
  ext p
  simp

/-- Restricting in time first and then to some curves and times is a single restriction. -/
@[simp]
theorem restrictBlock_restrictTime (K : Set ι) (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ)
    (L : C(ι × Λ, R)) :
    restrictBlock K h (restrictTime h' L) = restrictBlock K (h.trans h') L := by
  ext p
  simp

end TauCeti
