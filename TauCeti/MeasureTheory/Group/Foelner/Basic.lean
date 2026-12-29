/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FoelnerFilter

/-!
# Følner families under eventual equality

Mathlib's `IsFoelner G μ l F` says that the sets `F i` are eventually measurable with finite
nonzero measure along `l`, and that their relative translation boundaries
`μ ((g • F i) ∆ F i) / μ (F i)` tend to zero along `l` for every `g : G`. Each clause only sees the
sets `F i` for `i` eventually along `l`, so being a Følner family depends only on the germ of `F`
at `l`: two families that agree eventually along `l` are Følner families together. With Mathlib's
`IsFoelner.mono` (passage to a finer filter) and `IsFoelner.comp_tendsto` (reindexing), this lets
one change a Følner family on a set of indices that is negligible for `l`, for instance on finitely
many terms of a Følner sequence along `atTop`.

## Main results

* `IsFoelner.congr'` and `Filter.EventuallyEq.isFoelner_iff`: a family that agrees eventually
  along `l` with a Følner family is a Følner family, with the additive versions
  `IsAddFoelner.congr'` and `Filter.EventuallyEq.isAddFoelner_iff`.
* `IsFoelner.eventually_nonempty` and `IsAddFoelner.eventually_nonempty`: the sets of a Følner
  family are eventually nonempty.
-/

public section

open Filter

variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {l : Filter ι} {F F' : ι → Set X}

/-- A family of sets that agrees eventually along `l` with a Følner family along `l` is itself a
Følner family along `l`. -/
@[to_additive /-- A family of sets that agrees eventually along `l` with an additive Følner family
along `l` is itself an additive Følner family along `l`. -/]
theorem IsFoelner.congr' (hF : IsFoelner G μ l F) (h : F =ᶠ[l] F') : IsFoelner G μ l F' :=
  (isFoelner_iff_tendsto l F').2 (((isFoelner_iff_tendsto l F).1 hF).congr' h)

/-- Two families of sets that agree eventually along `l` are Følner families along `l` together. -/
@[to_additive isAddFoelner_iff /-- Two families of sets that agree eventually along `l` are
additive Følner families along `l` together. -/]
theorem Filter.EventuallyEq.isFoelner_iff (h : F =ᶠ[l] F') :
    IsFoelner G μ l F ↔ IsFoelner G μ l F' :=
  ⟨fun hF ↦ hF.congr' h, fun hF ↦ hF.congr' h.symm⟩

/-- The sets of a Følner family are eventually nonempty. -/
@[to_additive /-- The sets of an additive Følner family are eventually nonempty. -/]
theorem IsFoelner.eventually_nonempty (hF : IsFoelner G μ l F) : ∀ᶠ i in l, (F i).Nonempty :=
  hF.eventually_meas_ne_zero.mono fun _ h ↦ MeasureTheory.nonempty_of_measure_ne_zero h
