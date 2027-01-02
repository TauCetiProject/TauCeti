/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Eventual equalities of linear maps at finitely many vectors

`Filter.eventually_forall_apply_eq_of_subset_span` extracts a common filter event for a finite set
of vectors by choosing finitely many generators for their expressions.
`Module.Finite.eventually_linearMap_eq` does the same for two families of linear maps out of a
finitely generated module: if for each vector they eventually agree at it, they are eventually
equal.

## Provenance

`Filter.eventually_forall_apply_eq_of_subset_span` is generalized from the inertia argument in Tau
Ceti's period ring theory, adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Crystalline/Regularity.lean`.
-/

public section

open Filter

/-- If the elements of `D` are eventually fixed pointwise, any linear extension of the
action on `D` eventually fixes a given finite subset of its span, uniformly in the extension. -/
theorem Filter.eventually_forall_apply_eq_of_subset_span
    {B G M : Type*} [Semiring B] [AddCommMonoid M] [Module B M] {l : Filter G}
    {D : Set M} (σ : G → M → M) (hf : ∀ d ∈ D, ∀ᶠ g in l, σ g d = d)
    (T : Finset M) (hT : (T : Set M) ⊆ Submodule.span B D) :
    ∀ᶠ g in l, ∀ β : Module.End B M, (∀ d ∈ D, β d = σ g d) → ∀ t ∈ T, β t = t := by
  obtain ⟨U, hU, hTU⟩ := Submodule.subset_span_finite_of_subset_span hT
  filter_upwards [(Filter.eventually_all_finset U).mpr fun d hd ↦ hf d (hU hd)] with g hg β hβ t ht
  exact LinearMap.eqOn_span (f := β) (g := LinearMap.id)
    (fun d hd ↦ (hβ d (hU hd)).trans (hg d hd)) (hTU ht)

/-- Two families of linear maps out of a finitely generated module are eventually equal if for each
vector they eventually agree at it. -/
theorem Module.Finite.eventually_linearMap_eq {R S M P ι : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid M] [Module R M] [Module.Finite R M] [AddCommMonoid P] [Module S P]
    {l : Filter ι} {F F' : ι → M →ₛₗ[σ] P} (h : ∀ x, ∀ᶠ i in l, F i x = F' i x) :
    ∀ᶠ i in l, F i = F' i := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  filter_upwards [(eventually_all_finset s).2 fun x _ ↦ h x] with i hi
  exact LinearMap.ext_on hs hi
