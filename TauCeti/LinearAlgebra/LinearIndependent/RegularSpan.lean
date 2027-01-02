/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.OrzechProperty

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Linear independence from regular multiples in a span

Over a semiring with the Orzech property, a finite family is linearly independent if its span
contains right-regular scalar multiples of an independent family with the same index type.

The proof extracts the span comparison from the original proof of
`TauCeti.TypeAHeckeAlgebra.linearIndependent_laurentRepresentation_Tw`.
-/

public section

/-- Let `u` and `v` be families in an additive commutative monoid with a semimodule structure
over a semiring with the Orzech property, indexed by the same finite type. If `v` is
independent and the span of `u` contains a right-regular scalar multiple of each `v i`,
then `u` is independent. -/
theorem LinearIndependent.of_exists_isRightRegular_smul_mem_span_range {R M ι : Type*}
    [Semiring R] [OrzechProperty R] [AddCommMonoid M] [Module R M] [Finite ι] {v u : ι → M}
    (hv : LinearIndependent R v)
    (h : ∀ i, ∃ d : R, IsRightRegular d ∧ d • v i ∈ Submodule.span R (Set.range u)) :
    LinearIndependent R u := by
  cases subsingleton_or_nontrivial R with
  | inl hR => exact linearIndependent_of_subsingleton
  | inr hR =>
    let := Fintype.ofFinite ι
    choose d hd hmem using h
    rw [linearIndependent_iff_card_le_finrank_span]
    have := Module.Finite.span_of_finite R (Set.finite_range u)
    exact (finrank_span_eq_card (hv.smul_of_isRightRegular hd)).ge.trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)))
