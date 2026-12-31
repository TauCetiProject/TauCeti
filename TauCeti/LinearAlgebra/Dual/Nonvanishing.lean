/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Extend

/-!
# Linear forms that do not vanish at infinitely many given vectors

For a finite family of vectors, every linear form is nonzero at only finitely many indices. This
file proves the converse for families of nonzero vectors: if such a family is infinite, a single
linear form is nonzero at infinitely many of its members. No finiteness of the dimension is assumed.

## Main results

* `Module.Dual.finite_of_forall_finite_setOf_apply_ne_zero`: a family of nonzero vectors is finite
  if every linear form is nonzero at only finitely many of its members.

This is used to show that the orbit of a vector of a compact representation has finite image in the
coinvariants of each open subgroup
(`Representation.HasCompactMatrixCoefficients.finite_range_coinvariantsMk`), and for the analogous
statement modulo the centre.

## References

The proof generalizes the original Tau Ceti arguments for the averaged orbits of compact
representations, which now use this file:
`Representation.HasCompactMatrixCoefficients.finiteDimensional_span_smoothAverage` (a linear form
equal to `1` on a maximal independent set) and
`Representation.HasCompactMatrixCoefficients.hasCompactSupport_smoothAverage` (the finitely many
coordinates on the span).
-/

public section

open Set

namespace Module.Dual

/-- A family of nonzero vectors is finite if every linear form is nonzero at only finitely many of
its members. -/
theorem finite_of_forall_finite_setOf_apply_ne_zero {k V ι : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] {w : ι → V} (hw : ∀ i, w i ≠ 0)
    (h : ∀ l : Dual k V, {i | l (w i) ≠ 0}.Finite) : Finite ι := by
  -- A linear form equal to `1` on a maximal independent set `b` of members shows that `b` is
  -- finite.
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent k (range w)
  obtain ⟨l, hl⟩ := hli.exists_linearMap_forall_apply_eq fun _ ↦ (1 : k)
  have hbfin : b.Finite := by
    refine ((h l).image w).subset fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := hb hx
    exact mem_image_of_mem w ((hl ⟨w i, hx⟩).trans_ne one_ne_zero)
  -- So the span is finite-dimensional, and at each member one of finitely many coordinates is
  -- nonzero.
  have := FiniteDimensional.span_of_finite k hbfin
  rw [hspan] at this
  let c := finBasis k (Submodule.span k (range w))
  choose m hm using fun j ↦ (c.coord j).exists_extend
  refine finite_univ_iff.1 ((finite_iUnion fun j ↦ h (m j)).subset fun i _ ↦ ?_)
  by_contra hi
  refine hw i (congrArg Subtype.val (c.ext_elem
    (x := ⟨w i, Submodule.subset_span (mem_range_self i)⟩) (y := 0) fun j ↦ ?_))
  have h0 : m j (w i) = 0 := by
    by_contra h
    exact hi (mem_iUnion.2 ⟨j, mem_ofPred.2 h⟩)
  rw [map_zero, zero_apply, ← c.coord_apply, ← hm j, LinearMap.comp_apply, Submodule.subtype_apply,
    h0]

end Module.Dual
