/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# Principal lattices in a function field

At a place, the order of a nonzero generator determines its lattice. Inclusion of
principal lattices reverses the order of the generators.
-/

public section

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- A nonzero scalar belongs to a principal lattice exactly when its order is at
least that of the generator. -/
theorem mem_span_singleton_iff_ord_le (a b : Fˣ) :
    (a : F) ∈ Submodule.span P.integers.toSubring {(b : F)} ↔ P.ord b ≤ P.ord a := by
  rw [← sub_nonneg, ← P.ord_div a.ne_zero b.ne_zero, ← P.mem_integers_iff_ord_nonneg,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    rw [show (a : F) / b = (r : F) from (div_eq_iff b.ne_zero).mpr hr.symm]
    exact r.property
  · exact fun h ↦ ⟨⟨_, h⟩, div_mul_cancel₀ _ b.ne_zero⟩

/-- Two nonzero generators give the same lattice precisely when their orders agree. -/
theorem span_singleton_eq_iff_ord_eq (a b : Fˣ) :
    Submodule.span P.integers.toSubring {(a : F)} =
      Submodule.span P.integers.toSubring {(b : F)} ↔ P.ord a = P.ord b := by
  rw [le_antisymm_iff, Submodule.span_le, Submodule.span_le, Set.singleton_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
    P.mem_span_singleton_iff_ord_le, P.mem_span_singleton_iff_ord_le, and_comm, ← le_antisymm_iff]

end TauCeti.Place
