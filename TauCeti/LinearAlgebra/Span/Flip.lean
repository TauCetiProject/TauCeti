/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic

/-!
# The spans of the rows and of the columns of a function of two variables

A function `F : α → β → R` into a commutative Noetherian ring is a matrix with rows `F a` and
columns `flip F b`, where the index types may be infinite. If its rows span a finitely generated
submodule of `β → R`, then its columns span a finitely generated submodule of `α → R`.

## Main statements

* `TauCeti.fg_span_range_flip`: the span of the columns is finitely generated if the span of the
  rows is.
-/

public section

namespace TauCeti

/-- **Row rank and column rank are finite together.** If the rows `F a` of a function
`F : α → β → R` span a finitely generated submodule of `β → R`, then its columns span a finitely
generated submodule of `α → R`. -/
theorem fg_span_range_flip {R α β : Type*} [CommRing R] [IsNoetherianRing R] {F : α → β → R}
    (hF : (Submodule.span R (Set.range F)).FG) :
    (Submodule.span R (Set.range (flip F))).FG := by
  -- If `w` generates the span of the rows and `F a = ∑ i, γ a i • w i`, then the column at `b` is
  -- the combination of the functions `γ · i` with coefficients `w i b`.
  obtain ⟨n, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hF
  have h (a : α) : ∃ γ : Fin n → R, ∑ i, γ i • w i = F a :=
    (Submodule.mem_span_range_iff_exists_fun R).1 (hw ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose γ hγ using h
  refine (Submodule.fg_span (Set.finite_range (flip γ))).of_le (Submodule.span_le.2 ?_)
  rintro _ ⟨b, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨fun i ↦ w i b, ?_⟩
  ext a
  simpa [flip, mul_comm] using congrFun (hγ a) b

end TauCeti
