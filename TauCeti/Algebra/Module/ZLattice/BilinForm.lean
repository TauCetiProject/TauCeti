/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Bilinear forms and full lattices

A full `ℤ`-lattice `L` in a vector space `E` over a normed field `K` spans `E`, so a `K`-bilinear
form on `E` is determined by its values on `L`.

## Main results

* `TauCeti.ZLattice.bilinForm_ext`: two bilinear forms that agree on a full lattice are equal.
-/

public section

namespace TauCeti.ZLattice

variable {K : Type*} [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L]

/-- Two bilinear forms on `E` that agree on a full lattice are equal. -/
theorem bilinForm_ext {ω ω' : LinearMap.BilinForm K E} (h : ∀ x y : L, ω x y = ω' x y) :
    ω = ω' :=
  LinearMap.ext_on (IsZLattice.span_top (K := K) (L := L)) fun x hx ↦
    LinearMap.ext_on (IsZLattice.span_top (K := K) (L := L)) fun y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩

end TauCeti.ZLattice
