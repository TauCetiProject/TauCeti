/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# The cosets of the root lattice

Let `D` be a Cartan datum with weight lattice `X`. The root lattice is the subgroup of `X` spanned
by the simple roots. The projection `D.rootCoset` of `X` onto the quotient by the root lattice is
the universal homomorphism from `X` to an abelian group that vanishes on the simple roots.

## Main definitions

* `TauCeti.CartanDatum.rootCoset`: the map sending a weight to its coset of the root lattice.

## Main results

* `TauCeti.CartanDatum.rootCoset_eq_rootCoset_iff`: two weights have the same coset exactly when
  their difference is in the root lattice.
* `TauCeti.CartanDatum.map_eq_map_of_rootCoset_eq`: a homomorphism that vanishes on the simple roots
  is constant on the cosets.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The projection of the weight lattice onto its quotient by the root lattice, the span of the
simple roots. -/
def rootCoset : X →+ X ⧸ Submodule.span ℤ (Set.range D.root) :=
  (Submodule.mkQ _).toAddMonoidHom

theorem rootCoset_apply (x : X) : D.rootCoset x = Submodule.Quotient.mk x := (rfl)

/-- The simple roots are in the trivial coset. -/
@[simp]
theorem rootCoset_root (i : ι) : D.rootCoset (D.root i) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self i))

/-- Two weights have the same coset exactly when their difference is in the root lattice. -/
theorem rootCoset_eq_rootCoset_iff {x x' : X} :
    D.rootCoset x = D.rootCoset x' ↔ x - x' ∈ Submodule.span ℤ (Set.range D.root) :=
  Submodule.Quotient.eq _

theorem rootCoset_surjective : Function.Surjective D.rootCoset :=
  Submodule.mkQ_surjective _

variable {D}

/-- A homomorphism that vanishes on the simple roots is constant on the cosets of the root
lattice. -/
theorem map_eq_map_of_rootCoset_eq {T : Type*} [AddCommGroup T] {f : X →+ T}
    (hf : ∀ i, f (D.root i) = 0) {x x' : X} (h : D.rootCoset x = D.rootCoset x') : f x = f x' := by
  have hle : Submodule.span ℤ (Set.range D.root) ≤ LinearMap.ker f.toIntLinearMap :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hf)
  have hx : f (x - x') = 0 := hle (D.rootCoset_eq_rootCoset_iff.mp h)
  rwa [map_sub, sub_eq_zero] at hx

end TauCeti.CartanDatum
