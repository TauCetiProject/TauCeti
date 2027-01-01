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
* `TauCeti.CartanDatum.rootCosetLift`: the homomorphism on the quotient induced by a homomorphism
  that vanishes on the simple roots.

## Main results

* `TauCeti.CartanDatum.rootCoset_eq_rootCoset_iff`: two weights have the same coset exactly when
  their difference is in the root lattice.
* `TauCeti.CartanDatum.rootCosetLift_rootCoset` and `TauCeti.CartanDatum.rootCoset_hom_ext`: the
  universal property of the quotient.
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

variable {D} {T : Type*}

/-- Two homomorphisms from the quotient by the root lattice are equal if they agree on the cosets of
weights. -/
theorem rootCoset_hom_ext [AddZeroClass T] {g g' : X ⧸ Submodule.span ℤ (Set.range D.root) →+ T}
    (h : g.comp D.rootCoset = g'.comp D.rootCoset) : g = g' :=
  (AddMonoidHom.cancel_right D.rootCoset_surjective).mp h

variable [AddCommGroup T] {f : X →+ T}

variable (f) in
/-- The homomorphism from the quotient by the root lattice induced by a homomorphism `f` from the
weight lattice that vanishes on the simple roots. -/
def rootCosetLift (hf : ∀ i, f (D.root i) = 0) : X ⧸ Submodule.span ℤ (Set.range D.root) →+ T :=
  (Submodule.liftQ _ f.toIntLinearMap
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hf))).toAddMonoidHom

@[simp]
theorem rootCosetLift_rootCoset (hf : ∀ i, f (D.root i) = 0) (x : X) :
    rootCosetLift f hf (D.rootCoset x) = f x := (rfl)

/-- The lift is the only homomorphism whose composite with the projection is `f`. -/
theorem eq_rootCosetLift (hf : ∀ i, f (D.root i) = 0)
    {g : X ⧸ Submodule.span ℤ (Set.range D.root) →+ T} (hg : ∀ x, g (D.rootCoset x) = f x) :
    g = rootCosetLift f hf :=
  rootCoset_hom_ext (AddMonoidHom.ext fun x => (hg x).trans (rootCosetLift_rootCoset hf x).symm)

/-- A homomorphism that vanishes on the simple roots is constant on the cosets of the root
lattice. -/
theorem map_eq_map_of_rootCoset_eq (hf : ∀ i, f (D.root i) = 0) {x x' : X}
    (h : D.rootCoset x = D.rootCoset x') : f x = f x' := by
  rw [← rootCosetLift_rootCoset hf, h, rootCosetLift_rootCoset]

end TauCeti.CartanDatum
