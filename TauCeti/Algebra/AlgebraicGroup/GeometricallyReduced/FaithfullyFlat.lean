/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Flat
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective

/-!
# Faithfully flat homomorphisms to geometrically reduced affine groups

A homomorphism between affine groups over an arbitrary field, with geometrically reduced target, is
faithfully flat exactly when it is dominant. Neither group need be of finite type, the source group
may be nonreduced and the homomorphism need not be finite. The criterion by injectivity of the
coordinate map does not need the target to be reduced: it is
`CommHopfAlgCat.Hom.faithfullyFlat_iff_injective`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 1.65(a) and 1.70.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}
  [Algebra.IsGeometricallyReduced k H]

/-- Dominance is equivalent to faithful flatness for a homomorphism between affine groups with
geometrically reduced target. No finiteness assumption is needed, nor perfection of the field. -/
theorem faithfullyFlat_iff_dominant_of_isGeometricallyReduced (f : H ⟶ K) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat ↔
      DenseRange (PrimeSpectrum.comap f.hom.toAlgHom.toRingHom) := by
  have : IsReduced H := Algebra.isReduced_of_isGeometricallyReduced k
  rw [CommHopfAlgCat.Hom.faithfullyFlat_iff_injective,
    RingHom.denseRange_comap_iff_injective]
  exact iff_of_eq (congrArg Function.Injective
    ((AlgHom.coe_toRingHom f.hom.toAlgHom).trans (BialgHom.coe_toAlgHom f.hom))).symm

end TauCeti.CommHopfAlgCat
