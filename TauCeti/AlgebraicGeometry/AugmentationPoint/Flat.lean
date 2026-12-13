/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.RingTheory.Flat.TrivSqZeroExt
import TauCeti.RingTheory.Ideal.Pure

/-!
# Nonflat affine thickenings and the dual-number augmentation

For a surjection with nonzero kernel contained in the nilradical,
`Flat.SpecMap_iff` transports `RingHom.not_flat_of_surjective_of_ker_le_jacobson` to spectra.
In particular, the dual-number augmentation section of `AlgHom.specSplitEpi` over a nonzero
ring is not flat, by the simp rule `TauCeti.not_flat_fstHom`.

The graph of this section nevertheless projects isomorphically to its parameter.
-/

open AlgebraicGeometry CategoryTheory

example {R S : CommRingCat} (φ : R ⟶ S) (hsurj : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ≤ nilradical R) (hne : RingHom.ker φ.hom ≠ ⊥) :
    ¬ Flat (Spec.map φ) := by
  simpa only [Flat.SpecMap_iff] using
    φ.hom.not_flat_of_surjective_of_ker_le_jacobson hsurj
      (hker.trans (Ideal.radical_le_jacobson.trans Ideal.jacobson_bot.le)) hne

example {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ Flat (TrivSqZeroExt.fstHom R R R).specSplitEpi.section_ := by
  simp
