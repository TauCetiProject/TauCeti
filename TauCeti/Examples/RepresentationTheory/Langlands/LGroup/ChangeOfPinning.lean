/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning

/-!
# Checks for the change of pinning on L-groups

Let `D` and `D'` be absolute root data of a reductive group `G` over a field `k`, for two choices of
the maximal torus and the base, and let pinned groups over `ℤ` realize the duals.

* A pinned isomorphism over the canonical equivalence of the dual root data gives an isomorphism of
  the Galois forms of the L-group.
* The same holds for the Weil forms, for every homomorphism from a group `W` to the Galois group.
-/

namespace TauCeti.Langlands.LGroup.ChangeOfPinningChecks

open CategoryTheory SplitMaximalTorus.RootModel

universe v

variable {k : Type v} [Field k] {G : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData G ι' X' Y'}
  {H H' : _root_.CommHopfAlgCat.{0} ℤ} [Algebra.FiniteType ℤ H] [Algebra.FiniteType ℤ H']
  [Algebra.Smooth ℤ H] [Algebra.Smooth ℤ H'] {r : ℕ} {p : Pinning ℤ H r} {p' : Pinning ℤ H' r}
  {N : p.torus.RootModel p.borel D.base.flip} {N' : p'.torus.RootModel p'.borel D'.base.flip}
  {e : H ≅ H'}
  (he : N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D.comparison D' (.refl _)).flip) e)
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))
  (L' : N'.PinnedAction (D'.base.dualGaloisAction D'.basedGaloisAction))
  (K : Type*) [CommRing K]

/-- The Galois forms of the L-group for two choices of the maximal torus and the base are
isomorphic. -/
noncomputable example : LGroup L.coordinate K ≃* LGroup L'.coordinate K :=
  changeOfPinning K he L L' fun σ ↦
    (GaloisPoints.isInnerTwist_iff.mp (GaloisPoints.isInnerTwist_refl _ _) σ).elim fun _ hg ↦
      (D.autCongr_comparison_dualGaloisAction D' hg).symm

/-- The Weil forms of the L-group for two choices of the maximal torus and the base are
isomorphic. -/
noncomputable example {W : Type*} [Group W] (f : W →* Field.absoluteGaloisGroup k) :
    LGroup (L.comp f).coordinate K ≃* LGroup (L'.comp f).coordinate K :=
  changeOfPinning K he (L.comp f) (L'.comp f)
    fun w ↦ (GaloisPoints.isInnerTwist_iff.mp (GaloisPoints.isInnerTwist_refl _ _) (f w)).elim
      fun _ hg ↦ (D.autCongr_comparison_dualGaloisAction D' hg).symm

end TauCeti.Langlands.LGroup.ChangeOfPinningChecks
