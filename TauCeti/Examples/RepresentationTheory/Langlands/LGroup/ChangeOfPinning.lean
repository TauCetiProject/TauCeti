/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.RepresentationTheory.Langlands.LGroup.OuterAction

/-!
# Checks for the change of pinning on L-groups

Let `D` and `D'` be absolute root data of a reductive group `G` over a field `k`, for two choices of
the maximal torus and the base, and let pinned groups over `ℤ` realize the duals.

* A pinned isomorphism over the canonical equivalence of the dual root data gives an isomorphism of
  the Galois forms of the L-group.
* The same holds for the Weil forms, for every homomorphism from a group `W` to the Galois group.

For a group over an algebraically closed field of characteristic zero with an outer action:

* The L-groups for any two pinnings are isomorphic.
* For the trivial outer action the two factors of the L-group commute, so it is their direct
  product.
-/

namespace TauCeti.Langlands.LGroup.ChangeOfPinningChecks

open _root_.CategoryTheory SplitMaximalTorus.RootModel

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
  changeOfPinning K he L L' fun _ ↦ (D.autCongr_comparison_dualGaloisAction D'
    (GaloisPoints.scalarConj_refl_hom_of_conjIso_eq_refl GaloisPoints.conjIso_one)).symm

/-- The Weil forms of the L-group for two choices of the maximal torus and the base are
isomorphic. -/
noncomputable example {W : Type*} [Group W] (f : W →* Field.absoluteGaloisGroup k) :
    LGroup (L.comp f).coordinate K ≃* LGroup (L'.comp f).coordinate K :=
  changeOfPinning K he (L.comp f) (L'.comp f)
    fun _ ↦ (D.autCongr_comparison_dualGaloisAction D'
      (GaloisPoints.scalarConj_refl_hom_of_conjIso_eq_refl GaloisPoints.conjIso_one)).symm

section OuterAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ} (P P' : Pinning k H r) {Γ : Type*} [Group Γ]
  (K : Type*) [CommRing K] [Algebra k K]

/-- The L-groups of an outer action for two pinnings are isomorphic. -/
noncomputable example (μ : Γ →* Aut H ⧸ H.innerAut.range) :
    LGroup (P.pinnedLift μ) K ≃* LGroup (P'.pinnedLift μ) K :=
  outerCongr (P.pinnedLift_mem_pinnedAut μ) (P'.pinnedLift_mem_pinnedAut μ) (Iso.refl H)
    (fun _ ↦ by simp) K

/-- For the trivial outer action the two factors of the L-group commute. -/
example (y : WithConv (H →ₐ[k] K)) (γ : Γ) :
    Commute (SemidirectProduct.inl y : LGroup (P.pinnedLift (1 : Γ →* _)) K)
      (SemidirectProduct.inr γ) :=
  commute_inl_inr_of_mem_ker (by rw [Pinning.ker_pinnedLift, MonoidHom.ker_one]; trivial) y

end OuterAction

end TauCeti.Langlands.LGroup.ChangeOfPinningChecks
