/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Faithful
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.RepresentationTheory.Langlands.LHom.ChangeOfPinning

/-!
# Checks for the change of pinning on L-groups and L-homomorphisms

Let `D` and `D'` be absolute root data of a reductive group `G` over a field `k`, for two choices of
the maximal torus and the base, and let pinned groups over `ℤ` realize the duals.

* A pinned isomorphism over the canonical equivalence of the dual root data gives an isomorphism of
  the Galois forms of the L-group.
* The same holds for the Weil forms, for every homomorphism from a group `W` to the Galois group.

For a group over an algebraically closed field of characteristic zero with an outer action:

* The L-groups for any two pinnings are isomorphic.
* For the trivial outer action the two factors of the L-group commute, so it is their direct
  product.

For two reductive groups over a field and dual groups over a topological field of characteristic
zero:

* The L-homomorphisms between the Weil forms of the L-groups, for two choices of the absolute root
  data, the dual groups and the pinnings, are in bijection, and admissible ones correspond to each
  other.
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

section LHom

variable {k E : Type v} [Field k] [Field E] [CharZero E] [TopologicalSpace E]
  [IsTopologicalSemiring E] {G₁ G₂ : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₂ X₂ Y₂ ι₂' X₂' Y₂' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₂']
  [AddCommGroup Y₂'] {D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁} {D₁' : AbsoluteRootData G₁ ι₁' X₁' Y₁'}
  {D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂} {D₂' : AbsoluteRootData G₂ ι₂' X₂' Y₂'}
  {A A' B B' : _root_.CommHopfAlgCat.{v} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E B] [Algebra.Smooth E B]
  [Algebra.FiniteType E B'] [Algebra.Smooth E B'] {r s : ℕ} {p : Pinning E A r}
  {p' : Pinning E A' r} {q : Pinning E B s} {q' : Pinning E B' s}
  {M : p.torus.RootModel p.borel D₁.base.flip} {M' : p'.torus.RootModel p'.borel D₁'.base.flip}
  {N : q.torus.RootModel q.borel D₂.base.flip} {N' : q'.torus.RootModel q'.borel D₂'.base.flip}
  {e : A ≅ A'} {d : B ≅ B'}
  (he : M.IsPinnedIso M' (RootPairing.Equiv.symm _ _ (D₁.comparison D₁' (.refl _)).flip) e)
  (hd : N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D₂.comparison D₂' (.refl _)).flip) d)
  {W : Type*} [Group W] [TopologicalSpace W] (f : W →* Field.absoluteGaloisGroup k)
  (L : M.PinnedAction ((D₁.base.dualGaloisAction D₁.basedGaloisAction).comp f))
  (L' : M'.PinnedAction ((D₁'.base.dualGaloisAction D₁'.basedGaloisAction).comp f))
  (K : N.PinnedAction ((D₂.base.dualGaloisAction D₂.basedGaloisAction).comp f))
  (K' : N'.PinnedAction ((D₂'.base.dualGaloisAction D₂'.basedGaloisAction).comp f))

include he hd in
/-- For two reductive groups, the L-homomorphisms between the Weil forms of their L-groups for two
choices correspond to each other, and so do the admissible ones. -/
example : ∃ F : LHom L.coordinate K.coordinate ≃ LHom L'.coordinate K'.coordinate,
    ∀ φ, (F φ).IsAdmissible ↔ φ.IsAdmissible :=
  ⟨LHom.changeOfPinning he L L'
      (fun _ ↦ (D₁.autCongr_comparison_dualGaloisAction D₁'
        (GaloisPoints.scalarConj_refl_hom_of_conjIso_eq_refl GaloisPoints.conjIso_one)).symm)
      hd K K' (fun _ ↦ (D₂.autCongr_comparison_dualGaloisAction D₂'
        (GaloisPoints.scalarConj_refl_hom_of_conjIso_eq_refl GaloisPoints.conjIso_one)).symm),
    LHom.isAdmissible_changeOfPinning_iff _ _ _ _ _ _ _ _⟩

end LHom

end TauCeti.Langlands.LGroup.ChangeOfPinningChecks
