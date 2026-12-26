/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-!
# Cancelling a morphism to the adic spectrum of a field

Let `(L, L⁺)` be a complete Hausdorff sheafy Huber pair with `L` a field. A morphism `q` from a
nonempty locally stably sheafy adic space `Z` to `Spa(L, L⁺)` can be cancelled against morphisms
from `Spa(L, L⁺)` to affinoid adic spaces: on a nonempty affinoid open `Spa(B, B⁺)` of `Z` it is
given by a ring homomorphism `L → B`, which is injective.

## Main results

* `TauCeti.AdicSpace.IsLocallyStablySheafy.comp_injective_of_field`: `f ↦ q ≫ f` is injective on
  morphisms `f : Spa(L, L⁺) ⟶ Spa(A, A⁺)`.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open Huber ValuationSpectrum

universe u

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  {L : Type u} [Field L] [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalRing L]
  [CompleteSpace L] [T0Space L] [IsHuberRing L]

/-- **Cancelling a morphism to the adic spectrum of a field.** If `Z` is a nonempty locally stably
sheafy adic space, `L` is a field and `q : Z ⟶ Spa(L, L⁺)` is a morphism, then two morphisms
`Spa(L, L⁺) ⟶ Spa(A, A⁺)` which agree after composition with `q` are equal. -/
theorem IsLocallyStablySheafy.comp_injective_of_field {Z : AdicSpace.{u}} [Nonempty Z.obj]
    (hZ : Z.IsLocallyStablySheafy) {S : Pair A} {R : Pair L}
    {hS : IsSheafyForEveryPresentation S.plus} {hR : IsSheafyForEveryPresentation R.plus}
    (q : Z ⟶ ofPair R hR) :
    Function.Injective fun f : ofPair R hR ⟶ ofPair S hS ↦ q ≫ f := by
  intro f g h
  obtain ⟨z⟩ := ‹Nonempty Z.obj›
  -- a nonempty affinoid open `Spa(B, B⁺)` of `Z`, and the ring homomorphism `L → B` of `q` on it
  obtain ⟨B, _, _, _, _, _, _, _, -, T, hT, i, -, ⟨b, -⟩, -⟩ :=
    hZ.exists_ofPair_isOpenImmersion (TopologicalSpace.Opens.mem_top z)
  have hB : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    exact Set.eq_empty_iff_forall_notMem.1
      ((spa_eq_empty_iff_subsingleton T.plus T.isRingOfIntegralElements).2 hB) _
      (ofPairHomeomorph T hT b).property
  have hφ := congrArg (fun k ↦ (ofPairHomEquiv hS hT (i ≫ k)).toRingHom) h
  apply (ofPairHomEquiv hS hR).injective
  refine Pair.Hom.ext (RingHom.ext fun x ↦
    (ofPairHomEquiv hR hT (i ≫ q)).toRingHom.injective ?_)
  simpa [← Category.assoc] using RingHom.congr_fun hφ x

end TauCeti.AdicSpace
