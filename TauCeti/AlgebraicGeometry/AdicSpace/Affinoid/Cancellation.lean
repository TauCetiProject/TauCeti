/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.GlobalSections

/-!
# Cancelling a morphism to the adic spectrum of a field

Let `(L, L⁺)` be a complete Hausdorff sheafy Huber pair with `L` a field. A morphism `q` from a
nonempty adic space `Z` to `Spa(L, L⁺)` can be cancelled against morphisms from `Spa(L, L⁺)` to
affinoid adic spaces: these are determined by their maps on global sections, and the map
`L → 𝒪_Z(Z)` of `q` is injective.

## Main results

* `TauCeti.AdicSpace.comp_injective_of_field`: `f ↦ q ≫ f` is injective on morphisms
  `f : Spa(L, L⁺) ⟶ Spa(A, A⁺)`.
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

/-- **Cancelling a morphism to the adic spectrum of a field.** If `Z` is a nonempty adic space, `L`
is a field and `q : Z ⟶ Spa(L, L⁺)` is a morphism, then two morphisms `Spa(L, L⁺) ⟶ Spa(A, A⁺)`
which agree after composition with `q` are equal. -/
theorem comp_injective_of_field {Z : AdicSpace.{u}} [Nonempty Z.obj] {S : Pair A} {R : Pair L}
    {hS : IsSheafyForEveryPresentation S.plus} {hR : IsSheafyForEveryPresentation R.plus}
    (q : Z ⟶ ofPair R hR) :
    Function.Injective fun f : ofPair R hR ⟶ ofPair S hS ↦ q ≫ f := by
  intro f g h
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  obtain ⟨Q, hQ, -⟩ := hR.exists_compatible_isSheaf
  let e := ofPairIsoOfPresentation S hS P hP
  let d := ofPairIsoOfPresentation R hR Q hQ
  -- the map `L → 𝒪_Z(Z)` of `q` is injective, as `L` is a field and `Z` is nonempty
  have : Nontrivial (Z.obj.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj :=
    not_subsingleton_iff_nontrivial.1 fun hs ↦ not_isEmpty_of_nonempty Z.obj <|
      (SheafyPreAdicSpace.subsingleton_presheaf_obj_top_iff_isEmpty ⟨Z.obj, Z.property.isSheafy⟩).1
        hs
  have hq := (presentationLimitAppTop Q R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hQ (q ≫ d.hom).hom).injective
  rw [presentationLimitAppTop_eq_appTop_comp, RingHom.coe_comp] at hq
  -- so it suffices to compare global sections after composition with `q`
  rw [← cancel_epi d.inv, ← cancel_mono e.hom]
  refine ObjectProperty.hom_ext _ (presentationLimitAppTop_injective P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP (ofPresentation R Q hQ _).property.isSheafy
    (RingHom.ext fun a ↦ hq.of_comp_right
      (fun s ↦ ⟨_, presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ s⟩) ?_))
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← presentationLimitAppTop_comp,
    ← presentationLimitAppTop_comp]
  have h' : (q ≫ d.hom) ≫ (d.inv ≫ f) ≫ e.hom = (q ≫ d.hom) ≫ (d.inv ≫ g) ≫ e.hom := by
    simpa using congrArg (· ≫ e.hom) h
  exact congrArg (fun k ↦ presentationLimitAppTop P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hP k.hom a) h'

end TauCeti.AdicSpace
