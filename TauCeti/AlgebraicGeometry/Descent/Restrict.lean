/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Fpqc descent over an open of the base, and off a family of sections

Let `Q` be a class of morphisms stable under base change, such as the surjective, flat and
quasi-compact morphisms. Let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y` along a morphism
`πY : Y' ⟶ Y` in `Q`, and let `P` be a property of morphisms that is stable under base change
and descends along `Q`, such as being finite, étale, smooth, or finite and étale for the fpqc
class. For every open `U` of `Y`, the restriction of `f'` over `πY⁻¹ U` is the base change of the
restriction of `f` over `U` along `πY ∣_ U` (`CategoryTheory.IsPullback.restrictTarget`), which is
again in `Q`. Hence `f'` has `P` over `πY⁻¹ U` exactly when `f` has `P` over `U`
(`CategoryTheory.IsPullback.morphismRestrict_preimage_iff`).

The open sets of interest are complements of sections. Let `Y'` be the base change of
`p : Y ⟶ S` along `t : S' ⟶ S` in `Q`, for instance
`Spec K' ⟶ Spec K` for a field extension `K'/K`. Given sections `sᵢ` of `p` and their base
changes `s'ᵢ`, the preimage in `Y'` of the image of `sᵢ` is the image of `s'ᵢ`
(`AlgebraicGeometry.Scheme.Pullback.range_section_of_isPullback`). So the complement of the images
of the `s'ᵢ` is the preimage of the complement of the images of the `sᵢ`, and `f'` has `P` off
the sections `s'ᵢ` exactly when `f` has `P` off the sections `sᵢ`
(`CategoryTheory.IsPullback.morphismRestrict_iff_of_sections`). In particular a cover of `Y` that
becomes finite étale off finitely many branch sections after extending the constant field was
already finite étale off those sections
(`CategoryTheory.IsPullback.isFinite_and_etale_morphismRestrict_iff_of_sections`). The analogous
statement for geometric integrality, with no open restriction, is the descent instance
`AlgebraicGeometry.GeometricallyIntegral.descendsAlong_surjective`.

For `q : Y ⟶ S`, an open `U` of `Y` and `t : S' ⟶ S`, the base change `U_{S'} ⟶ Y_{S'}` of the
inclusion of `U` is an open immersion onto the preimage of `U`. So a property respecting
isomorphisms holds for the base change of `f : X ⟶ Y_{S'}` to `U_{S'}` exactly when it holds for
the restriction of `f` over the preimage of `U`
(`AlgebraicGeometry.pullback_snd_mapSnd_iff_morphismRestrict`). This translates between the two
ways of saying that a morphism to a base change is, say, étale over an open of the original scheme.

## Main results

* `CategoryTheory.IsPullback.morphismRestrict_preimage_iff`: `f'` has `P` over `πY⁻¹ U` iff `f`
  has `P` over `U`.
* `CategoryTheory.IsPullback.morphismRestrict_iff_of_sections`: `f'` has `P` off the base-changed
  sections iff `f` has `P` off the original sections.
* `CategoryTheory.IsPullback.isFinite_and_etale_morphismRestrict_iff_of_sections`: the case of
  finite étale morphisms.
* `AlgebraicGeometry.pullback_snd_mapSnd_iff_morphismRestrict`: base change to `U_{S'}` is
  restriction over the preimage of `U`.

## References

* The Stacks Project, Chapter *Descent*, Section 35.23 (properties of morphisms local in the fpqc
  topology on the target).
-/

public section

open AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

/-- **Descent over an open of the base.** Let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y`
along `πY : Y' ⟶ Y`, where `πY` lies in a class `Q` stable under base change, and let `P` be
stable under base change and descend along `Q` (for instance `Q` the surjective, flat and
quasi-compact morphisms and `P` satisfying fpqc descent). For every open `U` of `Y`, the
restriction of `f'` over `πY⁻¹ U` has `P` iff the restriction of `f` over `U` has `P`. -/
theorem morphismRestrict_preimage_iff {P Q : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] [P.DescendsAlong Q]
    {X Y X' Y' : Scheme.{u}} {πX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {πY : Y' ⟶ Y}
    (H : IsPullback πX f' f πY) (hπY : Q πY) (U : Y.Opens) :
    P (f' ∣_ πY ⁻¹ᵁ U) ↔ P (f ∣_ U) := by
  have hsq := H.restrictTarget (le_refl (πY ⁻¹ᵁ U))
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hsq
  exact MorphismProperty.iff_of_isPullback hsq.flip
    (Q.of_isPullback (isPullback_morphismRestrict πY U).flip hπY)

/-- **Descent off a family of sections.** Let `Y'` be the base change of `p : Y ⟶ S` along
`t : S' ⟶ S` in a class `Q` stable under base change (for instance `Q` the surjective, flat and
quasi-compact morphisms and `t` the morphism `Spec K' ⟶ Spec K` of a field extension `K'/K`), and
let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y`. Let `sᵢ` be sections of `p` and `s'ᵢ`
sections of `Y' ⟶ S'` lying over them, let `U` be the complement of the images of the `sᵢ` and
`U'` that of the images of the `s'ᵢ`. For `P` stable under base change and descending along `Q`,
the restriction of `f'` over `U'` has `P` iff the restriction of `f` over `U` has `P`. -/
theorem morphismRestrict_iff_of_sections {P Q : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] [P.DescendsAlong Q]
    {S S' X Y X' Y' : Scheme.{u}} {p : Y ⟶ S} {q : Y' ⟶ S'} {t : S' ⟶ S} {πY : Y' ⟶ Y}
    (hY : IsPullback πY q p t) (ht : Q t)
    {πX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} (H : IsPullback πX f' f πY)
    {ι : Type*} {s : ι → (S ⟶ Y)} (hs : ∀ i, s i ≫ p = 𝟙 S) {s' : ι → (S' ⟶ Y')}
    (hs' : ∀ i, s' i ≫ q = 𝟙 S') (w : ∀ i, s' i ≫ πY = t ≫ s i)
    {U : Y.Opens} (hU : (U : Set Y) = (⋃ i, Set.range (s i))ᶜ)
    {U' : Y'.Opens} (hU' : (U' : Set Y') = (⋃ i, Set.range (s' i))ᶜ) :
    P (f' ∣_ U') ↔ P (f ∣_ U) := by
  obtain rfl : U' = πY ⁻¹ᵁ U := by
    ext1
    simp only [hU', Scheme.Hom.coe_preimage, hU, Set.preimage_compl, Set.preimage_iUnion,
      Scheme.Pullback.range_section_of_isPullback hY (hs _) (hs' _) (w _)]
  exact H.morphismRestrict_preimage_iff (Q.of_isPullback hY.flip ht) U

/-- **Finite étaleness off a family of sections descends along fpqc base change**, for instance
along an extension of the constant field. In the setting of
`CategoryTheory.IsPullback.morphismRestrict_iff_of_sections`, `f'` is finite and étale over the
complement `U'` of the base-changed sections iff `f` is finite and étale over the complement `U`
of the original sections. -/
theorem isFinite_and_etale_morphismRestrict_iff_of_sections
    {S S' X Y X' Y' : Scheme.{u}} {p : Y ⟶ S} {q : Y' ⟶ S'} {t : S' ⟶ S} {πY : Y' ⟶ Y}
    (hY : IsPullback πY q p t) [Surjective t] [Flat t] [QuasiCompact t]
    {πX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} (H : IsPullback πX f' f πY)
    {ι : Type*} {s : ι → (S ⟶ Y)} (hs : ∀ i, s i ≫ p = 𝟙 S) {s' : ι → (S' ⟶ Y')}
    (hs' : ∀ i, s' i ≫ q = 𝟙 S') (w : ∀ i, s' i ≫ πY = t ≫ s i)
    {U : Y.Opens} (hU : (U : Set Y) = (⋃ i, Set.range (s i))ᶜ)
    {U' : Y'.Opens} (hU' : (U' : Set Y') = (⋃ i, Set.range (s' i))ᶜ) :
    IsFinite (f' ∣_ U') ∧ Etale (f' ∣_ U') ↔ IsFinite (f ∣_ U) ∧ Etale (f ∣_ U) := by
  -- Instance search does not find the `inf` instances for these `MorphismProperty`s.
  have : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : (@Surjective ⊓ @Flat ⊓ @QuasiCompact :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    MorphismProperty.DescendsAlong.inf
  exact hY.morphismRestrict_iff_of_sections (P := @IsFinite ⊓ @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ H hs hs' w hU hU'

end CategoryTheory.IsPullback

namespace AlgebraicGeometry

open CategoryTheory Limits

/-- **Base change to an open is restriction over its preimage.** Let `q : Y ⟶ S`, let `U` be an
open of `Y` and `t : S' ⟶ S`. For a morphism `f : X ⟶ Y_{S'}` to the base change of `Y`, a property
`P` respecting isomorphisms holds for the base change of `f` along `U_{S'} ⟶ Y_{S'}` iff it holds
for the restriction of `f` over the preimage of `U` in `Y_{S'}`. -/
theorem pullback_snd_mapSnd_iff_morphismRestrict (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {S S' X Y : Scheme.{u}} (t : S' ⟶ S) (q : Y ⟶ S) (U : Y.Opens) (f : X ⟶ pullback t q) :
    P (pullback.snd f (pullback.mapSnd t q (U.ι ≫ q) U.ι rfl)) ↔
      P (f ∣_ pullback.snd t q ⁻¹ᵁ U) := by
  -- `U_{S'} ⟶ Y_{S'}` is the base change of `U ⟶ Y` along `Y_{S'} ⟶ Y`, so its range is the
  -- preimage of `U`.
  have hU : pullback.snd t q ⁻¹ᵁ U = (pullback.mapSnd t q (U.ι ≫ q) U.ι rfl).opensRange := by
    rw [← Scheme.preimage_opensRange_of_isPullback (isPullback_mapSnd_snd U.ι q rfl t).flip,
      Scheme.Opens.opensRange_ι]
  rw [hU]
  exact (P.arrow_mk_iso_iff (morphismRestrictOpensRange f _)).symm

end AlgebraicGeometry
