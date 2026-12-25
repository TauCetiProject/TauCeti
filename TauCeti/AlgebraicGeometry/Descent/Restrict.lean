/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Fpqc descent over an open of the base, and off a family of sections

Let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y` along a surjective, flat and quasi-compact
morphism `πY : Y' ⟶ Y`, and let `P` be a property of morphisms that is stable under base change
and satisfies fpqc descent, such as being finite, étale, smooth, or finite and étale. For every
open `U` of `Y`, the restriction of `f'` over `πY⁻¹ U` is the base change of the restriction of
`f` over `U` along `πY ∣_ U`, which is again surjective, flat and quasi-compact. Hence `f'` has
`P` over `πY⁻¹ U` exactly when `f` has `P` over `U`
(`CategoryTheory.IsPullback.morphismRestrict_preimage_iff`).

The open sets of interest are complements of sections. Let `Y'` be the base change of
`p : Y ⟶ S` along a surjective, flat and quasi-compact `t : S' ⟶ S`, for instance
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

## Main results

* `CategoryTheory.IsPullback.morphismRestrict_preimage_iff`: `f'` has `P` over `πY⁻¹ U` iff `f`
  has `P` over `U`.
* `CategoryTheory.IsPullback.morphismRestrict_iff_of_sections`: `f'` has `P` off the base-changed
  sections iff `f` has `P` off the original sections.
* `CategoryTheory.IsPullback.isFinite_and_etale_morphismRestrict_iff_of_sections`: the case of
  finite étale morphisms.

## References

* The Stacks Project, Chapter *Descent*, Section 35.23 (properties of morphisms local in the fpqc
  topology on the target).
-/

public section

open AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

/-- **Fpqc descent over an open of the base.** Let `f' : X' ⟶ Y'` be the base change of
`f : X ⟶ Y` along a surjective, flat and quasi-compact `πY : Y' ⟶ Y`, and let `P` be stable under
base change and satisfy fpqc descent. For every open `U` of `Y`, the restriction of `f'` over
`πY⁻¹ U` has `P` iff the restriction of `f` over `U` has `P`. -/
theorem morphismRestrict_preimage_iff {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    {X Y X' Y' : Scheme.{u}} {πX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {πY : Y' ⟶ Y}
    (H : IsPullback πX f' f πY) [Surjective πY] [Flat πY] [QuasiCompact πY] (U : Y.Opens) :
    P (f' ∣_ πY ⁻¹ᵁ U) ↔ P (f ∣_ U) := by
  have hle : f' ⁻¹ᵁ πY ⁻¹ᵁ U ≤ πX ⁻¹ᵁ f ⁻¹ᵁ U := fun x hx ↦ by
    simpa only [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, H.w] using hx
  -- Restricting the square of `H` over `U` gives a square of the same shape.
  have hsq : IsPullback (πX.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ πY ⁻¹ᵁ U) hle) (f' ∣_ πY ⁻¹ᵁ U) (f ∣_ U)
      (πY ∣_ U) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
      Scheme.Hom.isPullback_resLE H le_rfl le_rfl (inf_eq_right.mpr hle).symm
  exact MorphismProperty.iff_of_isPullback (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip
    ⟨⟨IsZariskiLocalAtTarget.restrict ‹_› U, inferInstance⟩, inferInstance⟩

/-- **Fpqc descent off a family of sections.** Let `Y'` be the base change of `p : Y ⟶ S` along
a surjective, flat and quasi-compact `t : S' ⟶ S` (for instance `Spec K' ⟶ Spec K` for a field
extension `K'/K`), and let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y`. Let `sᵢ` be sections
of `p` and `s'ᵢ` sections of `Y' ⟶ S'` lying over them, let `U` be the complement of the images
of the `sᵢ` and `U'` that of the images of the `s'ᵢ`. For `P` stable under base change and
satisfying fpqc descent, the restriction of `f'` over `U'` has `P` iff the restriction of `f` over
`U` has `P`. -/
theorem morphismRestrict_iff_of_sections {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    {S S' X Y X' Y' : Scheme.{u}} {p : Y ⟶ S} {q : Y' ⟶ S'} {t : S' ⟶ S} {πY : Y' ⟶ Y}
    (hY : IsPullback πY q p t) [Surjective t] [Flat t] [QuasiCompact t]
    {πX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} (H : IsPullback πX f' f πY)
    {ι : Type*} {s : ι → (S ⟶ Y)} (hs : ∀ i, s i ≫ p = 𝟙 S) {s' : ι → (S' ⟶ Y')}
    (hs' : ∀ i, s' i ≫ q = 𝟙 S') (w : ∀ i, s' i ≫ πY = t ≫ s i)
    {U : Y.Opens} (hU : (U : Set Y) = (⋃ i, Set.range (s i))ᶜ)
    {U' : Y'.Opens} (hU' : (U' : Set Y') = (⋃ i, Set.range (s' i))ᶜ) :
    P (f' ∣_ U') ↔ P (f ∣_ U) := by
  have : Surjective πY := MorphismProperty.of_isPullback hY.flip ‹_›
  have : Flat πY := MorphismProperty.of_isPullback hY.flip ‹_›
  have : QuasiCompact πY := MorphismProperty.of_isPullback hY.flip ‹_›
  obtain rfl : U' = πY ⁻¹ᵁ U := by
    ext1
    simp only [hU', Scheme.Hom.coe_preimage, hU, Set.preimage_compl, Set.preimage_iUnion,
      Scheme.Pullback.range_section_of_isPullback hY (hs _) (hs' _) (w _)]
  exact H.morphismRestrict_preimage_iff U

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
  -- Instance search does not find the two `inf` instances for this `MorphismProperty`.
  have : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    MorphismProperty.DescendsAlong.inf
  exact hY.morphismRestrict_iff_of_sections (P := @IsFinite ⊓ @Etale) H hs hs' w hU hU'

end CategoryTheory.IsPullback
