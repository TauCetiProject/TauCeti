/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Fppf descent of immersions

A morphism of schemes whose base change along a surjective flat morphism `p : S' ⟶ S` locally of
finite presentation is an immersion is an immersion (Stacks, Lemma 35.24.1 (02YM)). Since `p` is
open and surjective, the range of `g : X ⟶ S` is locally closed when its inverse image under `p` is.
On the open subscheme of `S` in which this range is closed, `g` is a closed immersion by fpqc
descent of closed immersions.

It follows, with the descent of representability by separated locally quasi-finite morphisms, that
for a morphism `f : F ⟶ h_S` from an fppf sheaf to a scheme, being representable by an immersion, an
open immersion or a closed immersion can be tested on an fppf covering of `S`.

## Main results

* `AlgebraicGeometry.IsImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation`:
  immersions satisfy fppf descent. The instances of the same name in the namespaces
  `IsClosedImmersion` and `IsOpenImmersion` are the statements for closed and open immersions.
* `TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_fppfCover`: a property of morphisms of schemes
  which satisfies fppf descent and implies being separated and locally quasi-finite is fppf-local on
  the target for morphisms from an fppf sheaf to a scheme.
* `TauCeti.AlgebraicGeometry.presheaf_ι_of_isSheaf_of_fppfCover`: the case of a subsheaf of the
  functor of points of a scheme.

## References

* [Stacks Project, Lemma 35.24.1](https://stacks.math.columbia.edu/tag/02YM)
* [Stacks Project, Lemma 80.5.2](https://stacks.math.columbia.edu/tag/046J), the statement for
  sheaves.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- **Closed immersions satisfy fppf descent.** -/
instance IsClosedImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong @IsClosedImmersion.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  -- Mathlib's fpqc-to-fppf instance is stated for a bundled `MorphismProperty`, which instance
  -- search does not unify with `@IsClosedImmersion`, so its input is supplied as a local instance.
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    IsClosedImmersion.descendsAlong_surjective_inf_flat_inf_quasiCompact
  exact (inferInstance : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation))

/-- **Open immersions satisfy fppf descent.** -/
instance IsOpenImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong @IsOpenImmersion.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  -- As for closed immersions.
  let P : MorphismProperty Scheme.{u} := @IsOpenImmersion
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  exact (inferInstance : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation))

/-- The range of a morphism is locally closed if the range of its base change along a surjective
flat morphism locally of finite presentation is. -/
private lemma isLocallyClosed_range_of_isLocallyClosed_range_fst {X S S' : Scheme.{u}} (p : S' ⟶ S)
    (g : X ⟶ S) [Surjective p] [Flat p] [LocallyOfFinitePresentation p]
    (h : IsLocallyClosed (Set.range (pullback.fst p g))) : IsLocallyClosed (Set.range g) := by
  rw [Scheme.Pullback.range_fst] at h
  rw [isLocallyClosed_iff_isOpen_coborder] at h ⊢
  rw [coborder_preimage p.isOpenMap p.continuous] at h
  exact (p.isOpenMap.isQuotientMap p.continuous p.surjective).isOpen_preimage.1 h

/-- **Immersions satisfy fppf descent** (Stacks, Lemma 35.24.1 (02YM)). A morphism whose base
change along a surjective, flat morphism locally of finite presentation is an immersion is itself an
immersion. -/
instance IsImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong @IsImmersion.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have := IsImmersion.isStableUnderBaseChange.{u}.respectsIso
  refine .mk' fun {S' X S p g} _ ⟨⟨_, _⟩, _⟩ (h : IsImmersion _) ↦ ?_
  have hg := isLocallyClosed_range_of_isLocallyClosed_range_fst p g h.isLocallyClosed_range
  -- `g` factors through the open subscheme `U` in which its range is closed.
  let U : S.Opens := ⟨coborder (Set.range g), hg.isOpen_coborder⟩
  let g' : X ⟶ U := IsOpenImmersion.lift U.ι g (by simpa [U] using subset_coborder)
  have hfac : g' ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  suffices IsClosedImmersion g' from hfac ▸ inferInstance
  have hclosed : IsClosed (Set.range g') := by
    have : Set.range g' = U.ι ⁻¹' Set.range g := by
      rw [← hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.preimage_image_eq _ U.ι.isOpenEmbedding.injective]
    rw [this]
    exact isClosed_preimage_val_coborder
  -- The base change of `g'` to the inverse image of `U` is an immersion with closed range.
  have hpb := (IsPullback.of_hasPullback (p ∣_ U) g').paste_horiz
    (isPullback_morphismRestrict p U).flip
  rw [hfac] at hpb
  have : IsImmersion (pullback.fst (p ∣_ U) g' ≫ (p ⁻¹ᵁ U).ι) := by
    rw [← hpb.isoPullback_hom_fst]
    infer_instance
  have : IsImmersion (pullback.fst (p ∣_ U) g') := .of_comp _ (p ⁻¹ᵁ U).ι
  have hrange : IsClosed (Set.range (pullback.fst (p ∣_ U) g')) := by
    rw [Scheme.Pullback.range_fst]
    exact hclosed.preimage (p ∣_ U).continuous
  have : Surjective (p ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹_› U
  exact MorphismProperty.of_pullback_fst_of_descendsAlong
    (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := p ∣_ U) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (IsClosedImmersion.of_isPreimmersion _ hrange)

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- **Fppf descent of representability.** Let `P` be a property of morphisms of schemes which is
stable under base change, local on the target, satisfies fppf descent, and implies being locally of
finite type, locally quasi-finite and separated. Let `F` be an fppf sheaf on schemes and
`f : F ⟶ h_S` a morphism. If the base changes of `f` to the members of an fppf covering of `S` are
representable by morphisms of schemes with `P`, then so is `f`. -/
theorem presheaf_of_isSheaf_of_fppfCover {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {S : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (f : F ⟶ yoneda.obj S) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (pullback.snd f (yoneda.map (𝒰.f i)))) : P.presheaf f := by
  have hf := presheaf_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated_of_isSheaf hF f 𝒰
    fun i ↦ MorphismProperty.relative_monotone hP _ (h i)
  -- `f` is represented by a morphism of schemes `g`.
  let g := hf.rep.snd (𝟙 (yoneda.obj S))
  have hg := hf.rep.isPullback (𝟙 (yoneda.obj S))
  have : IsIso (hf.rep.fst (𝟙 (yoneda.obj S))) := hg.isIso_fst_of_isIso
  have hw : hf.rep.fst (𝟙 (yoneda.obj S)) ≫ f = yoneda.map g := hg.w.trans (Category.comp_id _)
  rw [← P.presheaf.cancel_left_of_respectsIso (hf.rep.fst (𝟙 (yoneda.obj S))) f, hw]
  refine MorphismProperty.relative_map
    (MorphismProperty.of_pullback_snd_of_fppfCover g 𝒰 fun i ↦ ?_)
  -- The base change of `g` to a member of the covering represents that of `f`.
  have hpb := ((IsPullback.of_hasPullback g (𝒰.f i)).map yoneda)
  rw [← hw] at hpb
  have hsnd : IsPullback (yoneda.map (pullback.fst g (𝒰.f i)) ≫ hf.rep.fst (𝟙 (yoneda.obj S)))
      (yoneda.map (pullback.snd g (𝒰.f i))) f (yoneda.map (𝒰.f i)) := by
    simpa using (hpb.flip.paste_vert (.of_vert_isIso (fst := hf.rep.fst (𝟙 (yoneda.obj S)) ≫ f)
      (snd := hf.rep.fst (𝟙 (yoneda.obj S))) (f := 𝟙 _) (g := f) ⟨by simp⟩)).flip
  refine MorphismProperty.of_relative_map (F := yoneda) ?_
  rw [← hsnd.isoPullback_hom_snd]
  exact (P.presheaf.cancel_left_of_respectsIso _ _).2 (h i)

/-- Let `P` be a property of morphisms of schemes which is stable under base change, local on the
target, satisfies fppf descent, and implies being locally of finite type, locally quasi-finite and
separated. If the restrictions of a subsheaf `G ⊆ h_S` to the members of an fppf covering of `S` are
representable by morphisms with `P`, then so is `G`. -/
theorem presheaf_ι_of_isSheaf_of_fppfCover {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hP : P ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    {S : Scheme.{u}} (G : Subfunctor (yoneda.obj S))
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G.toFunctor)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P.presheaf (G.preimage (yoneda.map (𝒰.f i))).ι) : P.presheaf G.ι := by
  refine presheaf_of_isSheaf_of_fppfCover hP hG G.ι 𝒰 fun i ↦ ?_
  have hpb := (G.isPullback_fromPreimage (yoneda.map (𝒰.f i))).flip
  rw [← hpb.isoPullback_inv_snd]
  exact (P.presheaf.cancel_left_of_respectsIso _ _).2 (h i)

end TauCeti.AlgebraicGeometry
