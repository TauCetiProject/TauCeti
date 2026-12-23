/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Fppf descent of immersions

A morphism of schemes whose base change along a surjective flat morphism `p : S' ⟶ S` locally of
finite presentation is an immersion is an immersion (Stacks, Lemma 35.24.1 (02YM)). Since `p` is
open and surjective, the range of `g : X ⟶ S` is locally closed when its inverse image under `p` is.
On the open subscheme of `S` in which this range is closed, `g` is a closed immersion by fpqc
descent of closed immersions.

With `TauCeti.AlgebraicGeometry.presheaf_of_isSheaf_of_fppfCover` it follows that for a morphism
`f : F ⟶ h_S` from an fppf sheaf to a scheme, being representable by an immersion, an open immersion
or a closed immersion can be tested on an fppf covering of `S`.

## Main results

* `AlgebraicGeometry.IsImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation`:
  immersions satisfy fppf descent. The instances of the same name in the namespaces
  `IsClosedImmersion` and `IsOpenImmersion` are the statements for closed and open immersions.

## References

* [Stacks Project, Lemma 35.24.1](https://stacks.math.columbia.edu/tag/02YM)
-/

public section

open CategoryTheory Limits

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

/-- **Immersions satisfy fppf descent** (Stacks, Lemma 35.24.1 (02YM)). A morphism whose base
change along a surjective, flat morphism locally of finite presentation is an immersion is itself an
immersion. -/
instance IsImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong @IsImmersion.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have := IsImmersion.isStableUnderBaseChange.{u}.respectsIso
  refine .mk' fun {S' X S p g} _ ⟨⟨_, _⟩, _⟩ (h : IsImmersion _) ↦ ?_
  -- The range of `g` is locally closed, since its inverse image under the open quotient map `p` is.
  have hg : IsLocallyClosed (Set.range g) := by
    rw [← p.isOpenQuotientMap.isLocallyClosed_preimage_iff, ← Scheme.Pullback.range_fst]
    exact h.isLocallyClosed_range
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
