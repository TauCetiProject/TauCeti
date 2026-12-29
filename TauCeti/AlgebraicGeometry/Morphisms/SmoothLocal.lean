/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Properties of morphisms tested on smooth surjective covers of the source and of the target

A property `P` of morphisms of schemes is *smooth local on the source and on the target*,
`IsSmoothLocalAtSourceTarget P`, if it may be tested after precomposition with a smooth surjective
morphism, and after base change along one. This is what is needed to extend `P` to morphisms of
algebraic stacks by means of smooth atlases.

Only single smooth surjective morphisms occur, not jointly surjective families of smooth morphisms.
So surjectivity is included, which cannot be tested on the members of a family; and étale morphisms
are excluded, since a smooth surjective morphism need not be étale.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsSmoothLocalAtSourceTarget`: the class.
* `TauCeti.AlgebraicGeometry.IsSmoothLocalAtSourceTarget.of_descendsAlong`: a property stable under
  base change with fppf descent need only be tested on the source.
* `TauCeti.AlgebraicGeometry.IsSmoothLocalAtSourceTarget.of_isZariskiLocalAtTarget`: the same for a
  property which is Zariski local on the target and has fpqc descent.
* the instances for smooth, flat and surjective morphisms, for morphisms locally of finite
  presentation and locally of finite type, and for the conjunction of two properties.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- A property `P` of morphisms of schemes is *smooth local on the source and on the target* if it
may be tested after precomposition with a smooth surjective morphism and after base change along a
smooth surjective morphism. -/
class IsSmoothLocalAtSourceTarget (P : MorphismProperty Scheme.{u}) : Prop where
  /-- `P` may be tested after precomposition with a smooth surjective morphism. -/
  comp_iff {U' U V : Scheme.{u}} (s : U' ⟶ U) (g : U ⟶ V) [Smooth s] [Surjective s] :
    P (s ≫ g) ↔ P g
  /-- `P` may be tested after base change along a smooth surjective morphism. -/
  iff_of_isPullback {U' V' U V : Scheme.{u}} {s : U' ⟶ U} {g' : U' ⟶ V'} {g : U ⟶ V} {t : V' ⟶ V}
    (h : IsPullback s g' g t) [Smooth t] [Surjective t] : P g' ↔ P g

namespace IsSmoothLocalAtSourceTarget

variable (P Q : MorphismProperty Scheme.{u})

/-- `P` may be tested after base change along a smooth surjective morphism, for the chosen fibre
product. -/
theorem pullback_snd_iff [IsSmoothLocalAtSourceTarget P] {U V V' : Scheme.{u}} (g : U ⟶ V)
    (t : V' ⟶ V) [Smooth t] [Surjective t] : P (pullback.snd g t) ↔ P g :=
  iff_of_isPullback (.of_hasPullback g t)

/-- A property which is smooth local on the source and on the target respects isomorphisms. -/
instance (priority := low) respectsIso [IsSmoothLocalAtSourceTarget P] : P.RespectsIso :=
  .mk _ (fun e f hf ↦ (comp_iff e.hom f).2 hf) fun e f hf ↦
    (iff_of_isPullback (P := P) (s := 𝟙 _) (g' := f) (g := f ≫ e.hom) (t := e.hom)
      (.of_horiz_isIso ⟨by simp⟩)).1 hf

/-- Let `P` be stable under base change and descend along surjective, flat morphisms locally of
finite presentation. If `P` may be tested after precomposition with a smooth surjective morphism, it
is smooth local on the source and on the target. -/
theorem of_descendsAlong [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (h : ∀ ⦃U' U V : Scheme.{u}⦄ (s : U' ⟶ U) (g : U ⟶ V), Smooth s → Surjective s →
      (P (s ≫ g) ↔ P g)) : IsSmoothLocalAtSourceTarget P where
  comp_iff s g _ _ := h s g ‹_› ‹_›
  iff_of_isPullback sq _ _ :=
    MorphismProperty.iff_of_isPullback (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      sq.flip ⟨⟨‹_›, inferInstance⟩, inferInstance⟩

/-- Let `P` be stable under base change, Zariski local on the target, and descend along surjective,
flat and quasi-compact morphisms. If `P` may be tested after precomposition with a smooth surjective
morphism, it is smooth local on the source and on the target. -/
theorem of_isZariskiLocalAtTarget [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (h : ∀ ⦃U' U V : Scheme.{u}⦄ (s : U' ⟶ U) (g : U ⟶ V), Smooth s → Surjective s →
      (P (s ≫ g) ↔ P g)) : IsSmoothLocalAtSourceTarget P :=
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation P
  of_descendsAlong P h

/-- The conjunction of two properties which are smooth local on the source and on the target is. -/
instance inf [IsSmoothLocalAtSourceTarget P] [IsSmoothLocalAtSourceTarget Q] :
    IsSmoothLocalAtSourceTarget (P ⊓ Q) where
  comp_iff s g _ _ := and_congr (comp_iff s g) (comp_iff s g)
  iff_of_isPullback h _ _ := and_congr (iff_of_isPullback h) (iff_of_isPullback h)

/-- Being smooth is smooth local on the source and on the target. -/
instance smooth : IsSmoothLocalAtSourceTarget @Smooth.{u} :=
  -- Instance search does not unify the generic instance with the predicate `@Smooth`.
  have : IsZariskiLocalAtTarget @Smooth := HasRingHomProperty.instIsZariskiLocalAtTarget _
  of_isZariskiLocalAtTarget @Smooth fun _ _ _ s g _ _ ↦
    ⟨fun (_ : Smooth (s ≫ g)) ↦
      have : LocallyOfFinitePresentation g := .of_comp_surjective s g
      Smooth.of_comp_surjective s g, fun (_ : Smooth g) ↦ (inferInstance : Smooth (s ≫ g))⟩

/-- Being flat is smooth local on the source and on the target. -/
instance flat : IsSmoothLocalAtSourceTarget @Flat.{u} :=
  of_descendsAlong @Flat fun _ _ _ s g _ _ ↦
    ⟨fun (_ : Flat (s ≫ g)) ↦ Flat.of_comp_surjective s g,
      fun (_ : Flat g) ↦ (inferInstance : Flat (s ≫ g))⟩

/-- Being locally of finite presentation is smooth local on the source and on the target. -/
instance locallyOfFinitePresentation :
    IsSmoothLocalAtSourceTarget @LocallyOfFinitePresentation.{u} :=
  of_descendsAlong @LocallyOfFinitePresentation fun _ _ _ s g _ _ ↦
    (locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective s g).symm

/-- Being locally of finite type is smooth local on the source and on the target. -/
instance locallyOfFiniteType : IsSmoothLocalAtSourceTarget @LocallyOfFiniteType.{u} :=
  -- Instance search does not unify the generic instance with the predicate `@LocallyOfFiniteType`.
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  of_isZariskiLocalAtTarget @LocallyOfFiniteType fun _ _ _ s g _ _ ↦
    (locallyOfFiniteType_iff_comp_of_smooth_of_surjective s g).symm

/-- Being surjective is smooth local on the source and on the target. -/
instance surjective : IsSmoothLocalAtSourceTarget @Surjective.{u} where
  comp_iff s g _ _ := Surjective.comp_iff s g
  iff_of_isPullback {_ _ _ _ s g' g t} h _ _ :=
    ⟨fun (_ : Surjective g') ↦ by
      have : Surjective (s ≫ g) := by rw [h.w]; infer_instance
      exact Surjective.of_comp s g, fun hg ↦ MorphismProperty.of_isPullback h hg⟩

end IsSmoothLocalAtSourceTarget

end TauCeti.AlgebraicGeometry
