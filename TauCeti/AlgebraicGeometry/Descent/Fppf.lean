/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# Finite locally free morphisms satisfy fppf descent

A morphism whose base change along a surjective, flat morphism locally of finite presentation is
locally of finite presentation is itself locally of finite presentation (the instance
`descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation` in the namespace
`AlgebraicGeometry.LocallyOfFinitePresentation`).
Being locally of finite presentation is local on the target, so this is Mathlib's fpqc descent of
local finite presentation in `Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`, through
Mathlib's fpqc-to-fppf descent instance in `Mathlib.AlgebraicGeometry.Morphisms.FlatDescent`.

Together with fppf descent of finite morphisms
(`AlgebraicGeometry.IsFinite.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation`)
and of flat morphisms
(`AlgebraicGeometry.Flat.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation`), this
gives fppf descent of finite locally free morphisms, that is of morphisms which are finite, flat
and locally of finite presentation
(`AlgebraicGeometry.descendsAlong_isFinite_inf_flat_inf_locallyOfFinitePresentation`).

A property which is local on the target and descends along single fppf coverings also descends
along fppf covering families
(`CategoryTheory.MorphismProperty.of_pullback_snd_of_fppfCover`): the members `Uᵢ ⟶ S` of the
family assemble into the single fppf covering `∐ Uᵢ ⟶ S`, over whose open pieces `Uᵢ` the base
change is the base change to `Uᵢ`.

## References

* The Stacks Project, *Descent*, Section 35.23 (properties local in the fpqc topology).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace LocallyOfFinitePresentation

/-- **Morphisms locally of finite presentation satisfy fppf descent.** A morphism whose base change
along a surjective, flat morphism locally of finite presentation is locally of finite presentation
is itself locally of finite presentation. -/
instance descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.DescendsAlong @LocallyOfFinitePresentation.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  -- Mathlib's fpqc-to-fppf instance is stated for a bundled `MorphismProperty`, which instance
  -- search does not unify with `@LocallyOfFinitePresentation`, so its inputs are supplied as
  -- local instances.
  let P : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
  have : IsZariskiLocalAtTarget P :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  exact (inferInstance : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation))

end LocallyOfFinitePresentation

/-- **Finite locally free morphisms satisfy fppf descent.** A morphism whose base change along a
surjective, flat morphism locally of finite presentation is finite, flat and locally of finite
presentation is itself so. -/
instance descendsAlong_isFinite_inf_flat_inf_locallyOfFinitePresentation :
    (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have : (@IsFinite ⊓ @Flat : MorphismProperty Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.DescendsAlong.inf
  MorphismProperty.DescendsAlong.inf

end AlgebraicGeometry

namespace CategoryTheory.MorphismProperty

open AlgebraicGeometry Limits

/-- **Descent along fppf covering families.** Let `P` be a property of morphisms of schemes which
is local on the target and descends along surjective, flat morphisms locally of finite
presentation. If the base changes of `g : X ⟶ S` to the members of an fppf cover of `S` have `P`,
then so does `g`. -/
theorem of_pullback_snd_of_fppfCover {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] {X S : Scheme.{u}}
    (g : X ⟶ S) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P (pullback.snd g (𝒰.f i))) : P g := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  -- `Scheme.fppfPrecoverage` is the precoverage of jointly surjective families of flat morphisms
  -- locally of finite presentation.
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S := 𝒰
  -- The members of the cover assemble into a single fppf covering `q : ∐ Uᵢ ⟶ S`.
  let q : ∐ 𝒰.X ⟶ S := Sigma.desc 𝒰.f
  have hq : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) q :=
    ⟨⟨Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun s ↦
        Set.mem_iUnion.2 (let ⟨i, x, hx⟩ := 𝒱.exists_eq s; ⟨i, x, hx⟩)),
      IsZariskiLocalAtSource.sigmaDesc fun i ↦ (𝒱.map_prop i).1⟩,
      IsZariskiLocalAtSource.sigmaDesc fun i ↦ (𝒱.map_prop i).2⟩
  refine of_pullback_snd_of_descendsAlong hq <|
    IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover 𝒰.X) fun i ↦ ?_
  -- Over the open piece `Uᵢ` of `∐ Uᵢ`, the base change along `q` is the base change to `Uᵢ`.
  have hpb := (IsPullback.of_hasPullback (pullback.snd g q) (Sigma.ι 𝒰.X i)).paste_horiz
    (IsPullback.of_hasPullback g q)
  rw [show Sigma.ι 𝒰.X i ≫ q = 𝒰.f i from Sigma.ι_comp_desc _ _] at hpb
  change P (pullback.snd (pullback.snd g q) (Sigma.ι 𝒰.X i))
  rw [← hpb.isoPullback_hom_snd, P.cancel_left_of_respectsIso]
  exact h i

end CategoryTheory.MorphismProperty
