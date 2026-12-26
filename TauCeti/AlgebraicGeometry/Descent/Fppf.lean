/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.MorphismProperty.Local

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
change is the base change to `Uᵢ`. The same argument works for covers by any property local on
the source (`CategoryTheory.MorphismProperty.of_pullback_snd_of_cover`). Hence a property local on
the target, stable under base change along morphisms with a property `Q` local on the source and
descending along surjective morphisms with `Q` is local at the target for the precoverage
`Scheme.precoverage Q`
(`CategoryTheory.MorphismProperty.isLocalAtTarget_precoverage_of_descendsAlong`). The fppf case is
`CategoryTheory.MorphismProperty.isLocalAtTarget_fppfPrecoverage_of_descendsAlong`.
Fppf descent gives descent along étale surjections
(`CategoryTheory.MorphismProperty.descendsAlong_surjective_inf_etale`).

A property which is stable under base change, local on the target and descends along fppf coverings
passes from a projection of a kernel pair to the morphism itself. Let
`a : yoneda.obj U ⟶ F` be representable by schemes and fppf locally surjective, with kernel pair
`yoneda.obj R` for `s, t : R ⟶ U`. A morphism `yoneda.obj T ⟶ F` lifts to `U` over the members of an
fppf covering of `T`, where the base change of `a` is a base change of `s`. So if `s` has the
property, then so does every base change of `a` to a scheme
(`CategoryTheory.MorphismProperty.presheaf_of_isKernelPair`).

Closed immersions are local at the target for the fppf precoverage. So for a morphism `q : U ⟶ X`
that generates an fppf covering sieve and has the kernel pair `R`, a morphism `X ⟶ S` is separated
exactly when `R ⟶ U ×[S] U` is a closed immersion
(`AlgebraicGeometry.isSeparated_iff_of_isKernelPair`).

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

/-- **Descent along covering families.** Let `Q` be a property of morphisms of schemes which is
local on the source, and `P` one which is local on the target and descends along surjective
morphisms with `Q`. If the base changes of `g : X ⟶ S` to the members of a `Q`-cover of `S` have
`P`, then so does `g`. -/
theorem of_pullback_snd_of_cover {P Q : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [IsZariskiLocalAtSource Q] [P.DescendsAlong (@Surjective ⊓ @Q)] {X S : Scheme.{u}}
    (g : X ⟶ S) (𝒰 : Scheme.Cover.{u} (Scheme.precoverage Q) S)
    (h : ∀ i, P (pullback.snd g (𝒰.f i))) : P g := by
  -- The members of the cover assemble into a single surjective morphism `q : ∐ Uᵢ ⟶ S` with `Q`.
  let q : ∐ 𝒰.X ⟶ S := Sigma.desc 𝒰.f
  have hq : (@Surjective ⊓ @Q) q := ⟨inferInstance, IsZariskiLocalAtSource.sigmaDesc 𝒰.map_prop⟩
  refine of_pullback_snd_of_descendsAlong hq <|
    IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover 𝒰.X) fun (i : 𝒰.I₀) ↦ ?_
  -- Over the open piece `Uᵢ` of `∐ Uᵢ`, the base change along `q` is the base change to `Uᵢ`.
  have hpb := (IsPullback.of_hasPullback (pullback.snd g q) (Sigma.ι 𝒰.X i)).paste_horiz
    (IsPullback.of_hasPullback g q)
  rw [show Sigma.ι 𝒰.X i ≫ q = 𝒰.f i from Sigma.ι_comp_desc _ _] at hpb
  have key : P (pullback.snd (pullback.snd g q) (Sigma.ι 𝒰.X i)) := by
    rw [← hpb.isoPullback_hom_snd, P.cancel_left_of_respectsIso]
    exact h i
  -- The goal is `key` up to unfolding: `Scheme.Cover.pullbackHom` is the second projection, and
  -- the member `(sigmaOpenCover 𝒰.X).f i` is `Sigma.ι 𝒰.X i` (`sigmaOpenCover_f`, proved by
  -- `rfl`). That lemma cannot be used by `rw` here, because the index of the open cover only
  -- agrees with `𝒰.I₀` up to unfolding, so the motive would not typecheck.
  exact key

/-- **Locality at the target from descent.** Let `Q` be a property of morphisms of schemes which is
local on the source, and `P` one which is local on the target, stable under base change along
morphisms with `Q` and descends along surjective morphisms with `Q`. Then `P` is local at the target
for the precoverage `Scheme.precoverage Q` of jointly surjective families of morphisms with `Q`. -/
theorem isLocalAtTarget_precoverage_of_descendsAlong (P Q : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChangeAgainst Q] [IsZariskiLocalAtSource Q]
    [P.DescendsAlong (@Surjective ⊓ @Q)] : P.IsLocalAtTarget (Scheme.precoverage Q) :=
  IsLocalAtTarget.mk_of_small.{u}
    (fun 𝒰 hf i ↦
      have := IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P := P) _
        (Scheme.Cover.map_prop 𝒰 i)
      P.pullback_snd _ _ hf)
    fun 𝒰 h ↦ of_pullback_snd_of_cover _ 𝒰 h

/-- **Fppf descent gives étale descent.** A property of morphisms of schemes which descends along
surjective, flat morphisms locally of finite presentation descends along surjective étale
morphisms. -/
theorem descendsAlong_surjective_inf_etale (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] :
    P.DescendsAlong (@Surjective ⊓ @Etale) :=
  have hle : (@Surjective ⊓ @Etale : MorphismProperty Scheme.{u}) ≤
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    fun _ _ f ⟨h₁, h₂⟩ ↦
      have : Etale f := h₂
      ⟨⟨h₁, inferInstance⟩, inferInstance⟩
  .of_le hle

/-- Fppf descent, with the conditions on the covering morphism bracketed as in
`of_pullback_snd_of_cover`. -/
private theorem descendsAlong_surjective_inf_of_descendsAlong_fppf
    (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] :
    P.DescendsAlong (@Surjective ⊓ (@Flat ⊓ @LocallyOfFinitePresentation)) :=
  (inf_assoc (@Surjective : MorphismProperty Scheme.{u}) @Flat @LocallyOfFinitePresentation) ▸
    inferInstance

/-- **Descent along fppf covering families.** Let `P` be a property of morphisms of schemes which
is local on the target and descends along surjective, flat morphisms locally of finite
presentation. If the base changes of `g : X ⟶ S` to the members of an fppf cover of `S` have `P`,
then so does `g`. -/
theorem of_pullback_snd_of_fppfCover {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] {X S : Scheme.{u}}
    (g : X ⟶ S) (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, P (pullback.snd g (𝒰.f i))) : P g := by
  have := descendsAlong_surjective_inf_of_descendsAlong_fppf P
  -- `Scheme.fppfPrecoverage` is the precoverage of jointly surjective families of flat morphisms
  -- locally of finite presentation.
  exact of_pullback_snd_of_cover (Q := @Flat ⊓ @LocallyOfFinitePresentation) g 𝒰 h

/-- A property of morphisms of schemes which is Zariski-local on the target, stable under base
change along flat morphisms locally of finite presentation and descends along surjective, flat
morphisms locally of finite presentation is local at the target for the fppf precoverage. -/
theorem isLocalAtTarget_fppfPrecoverage_of_descendsAlong (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChangeAgainst (@Flat ⊓ @LocallyOfFinitePresentation)]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] :
    P.IsLocalAtTarget Scheme.fppfPrecoverage :=
  have := descendsAlong_surjective_inf_of_descendsAlong_fppf P
  -- `Scheme.fppfPrecoverage` is defined as the precoverage of this intersection.
  Scheme.fppfPrecoverage.eq_def ▸
    isLocalAtTarget_precoverage_of_descendsAlong P (@Flat ⊓ @LocallyOfFinitePresentation)

/-- **Descent from a kernel pair.** Let `a : yoneda.obj U ⟶ F` be an fppf locally surjective
morphism of presheaves that is representable by schemes, and whose kernel pair is `yoneda.obj R` for
morphisms `s, t : R ⟶ U`. Let `P` be a property of morphisms of schemes which is stable under base
change, local on the target and descends along surjective, flat morphisms locally of finite
presentation. If `s` has `P`, then so does the base change of `a` along every morphism from a
scheme. -/
theorem presheaf_of_isKernelPair {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {R U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a] {s t : R ⟶ U}
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) (hr : yoneda.relativelyRepresentable a)
    (hs : P s) : P.presheaf a := by
  refine relative_of_snd hr fun T g ↦ ?_
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_yoneda_map_comp_eq (a := a) g g
  refine of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦ ?_
  obtain ⟨v, -, hv, -⟩ := h𝒰 i
  -- Over a member of the cover, the base change of `a` is a base change of `s`.
  have h := ((IsPullback.of_hasPullback (hr.snd g) (𝒰.f i)).map yoneda).paste_horiz
    (hr.isPullback g)
  rw [← hv] at h
  exact (relative_map (F := yoneda) hs).property _ _ _ (.of_right' h hk)

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

open Limits

/-- **Separatedness of a quotient.** Let `q : U ⟶ X` generate an fppf covering sieve, and let `R`
and `T` be the fibre products `U ×[X] U` and `U ×[S] U` for a morphism `f : X ⟶ S`. Then `f` is
separated exactly when the morphism `k : R ⟶ T` over `U` is a closed immersion. The morphism `q`
itself need not be flat. -/
theorem isSeparated_iff_of_isKernelPair {R T U X S : Scheme.{u}} {q : U ⟶ X} {f : X ⟶ S}
    {t s : R ⟶ U} {t' s' : T ⟶ U} {k : R ⟶ T}
    (hq : Sieve.generate (Presieve.singleton q) ∈ Scheme.fppfTopology X) (h : IsKernelPair q t s)
    (h' : IsKernelPair (q ≫ f) t' s') (ht : k ≫ t' = t) (hs : k ≫ s' = s) :
    IsSeparated f ↔ IsClosedImmersion k := by
  -- Mathlib's instances for `@IsClosedImmersion` are found only through this bundled name.
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have := P.isLocalAtTarget_fppfPrecoverage_of_descendsAlong
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  exact MorphismProperty.diagonal_iff_of_isKernelPair (P := P) hq h h' ht hs

end AlgebraicGeometry
