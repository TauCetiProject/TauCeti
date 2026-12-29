/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Sites.ComposeAndSheafify
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Forgetting and extending scalars for sheaves of modules

Let `R` be a sheaf of rings on a site `(C, J)`. Mathlib's `SheafOfModules.toSheaf R` sends a
sheaf of `R`-modules to its underlying abelian sheaf, and knows that this functor preserves and
reflects finite limits. This file supplies the missing half: it preserves every shape of colimits
that abelian groups have, in particular finite colimits, hence carries short exact sequences of
sheaves of modules to short exact sequences of abelian sheaves.

For module-valued sheaves, extension of scalars is Mathlib's `Sheaf.composeAndSheafify`
applied to `ModuleCat.extendScalars`. It is a left adjoint by `Sheaf.adjunction`, and for
a flat coefficient map it also preserves finite limits, hence is exact. The flatness input is
`RingHom.Flat.preservesHomology_extendScalars`, which works across coefficient universes.
Inclusion of sheaves, sectionwise composition and sheafification then preserve the required
finite limits.

## Main declarations

* `TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf`: `SheafOfModules.toSheaf`
  preserves colimits of any shape that exists in `AddCommGrpCat`;
* `TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf`: `SheafOfModules.toSheaf` preserves
  finite colimits;
* `TauCeti.SheafOfModules.shortExact_map_toSheaf`: a short exact sequence of sheaves of modules
  stays short exact after forgetting the module structures.
* `SheafOfModules.epi_iff_isLocallySurjective`: a morphism of sheaves of modules is an epimorphism
  if and only if it is locally surjective, that is, every section of the target lifts locally.
* `SheafOfModules.isLocallySurjective_val_of_epi`: an epimorphism of sheaves of modules is locally
  surjective on sections.
* `CategoryTheory.Sheaf.mem_ker_sheafCompose_forget₂_map_iff`: a section of a sheaf of
  `R`-modules restricts to zero exactly when it does in the underlying abelian sheaf;
* `CategoryTheory.Sheaf.preservesEpimorphisms_sheafCompose_forget₂_moduleCat` and
  `CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat`: the same statement for
  sheaves with values in `ModuleCat R` over a fixed ring `R`, whose underlying abelian sheaf is
  obtained by applying `forget₂ (ModuleCat R) AddCommGrpCat` sectionwise.
* `CategoryTheory.Sheaf.preservesHomology_sheafCompose_forget₂_moduleCat`: forgetting the module
  structures sectionwise preserves homology, so it commutes with the homology of complexes of
  sheaves of `R`-modules.
* `CategoryTheory.Sheaf.preservesFiniteColimits_sheafCompose_forget₂_moduleCat`: this
  sectionwise forgetful functor is right exact. With the left exactness given by
  `CategoryTheory.Sheaf.preservesFiniteLimits_sheafCompose` it is exact, so it induces maps on
  `Ext` groups.
* `RingHom.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat` and
  `RingHom.shortExact_map_composeAndSheafify_extendScalars_of_flat`: sheafifying sectionwise
  scalar extension preserves finite limits and short exact sequences when the coefficient
  map is flat.
* Restriction of scalars on sheaves is exact, and along a flat map it preserves injectives.
  In particular one can forget the module structure of an injective sheaf over a flat
  `ℤ`-algebra. These change-of-coefficients results adapt the approach in HodgeConjecture
  PR #184, `Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean`.

## Implementation notes

The sheafification of presheaves of modules is left adjoint to a fully faithful functor, and
composing it with `SheafOfModules.toSheaf` gives `PresheafOfModules.toPresheaf ⋙ presheafToSheaf`,
which preserves colimits because colimits of presheaves of modules are computed sectionwise and
`presheafToSheaf` is a left adjoint. `Adjunction.preservesColimitsOfShape_iff` transfers this
to `SheafOfModules.toSheaf`.

For sheaves with values in `ModuleCat R`, forgetting the module structure sectionwise is
`sheafCompose J (forget₂ (ModuleCat R) AddCommGrpCat)`. It preserves the limits that compute
kernels and monomorphisms, and it preserves epimorphisms because a morphism of sheaves is an
epimorphism exactly when it is locally surjective, a condition on underlying sets of sections.

Exactness of `SheafOfModules.toSheaf` is what makes the cohomology of a sheaf of modules, which
is defined through the underlying abelian sheaf, fit into a long exact sequence.
-/

public section

open CategoryTheory Limits

universe w w' v v' u u'

noncomputable section

section SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

namespace TauCeti

namespace SheafOfModules

open _root_.SheafOfModules

section

variable [HasWeakSheafify J AddCommGrpCat.{v}]

/-- Forgetting the module structures of sheaves of modules preserves colimits of every shape
along which abelian groups have colimits. -/
instance preservesColimitsOfShape_toSheaf (D : Type w) [Category.{w'} D]
    [HasColimitsOfShape D AddCommGrpCat.{v}] :
    PreservesColimitsOfShape D (toSheaf.{v} R) :=
  ((PresheafOfModules.sheafificationAdjunction.{v} (𝟙 R.obj)).preservesColimitsOfShape_iff
    _ D).2 <| preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{v} (𝟙 R.obj)).symm

/-- Forgetting the module structures of sheaves of modules preserves finite colimits. -/
instance preservesFiniteColimits_toSheaf : PreservesFiniteColimits (toSheaf.{v} R) where
  preservesFiniteColimits _ := inferInstance

end

/-- Forgetting the module structures of a short exact sequence of sheaves of modules leaves a
short exact sequence of abelian sheaves. -/
theorem shortExact_map_toSheaf [HasSheafify J AddCommGrpCat.{v}]
    {S : ShortComplex (_root_.SheafOfModules.{v} R)} (hS : S.ShortExact) :
    (S.map (toSheaf.{v} R)).ShortExact :=
  hS.map_of_exact _

/-- **Epimorphisms of sheaves of modules are the locally surjective morphisms.** A morphism
`f : M ⟶ N` of sheaves of modules is an epimorphism if and only if every section of `N` lifts to `M`
locally. -/
theorem _root_.SheafOfModules.epi_iff_isLocallySurjective [HasWeakSheafify J AddCommGrpCat.{v}]
    {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N) :
    Epi f ↔ PresheafOfModules.IsLocallySurjective J f.val := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{v}
  -- By definition `((toSheaf R).map f).hom` is `(PresheafOfModules.toPresheaf R.obj).map f.val`.
  exact ((toSheaf R).epi_map_iff_epi f).symm.trans (Sheaf.isLocallySurjective_iff_epi' _ _).symm

/-- An epimorphism of sheaves of modules is locally surjective on sections. -/
instance _root_.SheafOfModules.isLocallySurjective_val_of_epi [HasWeakSheafify J AddCommGrpCat.{v}]
    {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N) [Epi φ] :
    PresheafOfModules.IsLocallySurjective J φ.val :=
  (epi_iff_isLocallySurjective φ).1 inferInstance

end SheafOfModules

end TauCeti

end SheafOfModules

namespace CategoryTheory.Sheaf

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

/-- A section of a sheaf of `R`-modules lies in the kernel of a restriction map exactly when it
lies in the kernel of the corresponding restriction map of the underlying abelian sheaf. -/
lemma mem_ker_sheafCompose_forget₂_map_iff {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (s : F.obj.obj (Opposite.op V)) :
    s ∈ (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).obj.map
        i.op).hom.ker ↔ s ∈ LinearMap.ker (F.obj.map i.op).hom :=
  -- both say that `s` restricts to zero along `i`
  AddMonoidHom.mem_ker.trans (LinearMap.mem_ker (f := (F.obj.map i.op).hom)).symm

end

variable {C : Type v} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]

/-- Forgetting the module structures of sheaves of `R`-modules sectionwise preserves
epimorphisms: both epimorphisms of sheaves of modules and of abelian sheaves are the locally
surjective morphisms. -/
instance preservesEpimorphisms_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesEpimorphisms where
  preserves g _ := by
    have : IsLocallySurjective g := (isLocallySurjective_iff_epi' (φ := g)).2 inferInstance
    -- the sections and the maps on sections are the same before and after forgetting
    have : IsLocallySurjective
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map g) :=
      ⟨fun s ↦ Presheaf.imageSieve_mem J g.hom s⟩
    infer_instance

/-- Forgetting the module structures of a short exact sequence of sheaves of `R`-modules
sectionwise leaves a short exact sequence of abelian sheaves. -/
theorem shortExact_map_sheafCompose_forget₂_moduleCat
    {S : ShortComplex (Sheaf J (ModuleCat.{v} R))} (hS : S.ShortExact) :
    (S.map (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
    mono_f := inferInstanceAs (Mono ((sheafCompose J _).map S.f))
    epi_g := inferInstanceAs (Epi ((sheafCompose J _).map S.g)) }

/-- Forgetting the module structures of sheaves of `R`-modules sectionwise preserves homology: it
is additive and preserves kernels and epimorphisms. -/
instance preservesHomology_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Forgetting the module structures of sheaves of `R`-modules sectionwise preserves finite
colimits, since it preserves homology. -/
instance preservesFiniteColimits_sheafCompose_forget₂_moduleCat :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory.Sheaf

namespace RingHom

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  {R : Type v'} {S : Type v} [CommRing R] [CommRing S]

/-- Restriction of scalars on sheaves is right exact. Its sectionwise definition agrees
with sheafified restriction, which is left adjoint to sectionwise coextension. -/
lemma preservesFiniteColimits_sheafCompose_restrictScalars (φ : R →+* S)
    [HasWeakSheafify J (ModuleCat.{max v' v} R)] :
    PreservesFiniteColimits (sheafCompose J (ModuleCat.restrictScalars.{max v' v} φ)) :=
  preservesFiniteColimits_of_natIso
    (Sheaf.composeAndSheafifyIsoSheafCompose J (ModuleCat.restrictScalars.{max v' v} φ))

/-- Extension of scalars on sheaves, formed by sheafifying the sectionwise tensor product,
preserves finite limits when the coefficient ring map is flat. No flatness is needed for
preservation of colimits: this functor is already a left adjoint by `Sheaf.adjunction`. -/
lemma preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{max v' v} S)] :
    PreservesFiniteLimits
      (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{v', v, max v' v} φ)) := by
  have : (ModuleCat.extendScalars.{v', v, max v' v} φ).PreservesHomology :=
    hφ.preservesHomology_extendScalars
  have := Functor.preservesFiniteLimits_of_preservesHomology
    (ModuleCat.extendScalars.{v', v, max v' v} φ)
  exact Sheaf.preservesFiniteLimits_composeAndSheafify J
    (ModuleCat.extendScalars.{v', v, max v' v} φ)

/-- Flat extension of scalars carries short exact sequences of module-valued sheaves to
short exact sequences. Extension is sheafified; sections themselves need not form an exact
sequence on the right. -/
theorem shortExact_map_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{max v' v} S)]
    {T : ShortComplex (Sheaf J (ModuleCat.{max v' v} R))} (hT : T.ShortExact) :
    (T.map (Sheaf.composeAndSheafify J
      (ModuleCat.extendScalars.{v', v, max v' v} φ))).ShortExact := by
  have : PreservesFiniteLimits
      (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{v', v, max v' v} φ)) :=
    φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  exact hT.map_of_exact _

/-- For a flat coefficient map, restricting scalars preserves injective sheaves. The left
adjoint is sheafified extension of scalars, which preserves monomorphisms by flatness. -/
theorem preservesInjectiveObjects_sheafCompose_restrictScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{max v' v} S)] :
    (sheafCompose J (ModuleCat.restrictScalars.{max v' v} φ)).PreservesInjectiveObjects := by
  have : PreservesFiniteLimits
      (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{v', v, max v' v} φ)) :=
    φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj φ))

/-- Forgetting the scalar action preserves injective sheaves over a flat `ℤ`-algebra.
The second step, from sheaves of `ℤ`-modules to abelian sheaves, uses the equivalence of
the coefficient categories. -/
theorem preservesInjectiveObjects_sheafCompose_forget₂_of_flat
    (hS : (algebraMap ℤ S).Flat) [HasSheafify J (ModuleCat.{v} S)]
    [HasSheafify J (ModuleCat.{v} ℤ)]
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})]
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v})] :
    (sheafCompose J (forget₂ (ModuleCat.{v} S) AddCommGrpCat.{v})).PreservesInjectiveObjects := by
  let F := forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}
  have : (sheafCompose J F).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Sheaf.adjunction J F.asEquivalence.symm.toAdjunction)
  have := preservesInjectiveObjects_sheafCompose_restrictScalars_of_flat
    (J := J) (algebraMap ℤ S) hS
  change (sheafCompose J (ModuleCat.restrictScalars.{v} (algebraMap ℤ S)) ⋙
    sheafCompose J F).PreservesInjectiveObjects
  infer_instance

end RingHom

end

namespace TauCeti.SheafOfModules

/-- Filtered colimits indexed by categories in `Type` (such as `ℕ`) are exact for sheaves of
modules. This is the universe-zero case of the universe-`u` AB5 property. -/
instance instAB5OfSizeSmall {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) : AB5OfSize.{0, 0} (_root_.SheafOfModules.{u} R) :=
  AB5OfSize_of_univLE.{0, 0, u, u} _

end TauCeti.SheafOfModules
