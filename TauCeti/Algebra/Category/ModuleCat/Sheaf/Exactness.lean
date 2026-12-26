/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.Algebra.Category.ModuleCat.ForgetAdjunction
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
Mathlib's `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`; inclusion of sheaves,
sectionwise composition and sheafification then preserve the required finite limits.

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
* `CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_moduleCat` and
  `CategoryTheory.preservesFiniteColimits_sheafCompose_forget₂_of_hasWeakSheafify`: on any site,
  sheaves of `R`-modules have underlying abelian sheaves, and if sheaves of modules and of abelian
  groups can be sheafified, then forgetting the module structures is right exact.
* `CategoryTheory.preservesColimitsOfShape_sheafCompose_of_preservesSheafification`,
  `CategoryTheory.preservesFiniteColimits_sheafCompose_of_preservesSheafification`: composition of
  sheaves with a functor `F` which preserves sheafification preserves the colimits that `F` does.
* `RingHom.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat` and
  `RingHom.shortExact_map_composeAndSheafify_extendScalars_of_flat`: sheafifying sectionwise
  scalar extension preserves finite limits and short exact sequences when the coefficient
  map is flat.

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
This argument is for small sites. On a site over a large category, such as the small étale site of a
scheme, `forget₂ (ModuleCat R) AddCommGrpCat` is not known to preserve the limits that the sheaf
condition involves. There right exactness holds because this functor is a left adjoint
(`CategoryTheory.isLeftAdjoint_forget₂_moduleCat`), so it preserves sheafification, and
`sheafCompose` is computed by sheafifying.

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

/-- Sheaves of `R`-modules are sheaves of abelian groups, on any site. This includes sites on large
categories, on which `forget₂ (ModuleCat R) AddCommGrpCat` is not known to preserve the limits that
the sheaf condition involves. The priority is high because on such sites the search through
`CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize` stops with a universe error. -/
instance (priority := high) CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_moduleCat
    {C : Type*} [Category* C] (J : GrothendieckTopology C) (R : Type w) [Ring R] :
    J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) where
  isSheaf P hP := by
    rw [Presheaf.isSheaf_iff_isLimit] at hP ⊢
    refine fun X S hS ↦ (hP S hS).map fun hc ↦ ?_
    -- The limit in `ModuleCat R` is preserved by the forgetful functor to types, so its underlying
    -- sections form a small type, and then `forget₂ (ModuleCat R) AddCommGrpCat` preserves it.
    have : PreservesLimit (S.arrows.diagram.op ⋙ P) (forget (ModuleCat.{w} R)) :=
      (ModuleCat.adj.{w} R).rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit
    have hc' := isLimitOfPreserves (forget (ModuleCat.{w} R)) hc
    have : Small.{w} ((S.arrows.diagram.op ⋙ P) ⋙ forget (ModuleCat.{w} R)).sections :=
      ⟨_, ⟨(Types.isLimitEquivSections hc').symm⟩⟩
    exact isLimitOfPreserves (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) hc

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

namespace CategoryTheory

section

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] (F : A ⥤ B) [J.HasSheafCompose F] [J.PreservesSheafification F]
  [HasWeakSheafify J A] [HasWeakSheafify J B]

/-- If `F` preserves sheafification and colimits of shape `K`, then composition of sheaves with `F`
preserves colimits of shape `K`. -/
lemma preservesColimitsOfShape_sheafCompose_of_preservesSheafification (K : Type*) [Category* K]
    [HasColimitsOfShape K A] [PreservesColimitsOfShape K F] :
    PreservesColimitsOfShape K (sheafCompose J F) :=
  ((sheafificationAdjunction J A).preservesColimitsOfShape_iff _ K).2 <|
    preservesColimitsOfShape_of_natIso (sheafComposeNatIso J F (sheafificationAdjunction J A)
      (sheafificationAdjunction J B))

/-- If `F` preserves sheafification and finite colimits, then composition of sheaves with `F`
preserves finite colimits. -/
lemma preservesFiniteColimits_sheafCompose_of_preservesSheafification [HasFiniteColimits A]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (sheafCompose J F) :=
  ⟨fun K _ _ ↦ preservesColimitsOfShape_sheafCompose_of_preservesSheafification J F K⟩

/-- Forgetting the module structure of sheaves of `R`-modules preserves finite colimits, on any site
on which sheaves of modules and abelian groups can be sheafified. This includes sites on large
categories. On a small site it is
`CategoryTheory.Sheaf.preservesFiniteColimits_sheafCompose_forget₂_moduleCat`. -/
instance (priority := low) preservesFiniteColimits_sheafCompose_forget₂_of_hasWeakSheafify
    (R : Type w) [Ring R] [HasWeakSheafify J (ModuleCat.{w} R)]
    [HasWeakSheafify J AddCommGrpCat.{w}] :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})) :=
  have := Sheaf.preservesSheafification_of_adjunction J
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}))
  preservesFiniteColimits_sheafCompose_of_preservesSheafification J _

end

end CategoryTheory

namespace RingHom

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  {R S : Type v} [CommRing R] [CommRing S]

/-- Extension of scalars on sheaves, formed by sheafifying the sectionwise tensor product,
preserves finite limits when the coefficient ring map is flat. No flatness is needed for
preservation of colimits: this functor is already a left adjoint by `Sheaf.adjunction`. -/
lemma preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{v} S)] :
    PreservesFiniteLimits (Sheaf.composeAndSheafify J (ModuleCat.extendScalars φ)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  infer_instance

/-- Flat extension of scalars carries short exact sequences of module-valued sheaves to
short exact sequences. Extension is sheafified; sections themselves need not form an exact
sequence on the right. -/
theorem shortExact_map_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{v} S)]
    {T : ShortComplex (Sheaf J (ModuleCat.{v} R))} (hT : T.ShortExact) :
    (T.map (Sheaf.composeAndSheafify J (ModuleCat.extendScalars φ))).ShortExact := by
  have := φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  exact hT.map_of_exact _

end RingHom

end

namespace TauCeti.SheafOfModules

/-- Filtered colimits indexed by categories in `Type` (such as `ℕ`) are exact for sheaves of
modules. This is the universe-zero case of the universe-`u` AB5 property. -/
instance instAB5OfSizeSmall {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) : AB5OfSize.{0, 0} (_root_.SheafOfModules.{u} R) :=
  AB5OfSize_of_univLE.{0, 0, u, u} _

end TauCeti.SheafOfModules
