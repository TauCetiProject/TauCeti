/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.ProjectiveResolution
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.Module.Projective.Complement
public import TauCeti.Algebra.Module.Submodule.Finite
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.CategoryTheory.Functor.RingEquivEnd

/-!
# The Cartan map of a ring

For a ring `R`, the finitely generated `R`-modules and the finitely generated projective
`R`-modules are two full subcategories of `ModuleCat R`, each extension closed for the canonical
exact structure of the abelian category `ModuleCat R`. This file equips them with the induced
exact structures and constructs the homomorphism of exact Grothendieck groups

```text
c_R : K₀(proj R) ⟶ G₀(mod R)
```

induced by the inclusion of the finitely generated projectives into the finitely generated modules.
Here `K₀(proj R)` is the exact `K₀` of the finitely generated projectives and `G₀(mod R)` is the
exact `K₀` of the finitely generated modules. Over a noetherian ring the latter is the usual `G₀`
(Weibel, *The K-book*, Definition II.6.2); over a general ring the usual `G₀` is defined through
pseudo-coherent modules instead (Example II.7.1.4 and Exercise II.7.3 there). The first
structure is the split one, by
`TauCeti.finiteProjectiveModulesExactStructure_eq_split`, because a short exact sequence of
modules with projective quotient splits.

The two subcategories are essentially small — every finitely generated module is a quotient of
some `Rⁿ` — which is what makes their Grothendieck groups small types, and the Cartan map lives
in the same universe as `R`.

The main theorem is the module form of the resolution theorem: if every finitely generated
`R`-module admits a finite resolution by finitely generated projectives, then `c_R` is an
isomorphism, with inverse the alternating class of any such resolution. This is deduced from the
categorical resolution theorem `TauCeti.ExactStructure.resolutionEquiv` by factoring the Cartan
map through the modules admitting finite resolutions by finitely generated projectives. Over a
semisimple ring the hypothesis holds for the trivial reason that every module is projective
(`TauCeti.finiteModules_le_admitsFiniteResolution`), so the Cartan map is bijective
(`TauCeti.cartanMap_bijective_of_isSemisimpleRing`).

Nothing here computes a Cartan matrix; `TauCeti.cartanMatrix` is the matrix of `cartanMap` over an
Artinian ring, in the indecomposable-projective and simple bases.

## Main definitions

* `ModuleCat.isFG` and `TauCeti.finiteProjectiveModules`: the two object properties, from Mathlib
  and from `TauCeti.Algebra.Category.ModuleCat.Projective.Basic`.
* `TauCeti.finiteProjectiveModulesRegular`: the regular module `R`, as a finitely generated
  projective `R`-module.
* `TauCeti.FiniteProjectiveModules.of R P`: a finitely generated projective `R`-module `P` as an
  object of the subcategory of finitely generated projective modules.
* `TauCeti.finiteModulesExactStructure`, `TauCeti.finiteProjectiveModulesExactStructure` and
  `TauCeti.finiteProjectiveResolutionExactStructure`: the exact structures induced on them, and on
  the modules admitting finite resolutions by finitely generated projectives, by the canonical
  exact structure of `ModuleCat R`.
* `TauCeti.cartanMap`: the Cartan map `K₀(proj R) ⟶ G₀(mod R)`.
* `TauCeti.moduleResolutionEquiv`: the resolution theorem in `ModuleCat R`, comparing `K₀(proj R)`
  with the Grothendieck group of the modules admitting finite resolutions by finitely generated
  projectives.
* `TauCeti.fromFiniteProjectiveResolution` and `TauCeti.toFiniteProjectiveResolution`: the two
  comparison maps between that group and `G₀(mod R)`.
* `TauCeti.moduleEulerClassOf` and `TauCeti.moduleEulerClass`: the alternating class in
  `K₀(proj R)` determined by any finite resolution by finitely generated projectives, and the
  value at a particular resolution, evaluated by `TauCeti.moduleEulerClass_base` and
  `TauCeti.moduleEulerClass_step`.
* `TauCeti.cartanInverse` and `TauCeti.cartanEquiv`: the inverse of the Cartan map and the
  resulting isomorphism, under the hypothesis that every finitely generated module has a finite
  resolution by finitely generated projectives.

## Main results

* `TauCeti.FiniteProjectiveModules.injective_hom_of_mono`: a monomorphism of finitely generated
  projective modules is injective.
* `TauCeti.finiteModulesExactStructure_conflation_iff` and
  `TauCeti.finiteProjectiveModulesExactStructure_conflation_iff`, and
  `TauCeti.finiteProjectiveResolutionExactStructure_conflation_iff`: the conflations of the three
  structures are the short exact sequences of modules with terms in the subcategory.
* `TauCeti.finiteProjectiveModulesExactStructure_isInflation_iff`: the inflations of finitely
  generated projective modules are the injective maps with projective cokernel.
* `TauCeti.finiteProjectiveModulesExactStructure_isDeflation_iff`: the deflations are the
  surjective maps.
* `TauCeti.finiteProjectiveModulesExactStructure_eq_split`: the exact structure of the finitely
  generated projectives is the split one, so the comparison from their split `K₀` is injective
  (`TauCeti.fromSplit_finiteProjectiveModules_injective`).
* `TauCeti.finiteModulesExactStructure_eq_abelian`: over a noetherian ring, the exact structure of
  the finitely generated modules is the canonical one of the abelian category `FGModuleCat R`.
* `TauCeti.finiteModulesExactK0Equiv` and `TauCeti.finiteProjectiveModulesExactK0Equiv`: the
  explicit comparisons between the two named exact structures and the structures induced directly
  from all modules.
* `TauCeti.finiteModulesK0EquivAbelianK0`: over a noetherian ring, `G₀(mod R)` is the `K₀` of the
  abelian category of finitely generated modules.
* `TauCeti.exactK0_fgModuleCat_prod`: in `G₀(mod R)`, the class of a product of two finitely
  generated modules is the sum of their classes.
* `TauCeti.exactK0_of_eq_range_add_range`: in `G₀(mod R)`, the class of the middle term of an
  exact pair is the sum of the classes of the two images.
* `TauCeti.exactK0_add_add_eq_add_add_of_exact`: along a six-term exact sequence of finitely
  generated modules, the odd-indexed and even-indexed classes have the same sum.
* `CategoryTheory.Equivalence.isConflationExact_finiteModules_congrFullSubcategory_functor` and
  its `finiteProjectiveModules` and `_inverse` companions: an equivalence of module categories
  respecting the two object properties restricts to exact equivalences of the two subcategories.
  These are dot notation on the equivalence.
* `TauCeti.isConflationExact_ιOfLE_finiteModules` and
  `TauCeti.isConflationExact_ιOfLE_finiteProjectiveResolution`: the inclusions of the finitely
  generated projectives in the two larger subcategories are conflation-exact.
* `TauCeti.cartanMap_apply`: the Cartan map factors through the Grothendieck group of the modules
  admitting finite resolutions by finitely generated projectives, by the resolution theorem.
* `TauCeti.moduleEulerClassOf_eq`: every finite projective resolution computes the module Euler
  class.
* `TauCeti.cartanMap_bijective`: the module form of the resolution theorem, and
  `TauCeti.cartanMap_bijective_of_isSemisimpleRing` for the semisimple-ring instance of its
  hypothesis.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Sections 6
  and 7, for `K₀(proj R)`, `G₀(mod R)` and the resolution theorem; Definition II.6.2 for `G₀` of a
  noetherian ring, and Example II.7.1.4 and Exercise II.7.3 for `G₀` of a general ring.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3, for the Cartan map of a finite-dimensional
  algebra.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R]

/-! ### The finitely generated projectives -/

/-- The underlying module of an object of the subcategory of finitely generated projectives is
finitely generated. -/
instance (X : (finiteProjectiveModules R).FullSubcategory) : Module.Finite R X.obj :=
  (finiteProjectiveModules_iff.mp X.property).1

/-- The underlying module of an object of the subcategory of finitely generated projectives is
projective. -/
instance (X : (finiteProjectiveModules R).FullSubcategory) : Module.Projective R X.obj :=
  (finiteProjectiveModules_iff.mp X.property).2

/-- The underlying module of an object of the subcategory of finitely generated projectives is
finitely presented. -/
instance (X : (finiteProjectiveModules R).FullSubcategory) : Module.FinitePresentation R X.obj :=
  Module.finitePresentation_of_projective R X.obj

/-- The underlying module of an object of the subcategory of finitely generated projectives over
a commutative ring is flat. -/
instance {R : Type u} [CommRing R] (X : (finiteProjectiveModules R).FullSubcategory) :
    Module.Flat R X.obj :=
  Module.Flat.of_projective

variable (R)

theorem finiteProjectiveModules_le_finiteModules :
    finiteProjectiveModules R ≤ ModuleCat.isFG R := fun _ h =>
  (ModuleCat.isFG_iff _).mpr (finiteProjectiveModules_iff.mp h).1

instance : (finiteProjectiveModules R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

/-- The regular module `R`, as a finitely generated projective `R`-module. -/
@[expose] def finiteProjectiveModulesRegular : (finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R R, finiteProjectiveModules_iff.2
    ⟨inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Projective R R)⟩⟩

/-- The underlying module of `TauCeti.finiteProjectiveModulesRegular R` is `R`. -/
@[simp]
theorem finiteProjectiveModulesRegular_obj :
    (finiteProjectiveModulesRegular R).obj = ModuleCat.of R R :=
  (rfl)

namespace FiniteProjectiveModules

/-- A finitely generated projective module as an object of the subcategory of finitely generated
projective modules. -/
abbrev of (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] : (finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R P, finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩

variable {R} in
/-- **A monomorphism of finitely generated projective modules is injective**: it is tested
against the maps from the regular module `R` sending `1` to an element. -/
theorem injective_hom_of_mono {X Y : (finiteProjectiveModules R).FullSubcategory} (f : X ⟶ Y)
    [Mono f] : Function.Injective f.hom.hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let g : FiniteProjectiveModules.of R R ⟶ X :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R X.obj x))
  have hg : g = 0 := (cancel_mono f).1 (by ext; simp [g, hx])
  simpa [g] using congr(($hg).hom.hom (1 : R))

/-- The inclusion of the finitely generated projective modules in all modules preserves
monomorphisms. -/
instance : (finiteProjectiveModules R).ι.PreservesMonomorphisms where
  preserves f _ := (ModuleCat.mono_iff_injective _).2 (injective_hom_of_mono f)

/-- Over a local ring `R`, the endomorphism ring of `R` in `proj R` is local: it is `Rᵐᵒᵖ`. -/
instance isLocalRing_end_of_self [IsLocalRing R] :
    IsLocalRing (End (FiniteProjectiveModules.of R R)) :=
  ((RingEquiv.moduleEndSelf R).trans
    ((ModuleCat.endRingEquiv (ModuleCat.of R R)).symm.trans
      ((ObjectProperty.fullyFaithfulι (finiteProjectiveModules R)).ringEquivEnd
        (FiniteProjectiveModules.of R R)).symm)).isLocalRing

end FiniteProjectiveModules

/-! ### Essential smallness -/

instance : ObjectProperty.EssentiallySmall.{u} (ModuleCat.isFG.{u} R) :=
  (ObjectProperty.exists_equivalence_iff _).1
    ⟨_, _, ⟨equivSmallModel.{u} (FGModuleCat.{u} R)⟩⟩

instance : ObjectProperty.EssentiallySmall.{u} (finiteProjectiveModules R) :=
  ObjectProperty.EssentiallySmall.of_le (finiteProjectiveModules_le_finiteModules R)

/-! ### The two exact structures -/

/-- A finitely generated projective module is a projective object for the canonical exact
structure of `ModuleCat R`. -/
theorem finiteProjectiveModules_le_isProjective :
    finiteProjectiveModules R ≤ (ExactStructure.abelian (ModuleCat.{u} R)).isProjective := by
  intro M hM
  have : Module.Projective R M := (finiteProjectiveModules_iff.mp hM).2
  exact (ExactStructure.abelian_isProjective_iff M).2 inferInstance

/-- A finitely generated projective module is a projective object of `ModuleCat R`. -/
theorem finiteProjectiveModules_le_categoryTheory_isProjective :
    finiteProjectiveModules R ≤ CategoryTheory.isProjective (ModuleCat.{u} R) := fun M hM ↦
  (ExactStructure.abelian_isProjective_iff M).mp (finiteProjectiveModules_le_isProjective R M hM)

instance : (finiteProjectiveModules R).IsClosedUnderBinaryProducts := by
  refine ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN => ?_
  have hproj := (ExactStructure.abelian_isProjective_iff (M ⊞ N)).1
    (ExactStructure.isProjective_biprod (finiteProjectiveModules_le_isProjective R M hM)
      (finiteProjectiveModules_le_isProjective R N hN))
  apply finiteProjectiveModules_iff.mpr
  exact ⟨(ModuleCat.isFG_iff _).mp ((ModuleCat.isFG R).prop_biprod_of_isClosedUnderBinaryProducts
    (finiteProjectiveModules_le_finiteModules R M hM)
    (finiteProjectiveModules_le_finiteModules R N hN)), inferInstance⟩

/-- Finitely generated projective modules are closed under extensions. -/
instance instIsClosedUnderExtensionsFiniteProjectiveModules :
    (finiteProjectiveModules R).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).mp
    (ExactStructure.isExtensionClosed_of_le_isProjective
      (finiteProjectiveModules_le_isProjective R))

/-- **The exact structure of the finitely generated modules**: the short exact sequences of
`R`-modules all of whose terms are finitely generated. -/
noncomputable def finiteModulesExactStructure :
    ExactStructure (FGModuleCat.{u} R) :=
  (ExactStructure.abelian (ModuleCat.{u} R)).fullSubcategory _ (isExtensionClosed_finiteModules R)

/-- **The exact structure of the finitely generated projective modules**, induced from the
canonical exact structure of `ModuleCat R`. It is the split one, by
`TauCeti.finiteProjectiveModulesExactStructure_eq_split`. -/
noncomputable def finiteProjectiveModulesExactStructure :
    ExactStructure (finiteProjectiveModules R).FullSubcategory :=
  (ExactStructure.abelian (ModuleCat.{u} R)).fullSubcategory _
    (ExactStructure.isExtensionClosed_of_le_isProjective
      (finiteProjectiveModules_le_isProjective R))

/-- **The exact structure of the finitely generated projectives is the split one**: a short
exact sequence of modules whose quotient is projective splits, so the induced exact structure has
exactly the split conflations. -/
theorem finiteProjectiveModulesExactStructure_eq_split :
    finiteProjectiveModulesExactStructure R =
      ExactStructure.split (finiteProjectiveModules R).FullSubcategory :=
  ExactStructure.fullSubcategory_eq_split (finiteProjectiveModules_le_isProjective R)

/-- Every conflation in the exact structure on finitely generated projective modules
splits: the exact structure is the split one
(`TauCeti.finiteProjectiveModulesExactStructure_eq_split`). This is the hypothesis that
`ExactK0.fromSplitEquiv` requires. -/
theorem finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation
    {S : ShortComplex (finiteProjectiveModules R).FullSubcategory}
    (hS : (finiteProjectiveModulesExactStructure R).Conflation S) :
    Nonempty S.Splitting := by
  simpa only [finiteProjectiveModulesExactStructure_eq_split,
    ExactStructure.split_conflation] using hS

/-- The comparison from split to exact `K₀` of the finitely generated projective modules is
injective, because their exact structure is the split one. -/
theorem fromSplit_finiteProjectiveModules_injective :
    Function.Injective (ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure R)) := by
  intro x y h
  apply (ExactK0.fromSplitEquiv.{u} (E := finiteProjectiveModulesExactStructure R)
    (finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation R)).injective
  simpa only [ExactK0.fromSplitEquiv_apply] using h

/-- The conflations of finitely generated modules are the short exact sequences of `R`-modules
whose three terms are finitely generated. -/
@[simp] theorem finiteModulesExactStructure_conflation_iff
    (S : ShortComplex (FGModuleCat.{u} R)) :
    (finiteModulesExactStructure R).Conflation S ↔ (S.map (ModuleCat.isFG R).ι).ShortExact :=
  (ExactStructure.fullSubcategory_conflation_iff (E := ExactStructure.abelian (ModuleCat.{u} R))
    (P := ModuleCat.isFG R) (isExtensionClosed_finiteModules R) S).trans
    (ExactStructure.abelian_conflation _)

/-- **Over a noetherian ring, the finitely generated modules carry their abelian exact
structure**: the exact structure induced from all modules is the canonical exact structure of the
abelian category `FGModuleCat R`, because the inclusion into `ModuleCat R` is exact and faithful. -/
theorem finiteModulesExactStructure_eq_abelian [IsNoetherianRing R] :
    finiteModulesExactStructure R = ExactStructure.abelian (FGModuleCat.{u} R) := by
  apply ExactStructure.ext
  intro S
  rw [finiteModulesExactStructure_conflation_iff, ExactStructure.abelian_conflation]
  exact shortExact_map_isFG_ι_iff R

/-- The exact Grothendieck group defined using `finiteModulesExactStructure` agrees with the one
defined directly from the exact structure induced from all modules. This explicit bridge keeps
the implementation of `finiteModulesExactStructure` opaque. -/
noncomputable def finiteModulesExactK0Equiv :
    ExactK0.{u} (finiteModulesExactStructure R) ≃+
      ExactK0.{u} ((ExactStructure.abelian (ModuleCat.{u} R)).fullSubcategory _
        (isExtensionClosed_finiteModules R)) :=
  ExactK0.ofLEEquiv fun S ↦ by
    rw [finiteModulesExactStructure_conflation_iff,
      ExactStructure.fullSubcategory_conflation_iff, ExactStructure.abelian_conflation]

@[simp]
theorem finiteModulesExactK0Equiv_of (X : FGModuleCat.{u} R) :
    finiteModulesExactK0Equiv R (ExactK0.of X) = ExactK0.of X :=
  ExactK0.ofLEEquiv_of _ X

/-- Over a noetherian ring, the exact `K₀` of the finitely generated modules is the `K₀` of the
abelian category of finitely generated modules. -/
noncomputable def finiteModulesK0EquivAbelianK0 [IsNoetherianRing R] :
    ExactK0.{u} (finiteModulesExactStructure R) ≃+ AbelianK0.{u} (FGModuleCat.{u} R) :=
  (ExactK0.ofLEEquiv fun S ↦ by rw [finiteModulesExactStructure_eq_abelian]).trans
    (AbelianK0.toExactK0 _).symm

@[simp]
theorem finiteModulesK0EquivAbelianK0_of [IsNoetherianRing R] (M : FGModuleCat.{u} R) :
    finiteModulesK0EquivAbelianK0 R (ExactK0.of M) = AbelianK0.of M := by
  simp [finiteModulesK0EquivAbelianK0]

@[simp]
theorem finiteModulesK0EquivAbelianK0_symm_of [IsNoetherianRing R] (M : FGModuleCat.{u} R) :
    (finiteModulesK0EquivAbelianK0 R).symm (AbelianK0.of M) = ExactK0.of M := by
  rw [AddEquiv.symm_apply_eq, finiteModulesK0EquivAbelianK0_of]

/-- **The class of a product of finitely generated modules** is the sum of the classes: the
product `M × N` is the biproduct of `M` and `N` in the category of finitely generated modules. -/
@[simp]
theorem exactK0_fgModuleCat_prod (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    (ExactK0.of (FGModuleCat.of R (M × N)) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M) + ExactK0.of (FGModuleCat.of R N) := by
  rw [← ExactK0.of_biprod]
  exact ExactK0.of_congr (FGModuleCat.biprodIsoProd (FGModuleCat.of R M) (FGModuleCat.of R N)).symm

/-- **The class of the middle term of an exact pair.** If `M → N → P` is exact at `N`, with `M`
and `N` finitely generated, then `[N]` is the sum of the classes of the images of the two maps in
`G₀(mod R)`: `0 → range f → N → range g → 0` is a short exact sequence of finitely generated
modules. Telescoping this along a longer exact sequence with zero ends makes its alternating sum of
classes vanish. -/
theorem exactK0_of_eq_range_add_range {M : Type v} {N P : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [AddCommGroup P]
    [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Function.Exact f g) :
    (ExactK0.of (FGModuleCat.of R N) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R (LinearMap.range f)) +
        ExactK0.of (FGModuleCat.of R (LinearMap.range g)) := by
  have hex : Function.Exact (LinearMap.range f).subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype,
      hfg.linearMap_ker_eq]
  let T : ShortComplex (FGModuleCat.{u} R) :=
    ShortComplex.mk (FGModuleCat.ofHom (LinearMap.range f).subtype)
      (FGModuleCat.ofHom g.rangeRestrict) (by
        ext x
        exact congrArg Subtype.val (hex.apply_apply_eq_zero x))
  have hT : (finiteModulesExactStructure R).Conflation T :=
    (finiteModulesExactStructure_conflation_iff R T).mpr <|
      ModuleCat.shortComplex_shortExact _ hex (LinearMap.range f).injective_subtype
        g.surjective_rangeRestrict
  exact ExactK0.of_conflation hT

/-- The image of an injective linear map out of a finitely generated module has the class of its
source in `G₀(mod R)`. -/
theorem exactK0_of_range_of_injective {M N : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    (ExactK0.of (FGModuleCat.of R (LinearMap.range f)) :
        ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M) :=
  ExactK0.of_congr (LinearEquiv.ofInjective f hf).symm.toFGModuleCatIso

/-- The image of a surjective linear map onto a finitely generated module has the class of its
target in `G₀(mod R)`. -/
theorem exactK0_of_range_of_surjective {M : Type v} {N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) :
    letI := Module.Finite.equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).symm
    (ExactK0.of (FGModuleCat.of R (LinearMap.range f)) :
        ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R N) := by
  let := Module.Finite.equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).symm
  exact ExactK0.of_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).toFGModuleCatIso

/-- In `G₀(mod R)`, the class of a finitely generated module is the sum of the classes of a
finitely generated submodule and of the quotient by it. -/
theorem exactK0_of_eq_submodule_add_quotient {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : Submodule R M) [Module.Finite R N] :
    (ExactK0.of (FGModuleCat.of R M) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R N) + ExactK0.of (FGModuleCat.of R (M ⧸ N)) := by
  rw [exactK0_of_eq_range_add_range R (LinearMap.exact_subtype_mkQ N),
    exactK0_of_range_of_injective R N.injective_subtype,
    exactK0_of_range_of_surjective R N.mkQ_surjective]

/-- **The Euler relation of a six-term exact sequence.** For an exact sequence
`0 → M₁ → M₂ → M₃ → M₄ → M₅ → M₆ → 0` of finitely generated modules, the classes of the odd-indexed
terms and of the even-indexed terms have the same sum in `G₀(mod R)`. This is the six-term case of
Euler–Poincaré (`TauCeti.ExactK0.sum_negOnePow_of_X_eq_sum_negOnePow_of_homology`), stated for
linear maps between finitely generated modules rather than for a cochain complex of modules whose
boundaries and cohomology are finitely generated. -/
theorem exactK0_add_add_eq_add_add_of_exact {M₁ M₂ M₃ M₄ M₅ M₆ : Type u}
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    [AddCommGroup M₄] [Module R M₄] [Module.Finite R M₄] [AddCommGroup M₅] [Module R M₅]
    [Module.Finite R M₅] [AddCommGroup M₆] [Module R M₆] [Module.Finite R M₆]
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {f₅ : M₅ →ₗ[R] M₆} (h₁ : Function.Injective f₁) (h₁₂ : Function.Exact f₁ f₂)
    (h₂₃ : Function.Exact f₂ f₃) (h₃₄ : Function.Exact f₃ f₄) (h₄₅ : Function.Exact f₄ f₅)
    (h₅ : Function.Surjective f₅) :
    (ExactK0.of (FGModuleCat.of R M₁) + ExactK0.of (FGModuleCat.of R M₃) +
        ExactK0.of (FGModuleCat.of R M₅) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M₂) + ExactK0.of (FGModuleCat.of R M₄) +
        ExactK0.of (FGModuleCat.of R M₆) := by
  rw [exactK0_of_eq_range_add_range R h₁₂, exactK0_of_eq_range_add_range R h₂₃,
    exactK0_of_eq_range_add_range R h₃₄, exactK0_of_eq_range_add_range R h₄₅,
    exactK0_of_range_of_injective R h₁, exactK0_of_range_of_surjective R h₅]
  abel

/-- The conflations of finitely generated projective modules are the short exact sequences of
`R`-modules whose three terms are finitely generated projective; by
`TauCeti.finiteProjectiveModulesExactStructure_eq_split` these are exactly the split ones. -/
@[simp] theorem finiteProjectiveModulesExactStructure_conflation_iff
    (S : ShortComplex (finiteProjectiveModules R).FullSubcategory) :
    (finiteProjectiveModulesExactStructure R).Conflation S ↔
      (S.map (finiteProjectiveModules R).ι).ShortExact :=
  (ExactStructure.fullSubcategory_conflation_iff (E := ExactStructure.abelian (ModuleCat.{u} R))
    (P := finiteProjectiveModules R) (ExactStructure.isExtensionClosed_of_le_isProjective
      (finiteProjectiveModules_le_isProjective R)) S).trans
    (ExactStructure.abelian_conflation _)

/-- A morphism of finitely generated projective modules is an inflation exactly when it is injective
with projective cokernel. -/
@[simp]
theorem finiteProjectiveModulesExactStructure_isInflation_iff
    {X Y : (finiteProjectiveModules R).FullSubcategory} (i : X ⟶ Y) :
    (finiteProjectiveModulesExactStructure R).IsInflation i ↔
      Function.Injective i.hom.hom ∧ Module.Projective R (Y.obj ⧸ LinearMap.range i.hom.hom) := by
  constructor
  · intro hi
    obtain ⟨Z, p, hp, h⟩ := (ConflationClass.isInflation_iff _ i).1 hi
    have h' := (finiteProjectiveModulesExactStructure_conflation_iff R _).1 h
    have : Module.Projective R (Y.obj ⧸ LinearMap.ker p.hom.hom) :=
      .of_equiv (p.hom.hom.quotKerEquivOfSurjective h'.moduleCat_surjective_g).symm
    exact ⟨h'.moduleCat_injective_f, h'.exact.moduleCat_range_eq_ker ▸ this⟩
  · rintro ⟨hi, hp⟩
    let p : Y ⟶ FiniteProjectiveModules.of R (Y.obj ⧸ LinearMap.range i.hom.hom) :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range i.hom.hom).mkQ)
    have hip : i ≫ p = 0 := by
      ext x
      simp [p]
    refine ConflationClass.isInflation_f _ (S := ShortComplex.mk i p hip)
      ((finiteProjectiveModulesExactStructure_conflation_iff R _).2 ?_)
    exact ModuleCat.shortComplex_shortExact _ i.hom.hom.exact_map_mkQ_range hi
      (Submodule.mkQ_surjective _)

/-- A morphism of finitely generated projective modules is a deflation exactly when it is
surjective. -/
@[simp]
theorem finiteProjectiveModulesExactStructure_isDeflation_iff
    {X Y : (finiteProjectiveModules R).FullSubcategory} (p : X ⟶ Y) :
    (finiteProjectiveModulesExactStructure R).IsDeflation p ↔ Function.Surjective p.hom.hom := by
  constructor
  · intro hp
    obtain ⟨K, k, hk, h⟩ := (ConflationClass.isDeflation_iff _ p).1 hp
    exact ((finiteProjectiveModulesExactStructure_conflation_iff R _).1 h).moduleCat_surjective_g
  · intro hp
    obtain ⟨N, hN⟩ := p.hom.hom.isComplemented_ker_of_surjective hp
    have := Module.Finite.of_isCompl hN
    have := Module.Projective.of_isCompl hN
    let k : FiniteProjectiveModules.of R (LinearMap.ker p.hom.hom) ⟶ X :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.ker p.hom.hom).subtype)
    have hkp : k ≫ p = 0 := by
      ext x
      simp [k]
    refine ConflationClass.isDeflation_g _ (S := ShortComplex.mk k p hkp)
      ((finiteProjectiveModulesExactStructure_conflation_iff R _).2 ?_)
    exact ModuleCat.shortComplex_shortExact _ p.hom.hom.exact_subtype_ker_map
      (Submodule.subtype_injective _) hp

/-- The exact Grothendieck group defined using `finiteProjectiveModulesExactStructure` agrees with
the one defined directly from the exact structure induced from all modules. This is the
projective counterpart of `TauCeti.finiteModulesExactK0Equiv`, and it keeps the implementation of
`finiteProjectiveModulesExactStructure` opaque in the same way. -/
noncomputable def finiteProjectiveModulesExactK0Equiv :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) ≃+
      ExactK0.{u} ((ExactStructure.abelian (ModuleCat.{u} R)).fullSubcategory _
        (ExactStructure.isExtensionClosed_of_le_isProjective
          (finiteProjectiveModules_le_isProjective R))) :=
  ExactK0.ofLEEquiv fun S ↦ by
    rw [finiteProjectiveModulesExactStructure_conflation_iff,
      ExactStructure.fullSubcategory_conflation_iff, ExactStructure.abelian_conflation]

@[simp]
theorem finiteProjectiveModulesExactK0Equiv_of (X : (finiteProjectiveModules R).FullSubcategory) :
    finiteProjectiveModulesExactK0Equiv R (ExactK0.of.{u} X) = ExactK0.of.{u} X :=
  ExactK0.ofLEEquiv_of.{u} _ X

variable {R} in
/-- The class of a finitely generated projective module is the sum of the classes of two
complementary submodules: `0 → T → X → T' → 0` is a conflation. -/
theorem exactK0_of_eq_add_of_isCompl (X : (finiteProjectiveModules R).FullSubcategory)
    {T T' : Submodule R X.obj} (hcompl : IsCompl T T') :
    (ExactK0.of X : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) =
      (ExactK0.of ⟨ModuleCat.of R T, finiteProjectiveModules_iff.mpr
          ⟨Module.Finite.of_isCompl hcompl, Module.Projective.of_isCompl hcompl⟩⟩ :
          ExactK0.{u} (finiteProjectiveModulesExactStructure R)) +
        (ExactK0.of ⟨ModuleCat.of R T', finiteProjectiveModules_iff.mpr
          ⟨Module.Finite.of_isCompl hcompl.symm, Module.Projective.of_isCompl hcompl.symm⟩⟩ :
          ExactK0.{u} (finiteProjectiveModulesExactStructure R)) := by
  have hex : Function.Exact T.subtype (T'.projectionOnto T hcompl.symm) :=
    LinearMap.exact_iff.mpr
      (by rw [Submodule.ker_projectionOnto hcompl.symm, Submodule.range_subtype])
  set XT : (finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R T, finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.of_isCompl hcompl, Module.Projective.of_isCompl hcompl⟩⟩
  set XT' : (finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R T', finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.of_isCompl hcompl.symm, Module.Projective.of_isCompl hcompl.symm⟩⟩
  set f : XT ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom T.subtype)
  set g : X ⟶ XT' :=
    ObjectProperty.homMk (ModuleCat.ofHom (T'.projectionOnto T hcompl.symm))
  have hzeroc : f ≫ g = 0 := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact Submodule.projectionOnto_apply_right hcompl.symm x
  have hconf : (finiteProjectiveModulesExactStructure R).Conflation
      (ShortComplex.mk f g hzeroc) := by
    rw [finiteProjectiveModulesExactStructure_conflation_iff]
    apply ModuleCat.shortComplex_shortExact
    · exact hex
    · exact T.injective_subtype
    · exact Submodule.projectionOnto_surjective hcompl.symm
  exact ExactK0.of_conflation.{u, u, u + 1} hconf

/-! ### The Cartan map -/

/-- The inclusion of the finitely generated projective modules in the finitely generated modules is
conflation-exact. -/
theorem isConflationExact_ιOfLE_finiteModules :
    (finiteProjectiveModulesExactStructure R).IsConflationExact (finiteModulesExactStructure R)
      (ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules R)) :=
  ExactStructure.isConflationExact_ιOfLE _ (isExtensionClosed_finiteModules R) _

/-- **The Cartan map** `c_R : K₀(proj R) ⟶ G₀(mod R)`, induced by the inclusion of the finitely
generated projective modules into the finitely generated modules. The inclusion is
conflation-exact because a split short exact sequence of modules is a short exact sequence. -/
noncomputable def cartanMap :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) →+
      ExactK0.{u} (finiteModulesExactStructure R) :=
  ExactK0.map _ (isConflationExact_ιOfLE_finiteModules R)

/-- The Cartan map is the map of Grothendieck groups induced by the inclusion. -/
theorem cartanMap_def :
    cartanMap R = ExactK0.map.{u, u} _ (isConflationExact_ιOfLE_finiteModules R) :=
  (rfl)

@[simp] theorem cartanMap_of (X : (finiteProjectiveModules R).FullSubcategory) :
    cartanMap R (ExactK0.of X) =
      ExactK0.of
        ⟨X.obj, (ModuleCat.isFG_iff X.obj).mpr (finiteProjectiveModules_iff.mp X.property).1⟩ :=
  ExactK0.map_of _ _ _

/-! ### Transport along exact equivalences -/

-- These four statements are instances of
-- `TauCeti.ExactStructure.isConflationExact_congrFullSubcategory_functor` and its inverse
-- companion. They are recorded here, rather than at their point of use, because the bodies of
-- `finiteModulesExactStructure` and `finiteProjectiveModulesExactStructure` are not exposed, so
-- only this module can identify these structures with `ExactStructure.fullSubcategory`.
end TauCeti

namespace CategoryTheory.Equivalence

open TauCeti

universe u u'

variable {S : Type u} [Ring S] {R : Type u'} [Ring R] (e : ModuleCat.{u} S ≌ ModuleCat.{u'} R)
  [e.functor.Additive]

/-- An equivalence of module categories pulling the finitely generated `R`-modules back to
the finitely generated `S`-modules restricts to a conflation-exact functor between the finitely
generated modules. -/
theorem isConflationExact_finiteModules_congrFullSubcategory_functor
    (h : (ModuleCat.isFG R).inverseImage e.functor = ModuleCat.isFG S) :
    (finiteModulesExactStructure S).IsConflationExact (finiteModulesExactStructure R)
      (e.congrFullSubcategory h).functor :=
  ExactStructure.isConflationExact_congrFullSubcategory_functor _ _ e
    (ExactStructure.isConflationExact_abelian _) h

/-- The inverse of an equivalence of module categories pulling the finitely generated
`R`-modules back to the finitely generated `S`-modules restricts to a conflation-exact functor
between the finitely generated modules. -/
theorem isConflationExact_finiteModules_congrFullSubcategory_inverse
    (h : (ModuleCat.isFG R).inverseImage e.functor = ModuleCat.isFG S) :
    (finiteModulesExactStructure R).IsConflationExact (finiteModulesExactStructure S)
      (e.congrFullSubcategory h).inverse :=
  ExactStructure.isConflationExact_congrFullSubcategory_inverse _ _ e
    (ExactStructure.isConflationExact_abelian _) h

/-- An equivalence of module categories pulling the finitely generated projective
`R`-modules back to the finitely generated projective `S`-modules restricts to a conflation-exact
functor between the finitely generated projective modules. -/
theorem isConflationExact_finiteProjectiveModules_congrFullSubcategory_functor
    (h : (finiteProjectiveModules R).inverseImage e.functor = finiteProjectiveModules S) :
    (finiteProjectiveModulesExactStructure S).IsConflationExact
      (finiteProjectiveModulesExactStructure R) (e.congrFullSubcategory h).functor :=
  ExactStructure.isConflationExact_congrFullSubcategory_functor _ _ e
    (ExactStructure.isConflationExact_abelian _) h

/-- The inverse of an equivalence of module categories pulling the finitely generated
projective `R`-modules back to the finitely generated projective `S`-modules restricts to a
conflation-exact functor between the finitely generated projective modules. -/
theorem isConflationExact_finiteProjectiveModules_congrFullSubcategory_inverse
    (h : (finiteProjectiveModules R).inverseImage e.functor = finiteProjectiveModules S) :
    (finiteProjectiveModulesExactStructure R).IsConflationExact
      (finiteProjectiveModulesExactStructure S) (e.congrFullSubcategory h).inverse :=
  ExactStructure.isConflationExact_congrFullSubcategory_inverse _ _ e
    (ExactStructure.isConflationExact_abelian _) h

end CategoryTheory.Equivalence

namespace TauCeti

open CategoryTheory

universe u

variable (R : Type u) [Ring R]

/-! ### The resolution theorem -/

/-- A module admitting a finite resolution by finitely generated projectives is itself finitely
generated: each step of the resolution presents it as a quotient of a finitely generated
module. -/
theorem admitsFiniteResolution_le_finiteModules :
    (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R) ≤
      ModuleCat.isFG R := by
  intro M hM
  refine (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution_induction
    (finiteProjectiveModules R) (finiteProjectiveModules_le_finiteModules R)
    (fun {K Q X} hQ {i p zero} hconf _ => ?_) hM
  rw [ExactStructure.abelian_conflation] at hconf
  have : Module.Finite R Q := (finiteProjectiveModules_iff.mp hQ).1
  exact (ModuleCat.isFG_iff X).mpr (Module.Finite.of_surjective p.hom hconf.moduleCat_surjective_g)

-- This is a case of the general instance for `admitsFiniteResolution`, but instance search does not
-- find it: it tries smallness of the ambient category first and is stuck on a universe constraint.
instance : ObjectProperty.EssentiallySmall.{u}
    ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R)) :=
  ObjectProperty.EssentiallySmall.of_le (admitsFiniteResolution_le_finiteModules R)

/-- **The exact structure of the modules admitting finite resolutions by finitely generated
projectives**: the short exact sequences of `R`-modules all of whose terms admit such a
resolution. -/
noncomputable def finiteProjectiveResolutionExactStructure :
    ExactStructure ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R)).FullSubcategory :=
  (ExactStructure.abelian (ModuleCat.{u} R)).fullSubcategory _
    (ExactStructure.isExtensionClosed_admitsFiniteResolution
      (finiteProjectiveModules_le_isProjective R))

/-- The conflations of modules admitting finite resolutions by finitely generated projectives are
the short exact sequences of modules whose three terms admit such resolutions. -/
@[simp] theorem finiteProjectiveResolutionExactStructure_conflation_iff
    (S : ShortComplex ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R)).FullSubcategory) :
    (finiteProjectiveResolutionExactStructure R).Conflation S ↔
      (S.map ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
        (finiteProjectiveModules R)).ι).ShortExact :=
  (ExactStructure.fullSubcategory_conflation_iff
    (E := ExactStructure.abelian (ModuleCat.{u} R))
    (P := (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R))
    (ExactStructure.isExtensionClosed_admitsFiniteResolution
      (finiteProjectiveModules_le_isProjective R)) S).trans
    (ExactStructure.abelian_conflation _)

/-- The inclusion of the finitely generated projective modules in the modules with a finite
resolution by finitely generated projective modules is conflation-exact. -/
theorem isConflationExact_ιOfLE_finiteProjectiveResolution :
    (finiteProjectiveModulesExactStructure R).IsConflationExact
      (finiteProjectiveResolutionExactStructure R)
      (ObjectProperty.ιOfLE
        (ExactStructure.le_admitsFiniteResolution _ (finiteProjectiveModules R))) :=
  ExactStructure.isConflationExact_ιOfLE _ _ _

/-- **The resolution theorem for modules admitting finite resolutions by finitely generated
projectives**: their exact `K₀` is the exact `K₀` of the finitely generated projective modules.
This is `TauCeti.ExactStructure.resolutionEquiv` in `ModuleCat R`; its inverse sends the class of a
module to the alternating class of any such resolution. -/
noncomputable def moduleResolutionEquiv :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) ≃+
      ExactK0.{u} (finiteProjectiveResolutionExactStructure R) :=
  ExactStructure.resolutionEquiv.{u, u, u + 1} (finiteProjectiveModules_le_isProjective R)

@[simp] theorem moduleResolutionEquiv_of (X : (finiteProjectiveModules R).FullSubcategory) :
    moduleResolutionEquiv R (ExactK0.of X) =
      ExactK0.of ⟨X.obj, ExactStructure.le_admitsFiniteResolution _ _ X.obj X.property⟩ :=
  ExactStructure.resolutionEquiv_of.{u, u, u + 1} _ _

/-- The isomorphism `moduleResolutionEquiv` is induced by the inclusion of the finitely generated
projective modules. -/
@[simp] theorem exactK0_map_ιOfLE_finiteProjectiveResolution
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    ExactK0.map.{u, u} _ (isConflationExact_ιOfLE_finiteProjectiveResolution R) x =
      moduleResolutionEquiv R x :=
  (ExactStructure.resolutionEquiv_apply.{u, u, u + 1} _ x).symm

/-- **The alternating class of a finite projective resolution**, as an element of `K₀(proj R)`:
`TauCeti.ExactStructure.eulerClassOf` for the finitely generated projective modules. Any finite
resolution of `M` by finitely generated projectives computes it, by
`TauCeti.ExactStructure.eulerClassOf_eq`. -/
noncomputable def moduleEulerClassOf {M : ModuleCat.{u} R}
    (hM : (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R) M) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  ExactStructure.eulerClassOf.{u, u, u + 1}
    (ExactStructure.isExtensionClosed_of_le_isProjective
      (finiteProjectiveModules_le_isProjective R)) hM

-- `ExactStructure.FiniteResolution.eulerClassFullSubcategory` cannot be used in place of this
-- definition: its type is the exact `K₀` of `ExactStructure.fullSubcategory`, which agrees with
-- `ExactK0 (finiteProjectiveModulesExactStructure R)` only through the unexposed body of
-- `finiteProjectiveModulesExactStructure`.
/-- The alternating class of a particular finite resolution by finitely generated projectives, as
an element of `K₀(proj R)`. It is evaluated on both constructors of a resolution by
`TauCeti.moduleEulerClass_base` and `TauCeti.moduleEulerClass_step`. -/
noncomputable def moduleEulerClass {M : ModuleCat.{u} R}
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (finiteProjectiveModules R) M) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  r.eulerClassFullSubcategory.{u, u, u + 1}
    (ExactStructure.isExtensionClosed_of_le_isProjective
      (finiteProjectiveModules_le_isProjective R))

/-- The alternating class of the resolution of a finitely generated projective module by itself is
the class of that module. -/
@[simp] theorem moduleEulerClass_base {M : ModuleCat.{u} R}
    (hM : finiteProjectiveModules R M) :
    moduleEulerClass R (.base hM) = ExactK0.of ⟨M, hM⟩ := by
  simp only [moduleEulerClass]
  exact ExactStructure.FiniteResolution.eulerClassFullSubcategory_base.{u, u, u + 1} _ hM

/-- Prepending a resolving term to a finite resolution subtracts the remaining alternating class
from the class of that term. -/
@[simp] theorem moduleEulerClass_step {K Q M : ModuleCat.{u} R}
    (hQ : finiteProjectiveModules R Q) (i : K ⟶ Q) (p : Q ⟶ M) (zero : i ≫ p = 0)
    (hp : (ExactStructure.abelian (ModuleCat.{u} R)).Conflation (ShortComplex.mk i p zero))
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (finiteProjectiveModules R) K) :
    moduleEulerClass R (.step hQ i p zero hp r) =
      ExactK0.of ⟨Q, hQ⟩ - moduleEulerClass R r := by
  simp only [moduleEulerClass]
  exact ExactStructure.FiniteResolution.eulerClassFullSubcategory_step.{u, u, u + 1}
    _ hQ i p zero hp r

/-- Every finite resolution of a module by finitely generated projectives computes its alternating
class. -/
theorem moduleEulerClassOf_eq {M : ModuleCat.{u} R}
    (hM : (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R) M)
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (finiteProjectiveModules R) M) :
    moduleEulerClassOf R hM = moduleEulerClass R r := by
  simp only [moduleEulerClassOf, moduleEulerClass]
  exact ExactStructure.eulerClassOf_eq.{u, u, u + 1}
    (finiteProjectiveModules_le_isProjective R) hM r

/-- A finitely generated projective module is its own resolution, so its alternating class is its
own class. -/
@[simp] theorem moduleEulerClassOf_of_prop {M : ModuleCat.{u} R}
    (hM : Module.Finite R M ∧ Module.Projective R M) :
    moduleEulerClassOf R (ExactStructure.le_admitsFiniteResolution _ _ M
      (finiteProjectiveModules_iff.mpr hM)) =
      ExactK0.of ⟨M, finiteProjectiveModules_iff.mpr hM⟩ :=
  ExactStructure.eulerClassOf_of_prop.{u, u, u + 1}
    (finiteProjectiveModules_le_isProjective R) (finiteProjectiveModules_iff.mpr hM)

@[simp] theorem moduleResolutionEquiv_symm_of
    (X : ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R)).FullSubcategory) :
    (moduleResolutionEquiv R).symm (ExactK0.of X) = moduleEulerClassOf R X.property :=
  ExactStructure.resolutionEquiv_symm_of.{u, u, u + 1} _ _

/-- The comparison map from the Grothendieck group of the modules admitting finite resolutions by
finitely generated projectives to `G₀(mod R)`. -/
noncomputable def fromFiniteProjectiveResolution :
    ExactK0.{u} (finiteProjectiveResolutionExactStructure R) →+
      ExactK0.{u} (finiteModulesExactStructure R) :=
  ExactK0.map _ (ExactStructure.isConflationExact_ιOfLE _ (isExtensionClosed_finiteModules R)
    (admitsFiniteResolution_le_finiteModules R))

@[simp] theorem fromFiniteProjectiveResolution_of
    (X : ((ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R)).FullSubcategory) :
    fromFiniteProjectiveResolution R (ExactK0.of X) =
      ExactK0.of ⟨X.obj, admitsFiniteResolution_le_finiteModules R X.obj X.property⟩ :=
  ExactK0.map_of _ _ _

/-- **The Cartan map factors through the modules admitting finite resolutions by finitely
generated projectives**, where the resolution theorem `TauCeti.moduleResolutionEquiv` has already
made it an isomorphism. All that is left of the Cartan map is therefore the comparison of these
modules with all finitely generated modules. -/
theorem cartanMap_apply (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    cartanMap R x = fromFiniteProjectiveResolution R (moduleResolutionEquiv R x) := by
  refine DFunLike.congr_fun (ExactK0.hom_ext (f := cartanMap R)
    (g := (fromFiniteProjectiveResolution R).comp
      (moduleResolutionEquiv R).toAddMonoidHom) fun M => ?_) x
  simp

/-- The Cartan map sends the alternating class of a finite resolution of `M` by finitely
generated projectives to the class of `M`. -/
@[simp] theorem cartanMap_moduleEulerClassOf {M : ModuleCat.{u} R}
    (hM : (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R) M) :
    cartanMap R (moduleEulerClassOf R hM) =
      ExactK0.of ⟨M, admitsFiniteResolution_le_finiteModules R M hM⟩ := by
  rw [cartanMap_apply, ← moduleResolutionEquiv_symm_of R ⟨M, hM⟩, AddEquiv.apply_symm_apply,
    fromFiniteProjectiveResolution_of]

section Inverse

variable (h : ModuleCat.isFG R ≤
  (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R))

/-- Under the hypothesis that every finitely generated module admits a finite resolution by
finitely generated projectives, the comparison map from `G₀(mod R)` to the Grothendieck group of
the modules admitting such resolutions. -/
noncomputable def toFiniteProjectiveResolution :
    ExactK0.{u} (finiteModulesExactStructure R) →+
      ExactK0.{u} (finiteProjectiveResolutionExactStructure R) :=
  ExactK0.map _ (ExactStructure.isConflationExact_ιOfLE (isExtensionClosed_finiteModules R)
    (ExactStructure.isExtensionClosed_admitsFiniteResolution
      (finiteProjectiveModules_le_isProjective R)) h)

@[simp] theorem toFiniteProjectiveResolution_of (X : (ModuleCat.isFG R).FullSubcategory) :
    toFiniteProjectiveResolution R h (ExactK0.of X) = ExactK0.of ⟨X.obj, h X.obj X.property⟩ :=
  ExactK0.map_of _ _ _

/-- `fromFiniteProjectiveResolution` is a left inverse of `toFiniteProjectiveResolution`, since
under the hypothesis the two object properties agree. The other composite is
`toFiniteProjectiveResolution_fromFiniteProjectiveResolution`. -/
@[simp] theorem fromFiniteProjectiveResolution_toFiniteProjectiveResolution
    (y : ExactK0.{u} (finiteModulesExactStructure R)) :
    fromFiniteProjectiveResolution R (toFiniteProjectiveResolution R h y) = y := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (fromFiniteProjectiveResolution R).comp (toFiniteProjectiveResolution R h))
    (g := AddMonoidHom.id _) fun M => ?_) y
  simp

@[simp] theorem toFiniteProjectiveResolution_fromFiniteProjectiveResolution
    (y : ExactK0.{u} (finiteProjectiveResolutionExactStructure R)) :
    toFiniteProjectiveResolution R h (fromFiniteProjectiveResolution R y) = y := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (toFiniteProjectiveResolution R h).comp (fromFiniteProjectiveResolution R))
    (g := AddMonoidHom.id _) fun M => ?_) y
  simp

/-- The inverse of the Cartan map, under the hypothesis that every finitely generated module
admits a finite resolution by finitely generated projectives: the class of a module is sent to the
alternating class of any such resolution. -/
noncomputable def cartanInverse :
    ExactK0.{u} (finiteModulesExactStructure R) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  (moduleResolutionEquiv R).symm.toAddMonoidHom.comp (toFiniteProjectiveResolution R h)

@[simp] theorem cartanInverse_of (X : (ModuleCat.isFG R).FullSubcategory) :
    cartanInverse R h (ExactK0.of X) = moduleEulerClassOf R (h X.obj X.property) := by
  simp [cartanInverse]

/-- **The resolution theorem for modules.** If every finitely generated `R`-module admits a finite
resolution by finitely generated projective modules, then the Cartan map
`K₀(proj R) ⟶ G₀(mod R)` is an isomorphism; its inverse sends the class of a module to the
alternating class of any such resolution. -/
noncomputable def cartanEquiv :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) ≃+
      ExactK0.{u} (finiteModulesExactStructure R) where
  toFun := cartanMap R
  invFun := cartanInverse R h
  map_add' _ _ := map_add _ _ _
  left_inv x := by
    simp [cartanMap_apply, cartanInverse]
  right_inv y := by
    simp [cartanInverse, cartanMap_apply]

@[simp] theorem cartanEquiv_apply (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    cartanEquiv R h x = cartanMap R x := (rfl)

/-- The inverse of the Cartan equivalence is the alternating-resolution homomorphism. -/
@[simp] theorem cartanEquiv_symm_apply (x : ExactK0.{u} (finiteModulesExactStructure R)) :
    (cartanEquiv R h).symm x = cartanInverse R h x := (rfl)

/-- The Cartan map undoes the alternating-resolution homomorphism. -/
@[simp] theorem cartanMap_cartanInverse (x : ExactK0.{u} (finiteModulesExactStructure R)) :
    cartanMap R (cartanInverse R h x) = x := by
  simpa using (cartanEquiv R h).apply_symm_apply x

/-- The alternating-resolution homomorphism undoes the Cartan map. -/
@[simp] theorem cartanInverse_cartanMap
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    cartanInverse R h (cartanMap R x) = x := by
  simpa using (cartanEquiv R h).symm_apply_apply x

include h in
/-- **The Cartan map is an isomorphism** whenever every finitely generated `R`-module admits a
finite resolution by finitely generated projective modules; this is the bijectivity statement of
`TauCeti.cartanEquiv`. -/
theorem cartanMap_bijective : Function.Bijective (cartanMap R) :=
  (cartanEquiv R h).bijective

end Inverse

/-! ### The semisimple case -/

section IsSemisimpleRing

variable [IsSemisimpleRing R]

/-- Over a semisimple ring every module is projective, so every finitely generated module is a
finitely generated projective module. -/
theorem finiteModules_le_finiteProjectiveModules :
    ModuleCat.isFG R ≤ finiteProjectiveModules R := fun M hM =>
  finiteProjectiveModules_iff.mpr
    ⟨(ModuleCat.isFG_iff M).mp hM, Module.projective_of_isSemisimpleRing R M⟩

/-- Over a semisimple ring every finitely generated module is its own finite projective
resolution, so the hypothesis of the resolution theorem holds. -/
theorem finiteModules_le_admitsFiniteResolution :
    ModuleCat.isFG R ≤ (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
      (finiteProjectiveModules R) :=
  (finiteModules_le_finiteProjectiveModules R).trans
    (ExactStructure.le_admitsFiniteResolution _ _)

/-- **The Cartan map of a semisimple ring is bijective**, with no finite-resolution hypothesis: over
a semisimple ring every finitely generated module is projective, hence its own finite projective
resolution. -/
theorem cartanMap_bijective_of_isSemisimpleRing : Function.Bijective (cartanMap R) :=
  cartanMap_bijective R (finiteModules_le_admitsFiniteResolution R)

end IsSemisimpleRing

end TauCeti
