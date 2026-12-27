/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExtensionByZero
import TauCeti.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Adjunction.Triple
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Extension by zero and injective module sheaves

For a site `(C, J)`, an object `U : C`, sheaves of rings `R` on `C` and `S` on `Over U`, and an
isomorphism `φ : S ⟶ ((Over.forget U).sheafPushforwardContinuous RingCat (J.over U) J).obj R`,
restriction `SheafOfModules.pushforward.{v} φ` has an exact left adjoint `SheafOfModules.pullback φ`
(extension by zero) in every module universe `v` for which each hom-type `X ⟶ U` is `v`-small,
assuming `[HasWeakSheafify J AddCommGrpCat.{v}]` and
`[J.WEqualsLocallyBijective AddCommGrpCat.{v}]`.

Consequently, restriction along `φ` — and in particular `SheafOfModules.overFunctor R U` —
preserves injective sheaves of modules. On a preorder site (such as the opens of a topological space
or scheme), every hom-type `X ⟶ U` is subsingleton and hence automatically `v`-small, yielding the
injectivity property needed to restrict injective resolutions to open subsets.

The proof combines exact presheaf extension by zero
(`TauCeti.Algebra.Category.ModuleCat.Presheaf.ExtensionByZero`) with Mathlib's sheaf-module
pullback construction (`SheafOfModules.pullbackIso`), using
`CategoryTheory.hasSheafify_of_hasWeakSheafify` to obtain left-exactness of abelian sheafification
from `HasWeakSheafify` and `WEqualsLocallyBijective`.

## Main declarations

* `SheafOfModules.isRightAdjoint_pushforward_over`: existence of extension by zero as a left adjoint
  to `SheafOfModules.pushforward φ` for an isomorphism `φ` over `Over U`.
* `SheafOfModules.preservesFiniteLimits_pullback_over`: left exactness of extension by zero.
* `SheafOfModules.preservesInjectiveObjects_pushforward_over`: restriction along `φ` preserves
  injective sheaves of modules.
* `SheafOfModules.isRightAdjoint_overFunctor` and
  `SheafOfModules.preservesInjectiveObjects_overFunctor`: the corresponding instances for the
  semireducible presentation `SheafOfModules.overFunctor R U`.

* `SheafOfModules.isIso_pullbackPushforwardAdjunction_unit_overMap`: for a monomorphism
  of slice objects, extension by zero has invertible unit whenever it exists.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 19.3, p. 108.

* The Stacks Project, Modules on Sites, Section 18.19, Lemma 18.19.3 (tag 03DJ).
-/

public section

open CategoryTheory Limits

namespace SheafOfModules

universe u₁ v₁ v w u₂ v₂

noncomputable section

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {U : C}
  {R : Sheaf J RingCat.{w}} {S : Sheaf (J.over U) RingCat.{w}}
  (φ : S ⟶ ((Over.forget U).sheafPushforwardContinuous RingCat.{w} (J.over U) J).obj R)
  [IsIso φ] [∀ X : C, Small.{v} (X ⟶ U)]
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

-- The underlying presheaf of `((Over.forget U).sheafPushforwardContinuous …).obj R` is
-- definitionally `(Over.forget U).op ⋙ R.obj`; restate `φ.hom` with that codomain so the
-- presheaf extension-by-zero instances match.
omit [IsIso φ] [∀ X : C, Small.{v} (X ⟶ U)] [HasWeakSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
private abbrev overPresheafHom : S.obj ⟶ (Over.forget U).op ⋙ R.obj := φ.hom

omit [∀ X : C, Small.{v} (X ⟶ U)] [HasWeakSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
private instance isIso_overPresheafHom : IsIso (overPresheafHom φ) :=
  inferInstanceAs (IsIso φ.hom)

/-- Restriction of module sheaves to `Over U` along an isomorphism of sheaves of rings is a right
adjoint in every module universe `v` for which each hom-type `X ⟶ U` is `v`-small. Its left
adjoint is extension by zero. -/
instance isRightAdjoint_pushforward_over :
    (SheafOfModules.pushforward.{v} φ).IsRightAdjoint :=
  have : (PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint :=
    PresheafOfModules.isRightAdjoint_pushforward_over (overPresheafHom φ)
  (SheafOfModules.PullbackConstruction.adjunction φ).isRightAdjoint

/-- Extension by zero from `Over U` along an isomorphism of sheaves of rings preserves finite
limits and is therefore exact. -/
instance preservesFiniteLimits_pullback_over :
    PreservesFiniteLimits (SheafOfModules.pullback.{v} φ) :=
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{v}
  have : (PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint :=
    PresheafOfModules.isRightAdjoint_pushforward_over (overPresheafHom φ)
  have : PreservesFiniteLimits (PresheafOfModules.pullback.{v} φ.hom) :=
    PresheafOfModules.preservesFiniteLimits_pullback_over (overPresheafHom φ)
  preservesFiniteLimits_of_natIso (SheafOfModules.pullbackIso φ).symm

/-- Restricting an injective sheaf of modules to `Over U` along an isomorphism of sheaves of rings
gives an injective sheaf of modules. -/
instance preservesInjectiveObjects_pushforward_over :
    (SheafOfModules.pushforward.{v} φ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (SheafOfModules.pullbackPushforwardAdjunction φ)

end Pushforward

section OverFunctor

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) (U : C) [∀ X : C, Small.{v} (X ⟶ U)]
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The public restriction-functor presentation `SheafOfModules.overFunctor R U` is a right adjoint.
Its semireducible wrapper needs a separate instance for instance search to match. -/
instance isRightAdjoint_overFunctor :
    (SheafOfModules.overFunctor.{v} R U).IsRightAdjoint :=
  inferInstanceAs
    (SheafOfModules.pushforward.{v} (F := Over.forget U) (𝟙 (R.over U))).IsRightAdjoint

/-- Restricting an injective sheaf of modules via `SheafOfModules.overFunctor R U` gives an
injective sheaf of modules. -/
instance preservesInjectiveObjects_overFunctor :
    (SheafOfModules.overFunctor.{v} R U).PreservesInjectiveObjects :=
  inferInstanceAs
    (SheafOfModules.pushforward.{v} (F := Over.forget U) (𝟙 (R.over U))).PreservesInjectiveObjects

end OverFunctor

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  [Functor.IsContinuous F J K] [Functor.IsContinuous G K J]
  (adj : F ⊣ G) (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat K J).obj S)
  (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom R ≫ (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app R =
      pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp F G J K J
    pushforwardCompHom φ ψ ≫ (Functor.sheafPushforwardContinuousNatTrans adj.unit _ _ _).app S =
      pushforwardIdHom S)

theorem isIso_pushforwardPushforwardAdj_counit [IsIso adj.unit] :
    IsIso (pushforwardPushforwardAdj.{v} adj φ ψ H₁ H₂).counit := by
  dsimp only [pushforwardPushforwardAdj]
  have := Functor.isContinuous_comp F G J K J
  refine IsIso.comp_isIso' (pushforwardComp _ _).isIso_hom (IsIso.comp_isIso' ?_ inferInstance)
  exact (pushforwardNatIso _ (asIso adj.unit)).isIso_hom

include ψ H₁ H₂ in
theorem isIso_pullbackPushforwardAdjunction_unit_of_isIso_unit [IsIso adj.unit]
    [(pushforward.{v} φ).IsRightAdjoint] :
    IsIso (pullbackPushforwardAdjunction.{v} φ).unit := by
  let t : Adjunction.Triple _ (pushforward.{v} φ) _ :=
    ⟨pullbackPushforwardAdjunction φ, pushforwardPushforwardAdj adj φ ψ H₁ H₂⟩
  exact t.isIso_unit_iff_isIso_counit.mpr
    (isIso_pushforwardPushforwardAdj_counit adj φ ψ H₁ H₂)

end Adjunction

section OverMap

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) {X Y : C} (i : X ⟶ Y) [Mono i]

instance isIso_overMapPushforwardAdj_counit :
    IsIso (show overMap.{v} R i ⊣ overPullback R i from overMapPushforwardAdj R i).counit := by
  have : IsIso (Over.mapPullbackAdj i).unit :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun _ ↦ inferInstance
  exact isIso_pushforwardPushforwardAdj_counit (Over.mapPullbackAdj i) _ _ _ _

/-- Restricting after extension by zero along a monomorphism recovers the original
module sheaf via the canonical unit of the pullback-pushforward adjunction. -/
instance isIso_pullbackPushforwardAdjunction_unit_overMap
    [(pushforward.{v} (F := Over.map i) (Sheaf.pushforwardOverMapIso R i).inv).IsRightAdjoint] :
    IsIso (pullbackPushforwardAdjunction.{v} (F := Over.map i)
      (Sheaf.pushforwardOverMapIso R i).inv).unit := by
  let t : Adjunction.Triple _ (overMap.{v} R i) _ :=
    ⟨pullbackPushforwardAdjunction (F := Over.map i) (Sheaf.pushforwardOverMapIso R i).inv,
      overMapPushforwardAdj R i⟩
  exact t.isIso_unit_iff_isIso_counit.mpr (isIso_overMapPushforwardAdj_counit R i)

end OverMap

end

end SheafOfModules
