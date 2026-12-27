/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Condensed.TopComparison
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Condensed.Discrete.Module

import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Condensed sets and modules of continuous maps to a topological space

Mathlib defines the condensed set `TopCat.toCondensedSet` for topological spaces in
`Type (u + 1)`. A space `X` in `Type u`, for instance a topological group that is tested on compact
Hausdorff spaces in the same universe, has the condensed set of `ULift X`. Its sections over a
compact Hausdorff space `S` are the continuous maps `S → X`.

Let `E` be a topological module over a ring `R`, and let `P` be a property of compact Hausdorff
spaces for which Mathlib's `TopCat.toSheafCompHausLike` gives the sheaf of continuous maps to a
topological space on the coherent site of `CompHausLike P`. This file also equips the sheaf of
continuous maps to `E` with its pointwise module structure
(`TauCeti.moduleSheafCompHausLike`). The condensed module `TauCeti.condensedModOfTop` and the light
condensed module `TauCeti.lightCondModOfTop` of `E` are the cases of compact Hausdorff spaces and
of light profinite sets.

## Main definitions

* `TauCeti.toCondensedSetSectionEquiv`: the continuous maps `S → X` are the sections over `S` of the
  condensed set of `X`, naturally in `S` (`TauCeti.map_toCondensedSetSectionEquiv`) and in `X`
  (`ContinuousMap.toCondensedSetMap_app`).
* `ContinuousMap.toCondensedSetMap`: the morphism of condensed sets of a continuous map `X → Y`.
* `TauCeti.moduleSheafCompHausLike`: the sheaf of modules of continuous maps to a topological
  module, with sections `TauCeti.moduleSheafCompHausLikeSectionsEquiv`.
* `TauCeti.moduleSheafCompHausLikeIsoLocallyConstant`: when the topological module is discrete,
  this sheaf agrees with the locally constant module sheaf
  `(CompHausLike.LocallyConstantModule.functor R hs).obj (ModuleCat.of R E)`.
-/

public section

universe u w v

open CategoryTheory Opposite

namespace TauCeti

section CondensedSet

variable {X : Type u} [TopologicalSpace X] {S T : CompHaus.{u}}

/-- The continuous maps `S → X` are the sections over `S` of the condensed set of `X`. -/
-- By the definition of `TopCat.toCondensedSet`, the sections over `S` are the continuous maps from
-- `S` to `ULift X`.
def toCondensedSetSectionEquiv :
    C(S, X) ≃ (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.obj (op S) :=
  ((Homeomorph.refl S).arrowCongr Homeomorph.ulift.symm).toEquiv

/-- The section of a continuous map `g : S → X`, as a continuous map `S → ULift X`, is `g`. -/
@[simp]
theorem toCondensedSetSectionEquiv_apply (g : C(S, X)) (s : S) :
    DFunLike.coe (F := C(S, ULift.{u + 1} X)) (toCondensedSetSectionEquiv g) s = ULift.up (g s) :=
  (rfl)

/-- The continuous map of a section, which is a continuous map `S → ULift X`, has the same
values. -/
@[simp]
theorem toCondensedSetSectionEquiv_symm_apply
    (g : (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.obj (op S)) (s : S) :
    toCondensedSetSectionEquiv.symm g s =
      (DFunLike.coe (F := C(S, ULift.{u + 1} X)) g s).down := (rfl)

/-- Restriction of a section of the condensed set of `X` along `π` is composition with `π`. -/
-- Not a simp lemma: `simp` unfolds the restriction maps of `TopCat.toCondensedSet`.
theorem map_toCondensedSetSectionEquiv (π : T ⟶ S) (g : C(S, X)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.map π.op (toCondensedSetSectionEquiv g) =
      toCondensedSetSectionEquiv (g.comp π.hom.hom) := (rfl)

end CondensedSet

section ModuleSheaf

variable (P : TopCat.{u} → Prop) (R : Type v) [Ring R] (E : Type (max u w)) [AddCommGroup E]
  [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E]

/-- The presheaf of continuous maps into a topological module, with pointwise operations. -/
private def modulePresheafCompHausLike :
    (CompHausLike.{u} P)ᵒᵖ ⥤ ModuleCat.{max u w} R where
  obj S := ModuleCat.of R C(S.unop, E)
  map f := ModuleCat.ofHom
    { toFun := fun φ ↦ φ.comp f.unop.hom.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable [CompHausLike.HasExplicitFiniteCoproducts.{0} P] [CompHausLike.HasExplicitPullbacks.{u} P]
  (hs : ∀ ⦃X Y : CompHausLike P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)

/-- The sheaf of modules of continuous maps to a topological module `E` on the coherent site of
`CompHausLike P`. -/
noncomputable def moduleSheafCompHausLike :
    have := CompHausLike.preregular hs
    Sheaf (coherentTopology (CompHausLike.{u} P)) (ModuleCat.{max u w} R) where
  obj := modulePresheafCompHausLike.{u, w} P R E
  property := by
    have := CompHausLike.preregular hs
    apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (s := forget (ModuleCat.{max u w} R))
    -- After forgetting the module structure this is the sheaf of continuous maps to `E`.
    exact (TopCat.toSheafCompHausLike.{w, u} P (TopCat.of E) hs).property

/-- Sections of `moduleSheafCompHausLike P R E hs`, presented as continuous maps. -/
noncomputable def moduleSheafCompHausLikeSectionsEquiv (S : CompHausLike.{u} P) :
    (moduleSheafCompHausLike.{u, w} P R E hs).obj.obj (op S) ≃ₗ[R] C(S, E) :=
  LinearEquiv.refl R _

/-- Restricting a section of `moduleSheafCompHausLike P R E hs` is precomposition. -/
@[simp]
theorem moduleSheafCompHausLikeSectionsEquiv_map_apply {S T : CompHausLike.{u} P} (f : S ⟶ T)
    (φ : (moduleSheafCompHausLike.{u, w} P R E hs).obj.obj (op T)) (x : S) :
    moduleSheafCompHausLikeSectionsEquiv P R E hs S
        ((moduleSheafCompHausLike P R E hs).obj.map f.op φ) x =
      moduleSheafCompHausLikeSectionsEquiv P R E hs T φ (f x) :=
  (rfl)

/-- The underlying presheaf of sets of `moduleSheafCompHausLike P R E hs` is that of Mathlib's sheaf
of continuous maps to the space `E`. -/
noncomputable def moduleSheafCompHausLikeForgetIso :
    (moduleSheafCompHausLike.{u, w} P R E hs).obj ⋙ forget (ModuleCat.{max u w} R) ≅
      (TopCat.toSheafCompHausLike.{w, u} P (TopCat.of E) hs).obj :=
  NatIso.ofComponents
    (fun S ↦ (moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S.unop).toEquiv.toIso)
    fun _ ↦ rfl

/-- On sections, `moduleSheafCompHausLikeForgetIso` is the identification of sections with
continuous maps. -/
theorem moduleSheafCompHausLikeForgetIso_hom_app_apply (S : CompHausLike.{u} P)
    (φ : (moduleSheafCompHausLike.{u, w} P R E hs).obj.obj (op S)) :
    (moduleSheafCompHausLikeForgetIso.{u, w} P R E hs).hom.app (op S) φ =
      moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S φ :=
  (rfl)

end ModuleSheaf

section Discrete

variable (P : TopCat.{u} → Prop) (R : Type (max u w)) [Ring R] (E : Type (max u w))
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E] [DiscreteTopology E]
  [CompHausLike.HasExplicitFiniteCoproducts.{0} P] [CompHausLike.HasExplicitPullbacks.{u} P]
  (hs : ∀ ⦃X Y : CompHausLike P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)

/-- The linear equivalence between locally constant and continuous maps into a discrete module. -/
private def locallyConstantLinearEquivContinuousMap (X : Type u) [TopologicalSpace X] :
    LocallyConstant X E ≃ₗ[R] C(X, E) where
  toLinearMap := LocallyConstant.toContinuousMapLinearMap R
  __ := LocallyConstant.equivContinuousMap X E

private theorem locallyConstantLinearEquivContinuousMap_apply (X : Type u) [TopologicalSpace X]
    (f : LocallyConstant X E) (x : X) :
    locallyConstantLinearEquivContinuousMap.{u, w} R E X f x = f x :=
  congrFun (LocallyConstant.coe_continuousMap f) x

private theorem locallyConstantLinearEquivContinuousMap_symm_apply (X : Type u) [TopologicalSpace X]
    (f : C(X, E)) (x : X) :
    (locallyConstantLinearEquivContinuousMap.{u, w} R E X).symm f x = f x :=
  congrFun (LocallyConstant.coe_equivContinuousMap_symm f) x

/-- When `E` has the discrete topology, the sheaf of continuous maps to `E` on `CompHausLike P`
agrees with the sheaf of locally constant maps to `E`. -/
noncomputable def moduleSheafCompHausLikeIsoLocallyConstant :
    have := CompHausLike.preregular hs
    moduleSheafCompHausLike.{u, w} P R E hs ≅
      (CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj (ModuleCat.of R E) :=
  letI := CompHausLike.preregular hs
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun S ↦ (moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S.unop ≪≫ₗ
      (locallyConstantLinearEquivContinuousMap.{u, w} R E S.unop).symm ≪≫ₗ
      (ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs
        (ModuleCat.of R E) S.unop).symm).toModuleIso)
    fun {S T} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
      (ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs
        (ModuleCat.of R E) T.unop).injective <| LocallyConstant.ext fun x ↦ by
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply,
          locallyConstantLinearEquivContinuousMap_symm_apply]
        have h := ModuleCat.compHausLikeLocallyConstantSectionsEquiv_map_apply.{u, w} hs
          (ModuleCat.of R E) f.unop
          ((ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs
            (ModuleCat.of R E) S.unop).symm
            ((locallyConstantLinearEquivContinuousMap.{u, w} R E S.unop).symm
              (moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S.unop φ))) x
        rw [LinearEquiv.apply_symm_apply,
          locallyConstantLinearEquivContinuousMap_symm_apply] at h
        refine (moduleSheafCompHausLikeSectionsEquiv_map_apply.{u, w} P R E hs f.unop φ x).trans ?_
        exact h.symm

/-- On sections over `S`, `moduleSheafCompHausLikeIsoLocallyConstant` regards a continuous map to
the discrete module `E` as a locally constant one. -/
@[simp]
theorem moduleSheafCompHausLikeIsoLocallyConstant_hom_hom_app_apply (S : CompHausLike.{u} P)
    (φ : (moduleSheafCompHausLike.{u, w} P R E hs).obj.obj (op S)) (x : S) :
    have := CompHausLike.preregular hs
    ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs (ModuleCat.of R E) S
        ((moduleSheafCompHausLikeIsoLocallyConstant.{u, w} P R E hs).hom.hom.app (op S) φ) x =
      moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S φ x := by
  let := CompHausLike.preregular hs
  -- Unfolds `moduleSheafCompHausLikeIsoLocallyConstant` (`preimageIso` of `NatIso.ofComponents`).
  have h : (moduleSheafCompHausLikeIsoLocallyConstant.{u, w} P R E hs).hom.hom.app (op S) φ =
      (ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs (ModuleCat.of R E) S).symm
        ((locallyConstantLinearEquivContinuousMap.{u, w} R E S).symm
          (moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S φ)) := rfl
  rw [h, LinearEquiv.apply_symm_apply]
  exact locallyConstantLinearEquivContinuousMap_symm_apply.{u, w} R E S _ x

/-- On sections over `S`, the inverse of `moduleSheafCompHausLikeIsoLocallyConstant` regards a
locally constant map to `E` as a continuous one. -/
@[simp]
theorem moduleSheafCompHausLikeIsoLocallyConstant_inv_hom_app_apply (S : CompHausLike.{u} P)
    (φ : have := CompHausLike.preregular hs
      ((CompHausLike.LocallyConstantModule.functor.{w, u} R hs).obj (ModuleCat.of R E)).obj.obj
        (op S))
    (x : S) :
    moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S
        ((moduleSheafCompHausLikeIsoLocallyConstant.{u, w} P R E hs).inv.hom.app (op S) φ) x =
      ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs (ModuleCat.of R E) S φ x := by
  let := CompHausLike.preregular hs
  -- Unfolds `moduleSheafCompHausLikeIsoLocallyConstant` (`preimageIso` of `NatIso.ofComponents`).
  have h : (moduleSheafCompHausLikeIsoLocallyConstant.{u, w} P R E hs).inv.hom.app (op S) φ =
      (moduleSheafCompHausLikeSectionsEquiv.{u, w} P R E hs S).symm
        (locallyConstantLinearEquivContinuousMap.{u, w} R E S
          (ModuleCat.compHausLikeLocallyConstantSectionsEquiv.{u, w} hs (ModuleCat.of R E) S φ)) :=
    rfl
  rw [h, LinearEquiv.apply_symm_apply]
  exact locallyConstantLinearEquivContinuousMap_apply.{u, w} R E S _ x

end Discrete

end TauCeti

namespace ContinuousMap

open TauCeti

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {S : CompHaus.{u}}

/-- The morphism of condensed sets of a continuous map `f : X → Y`. -/
-- The source and the target are written with `ULift`, as in `TauCeti.toCondensedSetSectionEquiv`.
-- They are the objects `TopCat.uliftFunctor.obj` of `X` and `Y` by definition, but not
-- syntactically.
noncomputable def toCondensedSetMap (f : C(X, Y)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ (TopCat.of (ULift.{u + 1} Y)).toCondensedSet :=
  topCatToCondensedSet.map (TopCat.uliftFunctor.{u + 1}.map (TopCat.ofHom f))

/-- The morphism of condensed sets of `f` is the image of `f` under Mathlib's functors. -/
theorem toCondensedSetMap_def (f : C(X, Y)) : f.toCondensedSetMap =
    topCatToCondensedSet.map (TopCat.uliftFunctor.{u + 1}.map (TopCat.ofHom f)) := (rfl)

/-- The morphism of condensed sets of a continuous map `f : X → Y` acts on sections by composition
with `f`. -/
@[simp]
theorem toCondensedSetMap_app (f : C(X, Y)) (g : C(S, X)) :
    f.toCondensedSetMap.hom.app (op S) (toCondensedSetSectionEquiv g) =
      toCondensedSetSectionEquiv (f.comp g) := (rfl)

@[simp]
theorem toCondensedSetMap_id : (ContinuousMap.id X).toCondensedSetMap = 𝟙 _ :=
  (TopCat.uliftFunctor.{u + 1} ⋙ topCatToCondensedSet).map_id (TopCat.of X)

@[simp, reassoc]
theorem toCondensedSetMap_comp {Z : Type u} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (g.comp f).toCondensedSetMap = f.toCondensedSetMap ≫ g.toCondensedSetMap :=
  (TopCat.uliftFunctor.{u + 1} ⋙ topCatToCondensedSet).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

end ContinuousMap
