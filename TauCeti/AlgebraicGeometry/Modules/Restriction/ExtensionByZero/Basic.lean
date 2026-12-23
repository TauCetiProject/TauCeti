/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Extension by zero from an open subscheme

For an open subscheme `U` of `X`, `Scheme.Modules.extendByZero U` is the exact left
adjoint of restriction. Its adjunction unit is invertible, so extending a module sheaf by
zero and then restricting to `U` recovers that module sheaf.
At a point outside `U`, the stalk of an extension by zero is trivial
(`Scheme.Modules.subsingleton_stalk_extendByZero`), while at a point of `U` the counit is
invertible on stalks; hence the counit is a monomorphism. A morphism out of `M` kills the counit
`j_! (M|_U) ⟶ M` exactly when its restriction to `U` vanishes
(`Scheme.Modules.extendByZeroAdjunction_counit_app_comp_eq_zero_iff`).

For nested opens `U ≤ V`, `Scheme.Modules.restrictExtendByZeroMap` compares the extensions by
zero of the restrictions to `U` and to `V`. It is compatible with the counits and with
composition. For the full open the counit is invertible.

The construction transports Mathlib's module-sheaf pullback along `Over.forget U` through
`Scheme.Modules.overEquiv U`. Exactness is supplied by
`SheafOfModules.preservesFiniteLimits_pullback_over`; the unit isomorphism follows from the
adjoint triple with restriction and ordinary pushforward.

## References

* The Stacks Project, Modules on Sites, Section 18.19 (extension by zero).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (U : X.Opens)

/-- Extension by zero of module sheaves from the open subscheme `U` to `X`. -/
def extendByZero : U.toScheme.Modules ⥤ X.Modules :=
  (overEquiv U).inverse ⋙
    SheafOfModules.pullback.{u} (F := Over.forget U) (𝟙 (X.ringCatSheaf.over U))

/-- Extension by zero is left adjoint to restriction to the open subscheme. -/
def extendByZeroAdjunction : extendByZero U ⊣ restrictFunctor U.ι :=
  ((overEquiv U).symm.toAdjunction.comp
    (SheafOfModules.pullbackPushforwardAdjunction (F := Over.forget U)
      (𝟙 (X.ringCatSheaf.over U)))).ofNatIsoRight (overFunctorEquiv U)

instance : (extendByZero U).IsLeftAdjoint :=
  (extendByZeroAdjunction U).isLeftAdjoint

/-- Extension by zero is left exact; together with its left-adjoint property this gives
exactness on arbitrary module sheaves. -/
instance preservesFiniteLimits_extendByZero : PreservesFiniteLimits (extendByZero U) :=
  inferInstanceAs (PreservesFiniteLimits ((overEquiv U).inverse ⋙
    SheafOfModules.pullback.{u} (F := Over.forget U) (𝟙 (X.ringCatSheaf.over U))))

instance : (extendByZero U).Additive :=
  (extendByZero U).additive_of_preserves_binary_products

/-- A module sheaf on `U` is recovered by restricting its extension by zero. -/
instance isIso_extendByZeroAdjunction_unit : IsIso (extendByZeroAdjunction U).unit :=
  (Adjunction.Triple.isIso_unit_iff_isIso_counit
    (⟨extendByZeroAdjunction U, restrictAdjunction U.ι⟩)).mpr inferInstance

/-- The inverse of the adjunction unit identifies restriction of extension by zero with
the identity functor on module sheaves on `U`. -/
def extendByZeroCompRestrictIso :
    extendByZero U ⋙ restrictFunctor U.ι ≅ 𝟭 U.toScheme.Modules :=
  (asIso (extendByZeroAdjunction U).unit).symm

@[simp]
lemma extendByZeroCompRestrictIso_hom_app (N : U.toScheme.Modules) :
    (extendByZeroCompRestrictIso U).hom.app N =
      inv ((extendByZeroAdjunction U).unit.app N) := by
  simp [extendByZeroCompRestrictIso]

@[simp]
lemma extendByZeroCompRestrictIso_inv_app (N : U.toScheme.Modules) :
    (extendByZeroCompRestrictIso U).inv.app N =
      (extendByZeroAdjunction U).unit.app N :=
  (rfl)

/-- The stalk of an extension by zero vanishes outside the extending open.
This is the module-sheaf counterpart of
`TopologicalSpace.Opens.isZero_stalk_extendByZero_obj`, using the module skyscraper adjunction. -/
theorem subsingleton_stalk_extendByZero (N : U.toScheme.Modules) {x : X} (hx : x ∉ U) :
    Subsingleton (((extendByZero U).obj N).presheaf.stalk x) := by
  let M := (extendByZero U).obj N
  let T := M.presheaf.stalk x
  let : Module (TopCat.Presheaf.stalk (C := CommRingCat) (X := X.toTopCat) X.sheaf.obj x) T :=
    inferInstanceAs (Module (X.presheaf.stalk x) (M.presheaf.stalk x))
  let S : X.Modules := TauCeti.SheafOfModules.skyscraper X.sheaf x T
  have hS : IsZero (S.restrict U.ι) := by
    refine (isZero_restrict_iff S U).2 fun V hV ↦ ?_
    -- Sections of the skyscraper are functions on the proposition that its point lies in V.
    exact ⟨fun s t ↦ funext fun p ↦ (hx (hV p.down)).elim⟩
  have : Subsingleton (N ⟶ S.restrict U.ι) := ⟨hS.eq_of_tgt⟩
  have : Subsingleton (M ⟶ S) :=
    ((extendByZeroAdjunction U).homEquiv N S).injective.subsingleton
  -- State the Hom equivalence in the category X.Modules for instance search.
  let e : (T →ₗ[X.presheaf.stalk x] T) ≃ (M ⟶ S) :=
    TauCeti.SheafOfModules.skyscraperHomEquiv x T M
  have : Subsingleton (T →ₗ[X.presheaf.stalk x] T) := e.injective.subsingleton
  exact subsingleton_of_forall_eq 0 fun t ↦
    congrArg (fun f : T →ₗ[X.presheaf.stalk x] T ↦ f t)
      (Subsingleton.elim LinearMap.id 0)

/-- The abelian stalk of an extension by zero vanishes outside the extending open. -/
lemma isZero_stalkFunctor_obj_extendByZero (N : U.toScheme.Modules) {x : X} (hx : x ∉ U) :
    IsZero ((stalkFunctor x).obj ((extendByZero U).obj N)) := by
  rw [stalkFunctor_obj]
  have := subsingleton_stalk_extendByZero U N hx
  exact AddCommGrpCat.isZero_of_subsingleton _

section Nested

variable {U} {V W : X.Opens}

/-- Restricting the counit of extension by zero from an open to a smaller open gives an
isomorphism. -/
lemma isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app (h : U ≤ V) (M : X.Modules) :
    IsIso ((restrictFunctor U.ι).map ((extendByZeroAdjunction V).counit.app M)) := by
  have : (extendByZero V).Full := (extendByZeroAdjunction V).fullyFaithfulLOfIsIsoUnit.full
  have : (extendByZero V).Faithful :=
    (extendByZeroAdjunction V).fullyFaithfulLOfIsIsoUnit.faithful
  exact isIso_restrictFunctor_map_of_le _ h

/-- A morphism `M ⟶ N` kills the extension by zero `j_! (M|_U) ⟶ M` exactly when its restriction
to `U` vanishes. -/
theorem extendByZeroAdjunction_counit_app_comp_eq_zero_iff {M N : X.Modules} (f : M ⟶ N) :
    (extendByZeroAdjunction U).counit.app M ≫ f = 0 ↔ (restrictFunctor U.ι).map f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app (le_refl U) M
    rw [← cancel_epi ((restrictFunctor U.ι).map ((extendByZeroAdjunction U).counit.app M)),
      ← Functor.map_comp, h, Functor.map_zero, comp_zero]
  · have hn := (extendByZeroAdjunction U).counit.naturality f
    rw [Functor.id_map] at hn
    rw [← hn, Functor.comp_map, h, Functor.map_zero, zero_comp]

/-- At a point of the open, the counit of extension by zero is invertible on stalks. -/
lemma isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (M : X.Modules) {x : X}
    (hx : x ∈ U) :
    IsIso ((stalkFunctor x).map ((extendByZeroAdjunction U).counit.app M)) := by
  have := isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app (le_refl U) M
  dsimp only [stalkFunctor_obj, stalkFunctor_map]
  rw [ConcreteCategory.isIso_iff_bijective, ← Hom.coe_stalkₗ]
  exact Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map U.ι
    ((extendByZeroAdjunction U).counit.app M) (by simpa using hx)

variable (U) in
/-- The extension-by-zero counit embeds the extended restriction as a subsheaf. -/
instance mono_extendByZeroAdjunction_counit_app (M : X.Modules) :
    Mono ((extendByZeroAdjunction U).counit.app M) := by
  apply (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).mono_of_mono_map
  refine (TopCat.Presheaf.mono_iff_stalk_mono _).2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M hx
    dsimp only [stalkFunctor_obj, stalkFunctor_map] at this
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom, AddCommGrpCat.mono_iff_injective]
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).injective
  · exact (isZero_stalkFunctor_obj_extendByZero U _ hx).mono _

/-- Restriction to the full open followed by extension by zero recovers the module sheaf. -/
instance isIso_extendByZeroAdjunction_counit_top :
    IsIso (extendByZeroAdjunction (⊤ : X.Opens)).counit := by
  have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
  have : (restrictFunctor (⊤ : X.Opens).ι).IsEquivalence :=
    restrictEquivalence_functor (asIso (⊤ : X.Opens).ι) ▸
      (restrictEquivalence (asIso (⊤ : X.Opens).ι)).isEquivalence_functor
  infer_instance

variable (U) in
/-- Restrict a module sheaf to an open and extend it back by zero. -/
abbrev restrictExtendByZero : X.Modules ⥤ X.Modules :=
  restrictFunctor U.ι ⋙ extendByZero U

/-- The comparison for nested opens is the adjoint transpose of the inverse, over the smaller
open, of the counit of extension by zero from the larger open. -/
def restrictExtendByZeroMap (h : U ≤ V) : restrictExtendByZero U ⟶ restrictExtendByZero V :=
  have : IsIso (Functor.whiskerRight (extendByZeroAdjunction V).counit (restrictFunctor U.ι)) :=
    (NatTrans.isIso_iff_isIso_app _).2
      (isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app h)
  Functor.whiskerRight (inv (Functor.whiskerRight (extendByZeroAdjunction V).counit
    (restrictFunctor U.ι))) (extendByZero U) ≫
    Functor.whiskerLeft (restrictExtendByZero V) (extendByZeroAdjunction U).counit

/-- The comparison for nested opens commutes with the two counits. -/
@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_app_counit (h : U ≤ V) (M : X.Modules) :
    (restrictExtendByZeroMap h).app M ≫ (extendByZeroAdjunction V).counit.app M =
      (extendByZeroAdjunction U).counit.app M := by
  have := isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app h M
  simp only [restrictExtendByZeroMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatIso.isIso_inv_app]
  have hn := (extendByZeroAdjunction U).counit.naturality
    ((extendByZeroAdjunction V).counit.app M)
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc]
  simp

/-- The comparison for nested opens commutes with the two counits, as natural
transformations. -/
@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_counit (h : U ≤ V) :
    restrictExtendByZeroMap h ≫ (extendByZeroAdjunction V).counit =
      (extendByZeroAdjunction U).counit := by
  apply NatTrans.ext'
  funext M
  exact restrictExtendByZeroMap_app_counit h M

@[simp]
lemma restrictExtendByZeroMap_refl : restrictExtendByZeroMap (le_refl U) = 𝟙 _ := by
  apply NatTrans.ext'
  funext M
  apply (cancel_mono ((extendByZeroAdjunction U).counit.app M)).1
  simp

@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_app_comp (h : U ≤ V) (k : V ≤ W) (M : X.Modules) :
    (restrictExtendByZeroMap h).app M ≫ (restrictExtendByZeroMap k).app M =
      (restrictExtendByZeroMap (h.trans k)).app M := by
  apply (cancel_mono ((extendByZeroAdjunction W).counit.app M)).1
  simp

/-- The comparison for a chain of inclusions is the composite of the two comparisons. -/
@[reassoc (attr := simp)]
lemma restrictExtendByZeroMap_comp (h : U ≤ V) (k : V ≤ W) :
    restrictExtendByZeroMap h ≫ restrictExtendByZeroMap k =
      restrictExtendByZeroMap (h.trans k) := by
  apply NatTrans.ext'
  funext M
  exact restrictExtendByZeroMap_app_comp h k M

end Nested

end AlgebraicGeometry.Scheme.Modules

end
