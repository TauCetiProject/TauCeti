/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Condensed.TopComparison
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The sheaf of modules of continuous maps to a topological module

Let `E` be a topological module over a ring `R`, and let `P` be a property of compact Hausdorff
spaces for which Mathlib's `TopCat.toSheafCompHausLike` gives the sheaf of continuous maps to a
topological space on the coherent site of `CompHausLike P`. This file equips the sheaf of
continuous maps to `E` with its pointwise module structure
(`TauCeti.moduleSheafCompHausLike`). The condensed module `TauCeti.condensedModOfTop` and the light
condensed module `TauCeti.lightCondModOfTop` of `E` are the cases of compact Hausdorff spaces and
of light profinite sets.
-/

public section

universe u w v

open CategoryTheory Opposite

namespace TauCeti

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

end TauCeti
