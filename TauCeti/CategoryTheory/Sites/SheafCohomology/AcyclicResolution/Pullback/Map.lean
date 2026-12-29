/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Inverse image of classes of sections, followed by a morphism of resolutions

Let `u` be a continuous functor of sites with exact inverse image `u^*`, and let `ψ : u^* R ⟶ R'`
lift `φ : u^* F ⟶ F'`, for resolutions `R` of `F` and `R'` of `F'`. This file computes the map
`Hⁿ(U, F) ⟶ Hⁿ(V, u^* F) ⟶ Hⁿ(V, F')` given by `V ⟶ u(U)` and `φ` on classes of sections of `Rⁿ`.
-/

public section

open CategoryTheory Limits Opposite CochainComplex HomologicalComplex TauCeti.CategoryTheory

namespace CategoryTheory.Functor

universe v u₁ u₂

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  {F : Sheaf J AddCommGrpCat.{v}} {R : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ}
  {F' : Sheaf K AddCommGrpCat.{v}} {R' : CochainComplex (Sheaf K AddCommGrpCat.{v}) ℕ}
  (ψ : ((u.sheafPullback AddCommGrpCat.{v} J K).mapHomologicalComplex _).obj R ⟶ R')
  {n : ℕ} {U : C} {V : D} (a : V ⟶ u.obj U)
  (s : (R.X n).obj.obj (op U)) (hs : (R.d n (n + 1)).hom.app (op U) s = 0)
  {t : (R'.X n).obj.obj (op V)}
  (ht : (ψ.f n).hom.app (op V) (((u.sheafPullback AddCommGrpCat.{v} J K).obj (R.X n)).obj.map a.op
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).unit.app (R.X n)).hom.app (op U) s)) = t)

include hs ht in
/-- If a section `s` of `Rⁿ` over `U` is killed by the differential, so is the image `t` under
`ψ : u^* R ⟶ R'` of the restriction along `a : V ⟶ u(U)` of the inverse image of `s`. -/
lemma d_hom_app_eq_zero_of_sheafPullback_unit : (R'.d n (n + 1)).hom.app (op V) t = 0 := by
  let η := (u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).unit
  have h := congr($(η.naturality (R.d n (n + 1))).hom.app (op U) s)
  rw [Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply, id_map, hs, map_zero, comp_map,
    sheafPushforwardContinuous_map_hom_app] at h
  rw [← ht, ← Sheaf.comp_hom_app_apply, ψ.comm, Sheaf.comp_hom_app_apply]
  exact (congrArg _ (d_app_map_eq_zero (((sheafToPresheaf K _).mapHomologicalComplex _).obj
    (((u.sheafPullback _ J K).mapHomologicalComplex _).obj R)) a.op _ h.symm)).trans (map_zero _)

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  (ι : F ⟶ R.X 0) [Mono ι] (hι : ι ≫ R.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (R.d 0 1) hι).Exact) (hR : ∀ j, R.ExactAt (j + 1))
  (ι' : F' ⟶ R'.X 0) [Mono ι'] (hι₁ : ι' ≫ R'.d 0 1 = 0)
  (hι₁' : (ShortComplex.mk ι' (R'.d 0 1) hι₁).Exact) (hR' : ∀ j, R'.ExactAt (j + 1))
  {φ : (u.sheafPullback AddCommGrpCat.{v} J K).obj F ⟶ F'}
  (hψ : (u.sheafPullback AddCommGrpCat.{v} J K).map ι ≫ ψ.f 0 = φ ≫ ι')

include hψ in
/-- **Classes of sections under inverse image and a morphism of resolutions.** Let `ψ : u^* R ⟶ R'`
lift `φ : u^* F ⟶ F'`, for resolutions `R` of `F` and `R'` of `F'`, and let `a : V ⟶ u(U)`. Pullback
along `a`, then `φ`, sends the class of a section `s` of `Rⁿ` over `U` killed by the differential to
the class of the image `t` under `ψ` of the restriction along `a` of the inverse image of `s`. -/
theorem cohomologyPresheafFunctor_map_app_pullback_resolutionClass :
    ((Sheaf.cohomologyPresheafFunctor K n).map φ).app (op V)
        (Sheaf.H'.pullback (u.sheafPullback AddCommGrpCat.{v} J K)
          (u.freeYonedaSheafToSheafPullback J K) F n a
          (Sheaf.H'.resolutionClass ι hι hι' hR U s hs)) =
      Sheaf.H'.resolutionClass ι' hι₁ hι₁' hR' V t
        (u.d_hom_app_eq_zero_of_sheafPullback_unit ψ a s hs ht) := by
  subst ht
  rw [Sheaf.H'.pullback_sheafPullback_resolutionClass (K := K) u ι hι hι' hR
    (map_augmentation_comp_d _ hι) (map_augmentation_exact _ hι') (map_exactAt_succ _ hR)]
  exact Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass _ _ _ _ _ ι' hι₁ hι₁' hR' hψ _ _

end CategoryTheory.Functor
