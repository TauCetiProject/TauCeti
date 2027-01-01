/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# Tensor products under restriction along open immersions

Restriction along an open immersion `j : U ⟶ Y` is lax monoidal with invertible tensor map
(`Scheme.Modules.restrictFunctorLaxMonoidal`, `Scheme.Modules.isIso_restrictFunctor_μ`). Hence
`(M ⊗ N)|_U ≅ M|_U ⊗ N|_U`, naturally in `M` (`Scheme.Modules.tensorRightRestrictIso`).
The restriction--pullback isomorphism identifies this tensor map with the inverse of the
canonical pullback comparison (`Scheme.Modules.restrictFunctorIsoPullback_inv_app_tensor`).

Call a module `M` flat if tensoring with `M` is exact on all modules. Flatness passes to open
subschemes (`Scheme.Modules.preservesFiniteLimits_tensorLeft_restrict`): a module `N` on `U` is the
restriction of `j_* N`, so `M|_U ⊗ N` is the restriction of `M ⊗ j_* N`.

## References

* G. M. Kelly, *Doctrinal adjunction*, Lecture Notes in Mathematics 420 (1974).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

section OpenImmersion

variable {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]

/-- Restriction of modules along an open immersion `j` is lax monoidal, as the pushforward of
sheaves of modules along the functor of opens `j.opensFunctor`
(`SheafOfModules.pushforwardLaxMonoidal`). -/
instance restrictFunctorLaxMonoidal : (restrictFunctor j).LaxMonoidal :=
  SheafOfModules.pushforwardLaxMonoidal (restrictRingCatSheafHom j)

/-- The unit `M ⟶ j_* (M|_U)` of the restriction--pushforward adjunction along an open immersion
is compatible with the tensor maps of restriction and pushforward. -/
lemma restrictAdjunction_unit_app_tensor (M N : Y.Modules) :
    (restrictAdjunction j).unit.app (M ⊗ N) =
      ((restrictAdjunction j).unit.app M ⊗ₘ (restrictAdjunction j).unit.app N) ≫
        μ (pushforward j) _ _ ≫ (pushforward j).map (μ (restrictFunctor j) M N) :=
  -- The adjunction of opens is stated for `IsOpenMap.functor`, which is `j.opensFunctor`; `show`
  -- restates it in the form the sheaf-level lemma unifies with `restrictAdjunction j`.
  (show j.opensFunctor ⊣ TopologicalSpace.Opens.map j.base from
    j.isOpenEmbedding.isOpenMap.adjunction).pushforwardPushforwardAdj_unit_app_tensor
      (restrictRingCatSheafHom j) j.toRingCatSheafHom _ _ M N

/-- The counit `(j_* A)|_U ⟶ A` of the restriction--pushforward adjunction along an open
immersion is compatible with the tensor maps of restriction and pushforward. -/
lemma restrictAdjunction_counit_app_tensor (A B : U.Modules) :
    μ (restrictFunctor j) ((pushforward j).obj A) ((pushforward j).obj B) ≫
      (restrictFunctor j).map (μ (pushforward j) A B) ≫
        (restrictAdjunction j).counit.app (A ⊗ B) =
      ((restrictAdjunction j).counit.app A ⊗ₘ (restrictAdjunction j).counit.app B) :=
  -- As in `restrictAdjunction_unit_app_tensor`, the adjunction of opens is restated with `show`.
  (show j.opensFunctor ⊣ TopologicalSpace.Opens.map j.base from
    j.isOpenEmbedding.isOpenMap.adjunction).pushforwardPushforwardAdj_counit_app_tensor
      (restrictRingCatSheafHom j) j.toRingCatSheafHom _ _ A B

/-- Restriction of modules along an open immersion commutes with tensor products: its tensor
map `M|_U ⊗ N|_U ⟶ (M ⊗ N)|_U` is an isomorphism. -/
instance isIso_restrictFunctor_μ (M N : Y.Modules) : IsIso (μ (restrictFunctor j) M N) :=
  (restrictAdjunction j).isIso_μ_of_unit_of_counit (restrictAdjunction_unit_app_tensor j M N)
    (restrictAdjunction_counit_app_tensor j _ _)

/-- Restriction of modules along an open immersion commutes with tensoring with `N`: the
isomorphism `(M ⊗ N)|_U ≅ M|_U ⊗ N|_U`, natural in `M`. -/
def tensorRightRestrictIso (N : Y.Modules) :
    tensorRight N ⋙ restrictFunctor j ≅ restrictFunctor j ⋙ tensorRight (N.restrict j) :=
  NatIso.ofComponents (fun M ↦ (asIso (μ (restrictFunctor j) M N)).symm) fun φ ↦ by
    dsimp
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (μ_natural_left (restrictFunctor j) φ N).symm

@[simp]
lemma tensorRightRestrictIso_hom_app (N M : Y.Modules) :
    (tensorRightRestrictIso j N).hom.app M = inv (μ (restrictFunctor j) M N) := (rfl)

@[simp]
lemma tensorRightRestrictIso_inv_app (N M : Y.Modules) :
    (tensorRightRestrictIso j N).inv.app M = μ (restrictFunctor j) M N := (rfl)

/-- The restriction--pullback isomorphism identifies the oplax tensor comparison of pullback
with the inverse tensor map of restriction. -/
lemma restrictFunctorIsoPullback_inv_app_tensor (M N : Y.Modules) :
    (restrictFunctorIsoPullback j).inv.app (M ⊗ N) ≫
        inv (μ (restrictFunctor j) M N) =
      δ (pullback j) M N ≫
        ((restrictFunctorIsoPullback j).inv.app M ⊗ₘ
          (restrictFunctorIsoPullback j).inv.app N) := by
  let := (restrictAdjunction j).leftAdjointOplaxMonoidal
  let σ := (restrictFunctorIsoPullback j).inv
  have hσ : conjugateEquiv (restrictAdjunction j) (pullbackPushforwardAdjunction j) σ = 𝟙 _ := by
    simp [σ, restrictFunctorIsoPullback]
  have h := Adjunction.app_tensor_comp_δ_of_conjugateEquiv _ _ hσ M N
    (NatTrans.IsMonoidal.tensor _ _)
  have hd : δ (restrictFunctor j) M N = inv (μ (restrictFunctor j) M N) := by
    rw [Adjunction.leftAdjointOplaxMonoidal_δ]
    exact ((restrictAdjunction j).inv_μ_eq_homEquiv_symm
      (restrictAdjunction_counit_app_tensor j _ _)).symm
  rw [hd] at h
  exact h

/-- The restriction of a flat module along an open immersion is flat: tensoring with `M|_U` is the
exact functor `N ↦ (M ⊗ j_* N)|_U`. -/
instance preservesFiniteLimits_tensorLeft_restrict (M : Y.Modules)
    [PreservesFiniteLimits (tensorLeft M)] : PreservesFiniteLimits (tensorLeft (M.restrict j)) := by
  have : (pushforward j).IsRightAdjoint := (restrictAdjunction j).isRightAdjoint
  have : PreservesFiniteLimits (pullback j) :=
    preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback j)
  have : PreservesFiniteLimits (pushforward j ⋙ tensorLeft M ⋙ pullback j) := inferInstance
  exact preservesFiniteLimits_of_natIso (F := pushforward j ⋙ tensorLeft M ⋙ pullback j)
    (Functor.isoWhiskerLeft (pushforward j) (Functor.Monoidal.commTensorLeft (pullback j) M).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (pullbackPushforwardAdjunction j).counit) (tensorLeft _) ≪≫
      Functor.leftUnitor _ ≪≫
      (curriedTensor _).mapIso ((restrictFunctorIsoPullback j).app M).symm)

end OpenImmersion

end

end AlgebraicGeometry.Scheme.Modules
