/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.Algebra.Category.ModuleCat.Limits.Forget
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf

/-!
# The constant étale sheaf of modules is the sheaf of locally constant functions

For a scheme `S`, a ring `Λ` and a `Λ`-module `N`, the locally constant functions `U → N` on the
étale `S`-schemes `U` form a sheaf of `Λ`-modules
(`AlgebraicGeometry.Scheme.etaleLocallyConstantModuleSheaf S Λ N`), with the pointwise module
structure. It is the constant étale sheaf of `Λ`-modules with value `N`
(`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantModuleSheaf`). This is the version
for modules of the corresponding statement for sheaves of sets in
`TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf`, from which it is deduced.

## Main declarations

* `AlgebraicGeometry.Scheme.etaleLocallyConstantModuleSheaf S Λ N`: the étale sheaf of
  `Λ`-modules `U ↦ LocallyConstant U N`.
* `AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ N`: the constant
  étale sheaf of `Λ`-modules with value `N` is `etaleLocallyConstantModuleSheaf S Λ N`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.0, for constant and locally
  constant étale sheaves.
-/

public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (Λ : Type u) [Ring Λ] (N : Type u) [AddCommGroup N] [Module Λ N]

/-- The presheaf of `Λ`-modules on the small étale site of `S` of locally constant functions with
values in the `Λ`-module `N`, `U ↦ LocallyConstant U N` with the pointwise module structure.
Restriction is composition with the underlying continuous map. The body is exposed so that its
sections are locally constant functions by definition. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantModulePresheaf : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj U := ModuleCat.of Λ (LocallyConstant U.unop.left N)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ Λ f.unop.left.base.hom)

/-- **Locally constant functions with values in a module form an étale sheaf of modules.** -/
theorem isSheaf_etaleLocallyConstantModulePresheaf :
    Presheaf.IsSheaf (smallEtaleTopology S) (etaleLocallyConstantModulePresheaf S Λ N) :=
  -- The underlying presheaf of sets is `(etaleLocallyConstantPresheaf S).obj N` by definition.
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget (ModuleCat.{u} Λ))
    (isSheaf_etaleLocallyConstantPresheaf S N)

/-- The étale sheaf of `Λ`-modules of locally constant functions with values in the `Λ`-module `N`,
`U ↦ LocallyConstant U N`. It is the constant étale sheaf with value `N`, by
`constantSheafIsoEtaleLocallyConstantModuleSheaf`. The body is exposed so that its sections are
locally constant functions by definition. -/
@[expose, implicit_reducible]
def etaleLocallyConstantModuleSheaf : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) :=
  ⟨etaleLocallyConstantModulePresheaf S Λ N, isSheaf_etaleLocallyConstantModulePresheaf S Λ N⟩

/-- The sections of `etaleLocallyConstantModuleSheaf S Λ N` over `U` are the locally constant
functions `U → N`. -/
@[simp]
theorem etaleLocallyConstantModuleSheaf_obj_obj (U : S.Etaleᵒᵖ) :
    (etaleLocallyConstantModuleSheaf S Λ N).obj.obj U =
      ModuleCat.of Λ (LocallyConstant U.unop.left N) :=
  (rfl)

/-- Restriction in `etaleLocallyConstantModuleSheaf S Λ N` is composition with the underlying
continuous map. -/
@[simp]
theorem etaleLocallyConstantModuleSheaf_obj_map_apply {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (s : LocallyConstant U.unop.left N) :
    (etaleLocallyConstantModuleSheaf S Λ N).obj.map f s = s.comap f.unop.left.base.hom :=
  (rfl)

/-- The map from the constant presheaf with value `N` to the locally constant functions, sending
`n` to the constant function `n`. -/
private def constToEtaleLocallyConstantModulePresheaf :
    (Functor.const S.Etaleᵒᵖ).obj (ModuleCat.of Λ N) ⟶
      (etaleLocallyConstantModuleSheaf S Λ N).obj where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ Λ)

/-- Forgetting the module structure gives the map of constant functions for sets. The type
ascription identifies the composites of the presheaves of modules with the forgetful functor with
the presheaves of sets, to which they are equal by definition. -/
private lemma whiskerRight_constToEtaleLocallyConstantModulePresheaf :
    (Functor.whiskerRight (constToEtaleLocallyConstantModulePresheaf S Λ N)
        (CategoryTheory.forget (ModuleCat.{u} Λ)) :
      (Functor.const S.Etaleᵒᵖ).obj N ⟶ (etaleLocallyConstantPresheaf S).obj N) =
      (constToEtaleLocallyConstantPresheaf S).app N := by
  ext U n
  exact congr($(constToEtaleLocallyConstantPresheaf_app_app S N U) n).symm

private instance : Presheaf.IsLocallyInjective (smallEtaleTopology S)
    (constToEtaleLocallyConstantModulePresheaf S Λ N) := by
  have h : Presheaf.IsLocallyInjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app N) := inferInstance
  rw [← whiskerRight_constToEtaleLocallyConstantModulePresheaf S Λ N] at h
  exact (Presheaf.isLocallyInjective_forget_iff _ _).mp h

private instance : Presheaf.IsLocallySurjective (smallEtaleTopology S)
    (constToEtaleLocallyConstantModulePresheaf S Λ N) := by
  have h : Presheaf.IsLocallySurjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app N) := inferInstance
  rw [← whiskerRight_constToEtaleLocallyConstantModulePresheaf S Λ N] at h
  exact (Presheaf.isLocallySurjective_iff_whisker_forget _ _).mpr h

/-- **The constant étale sheaf of modules is the sheaf of locally constant functions**: the constant
sheaf of `Λ`-modules with value `N` on the small étale site of `S` is `U ↦ LocallyConstant U N`. -/
noncomputable def constantSheafIsoEtaleLocallyConstantModuleSheaf :
    (constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ N) ≅
      etaleLocallyConstantModuleSheaf S Λ N :=
  letI f : (constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ N) ⟶
      etaleLocallyConstantModuleSheaf S Λ N :=
    ObjectProperty.homMk (sheafifyLift (smallEtaleTopology S)
      (constToEtaleLocallyConstantModulePresheaf S Λ N)
      (isSheaf_etaleLocallyConstantModulePresheaf S Λ N))
  have : IsIso f := isIso_homMk_sheafifyLift (F := etaleLocallyConstantModuleSheaf S Λ N) _
    (constToEtaleLocallyConstantModulePresheaf S Λ N)
  asIso f

/-- The comparison isomorphism sends the class of `n` in the constant sheaf to the constant
function `n`. Not a `simp` lemma: `simp` first unfolds the sections of the constant presheaf. -/
theorem constantSheafIsoEtaleLocallyConstantModuleSheaf_hom_hom_app_toSheafify (U : S.Etaleᵒᵖ)
    (n : N) :
    (constantSheafIsoEtaleLocallyConstantModuleSheaf S Λ N).hom.hom.app U
        ((toSheafify (smallEtaleTopology S)
          ((Functor.const S.Etaleᵒᵖ).obj (ModuleCat.of Λ N))).app U n) =
      LocallyConstant.const U.unop.left n :=
  congr($(toSheafify_sheafifyLift (smallEtaleTopology S)
    (constToEtaleLocallyConstantModulePresheaf S Λ N)
    (isSheaf_etaleLocallyConstantModulePresheaf S Λ N)).app U n)

end AlgebraicGeometry.Scheme
