/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Sections of the direct image of the structure sheaf

On an open of the target, the sections of the direct image of the structure sheaf are
the regular functions on the inverse image. Scalars act through the section ring map. If all
these ring maps are isomorphisms, the module-sheaf unit identifies the two structure sheaves
(`AlgebraicGeometry.Scheme.Hom.isIso_unitToPushforwardObjUnit_of_isIso_app`).

The map `𝒪_Y ⟶ f_* 𝒪_X` determines the unit `M ⟶ f_* f^* M` of the adjunction between pullback and
direct image, for every sheaf of modules `M` on `Y`: tensor it with `M` and apply the projection
morphism (`AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_unit_app_eq`).
-/

public section

open CategoryTheory MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

/-- Sections of the direct image of the structure sheaf over an open are regular functions
on the inverse image. -/
def pushforwardUnitSectionsLinearEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    Γ((pushforward f).obj (𝟙_ X.Modules), U) ≃ₗ[Γ(Y, U)] Γ(X, f ⁻¹ᵁ U) := by
  letI := (f.app U).hom.toAlgebra
  have h (r : Γ(Y, U)) (x : Γ(X, f ⁻¹ᵁ U)) : r • x = f.app U r * x :=
    Algebra.smul_def r x
  exact { AddEquiv.refl _ with
    map_smul' := fun r x ↦
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul f (𝟙_ X.Modules) r x).trans
        ((unit_smul_eq_mul X (f ⁻¹ᵁ U) (f.app U r) x).trans (h r x).symm) }

/-- The section comparison is the identity on the underlying additive group. -/
theorem pushforwardUnitSectionsLinearEquiv_toAddEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    (pushforwardUnitSectionsLinearEquiv f U).toAddEquiv = AddEquiv.refl Γ(X, f ⁻¹ᵁ U) :=
  (rfl)

/-- The forward comparison sends a direct-image section to the same regular function. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_apply (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ((pushforward f).obj (𝟙_ X.Modules), U)) :
    (pushforwardUnitSectionsLinearEquiv f U) s = s :=
  (rfl)

/-- The inverse comparison regards the same regular function as a direct-image section. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_symm_apply (f : X ⟶ Y) (U : Y.Opens)
    (x : Γ(X, f ⁻¹ᵁ U)) :
    (pushforwardUnitSectionsLinearEquiv f U).symm x = x :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism inducing isomorphisms on functions over every open of its target identifies the
structure sheaf of the target with the direct image of the structure sheaf of the source.
Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Modules/Pullback/FiniteLocallyFree.lean`. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso_app (hf : ∀ U, IsIso (f.app U)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
  have := hf U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (f.app U))

open Scheme.Modules in
/-- The unit `M ⟶ f_* f^* M` of the adjunction between pullback and direct image is the composite
of the map `M ≅ M ⊗ 𝒪_Y ⟶ M ⊗ f_* 𝒪_X` and the projection morphism
`M ⊗ f_* 𝒪_X ⟶ f_* (f^* M ⊗ 𝒪_X) ≅ f_* f^* M`, for every sheaf of modules `M` on `Y`. -/
theorem pullbackPushforwardAdjunction_unit_app_eq (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app M =
      (ρ_ M).inv ≫ M ◁ Functor.LaxMonoidal.ε (pushforward f) ≫
        f.tensorPushforwardHom M (𝟙_ X.Modules) ≫
          (pushforward f).map (ρ_ ((pullback f).obj M)).hom := by
  rw [Iso.eq_inv_comp, tensorPushforwardHom_def, Category.assoc, whisker_exchange_assoc]
  have h := rightUnitor_naturality ((pullbackPushforwardAdjunction f).unit.app M)
  simp only [Functor.comp_obj, Functor.id_obj] at h ⊢
  rw [← h, Functor.LaxMonoidal.right_unitality]

end AlgebraicGeometry.Scheme.Hom
