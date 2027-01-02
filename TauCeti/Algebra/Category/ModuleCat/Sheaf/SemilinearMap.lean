/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.Ring.Presheaf.Coefficients

import Mathlib.Algebra.Category.Ring.Adjunctions
import TauCeti.Algebra.Category.Grp.IsSheafFor

/-!
# The sheaf of semilinear maps into a sheaf of rings

Let `B` be a sheaf of commutative rings on a site and let `c : L →+* B(T)` be a ring homomorphism to
the global sections of `B`, the sections over a terminal object `T`. Then `L` acts on every `B(U)`
through `CategoryTheory.Functor.coefficientHom`. For an `L`-module `M`, the `L`-linear maps
`M → B(U)` form a sheaf of `B`-modules. If `L` is commutative and `M` is the dual of a finite free
`L`-module `D`, this is the sheaf `B ⊗[L] D`, described without a choice of basis.

## Main definitions

* `TauCeti.SheafOfModules.semilinearMapSheaf`: the sheaf of `B`-modules `U ↦ Hom_L(M, B(U))`.
* `TauCeti.SheafOfModules.semilinearMapSheafSectionsEquiv`: its sections over `U` are the `L`-linear
  maps `M → B(U)`. By `semilinearMapSheafSectionsEquiv_map_apply` the restriction maps are those
  of `B`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe u v₁ u₁ w

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {B : Sheaf J CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T))
  (M : Type u) [AddCommMonoid M] [Module L M]

/-- The presheaf of `B`-modules `U ↦ Hom_L(M, B(U))`. -/
private def semilinearMapPresheaf : PresheafOfModules.{u} (ringCatSheaf B).obj where
  obj U := ModuleCat.of (B.obj.obj U) (M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of (B.obj.obj U) (M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U))
    (Y := (ModuleCat.restrictScalars ((ringCatSheaf B).obj.map f).hom).obj
      (ModuleCat.of (B.obj.obj V) (M →ₛₗ[B.obj.coefficientHom hT c V] B.obj.obj V)))
    { toFun g :=
        { toFun m := B.obj.map f (g m)
          map_add' := by simp
          map_smul' a m := by simp }
      map_add' g g' := LinearMap.ext fun m ↦ map_add (B.obj.map f).hom (g m) (g' m)
      map_smul' r g := LinearMap.ext fun m ↦ map_mul (B.obj.map f).hom r (g m) }
  -- the comparison maps of restrictions of scalars are the identity on elements, so both sides
  -- below are evaluated by the restriction maps of `B`, by definition
  map_id U := by
    ext g
    exact LinearMap.ext fun m ↦ congr($(B.obj.map_id U) (g m))
  map_comp f f' := by
    ext g
    exact LinearMap.ext fun m ↦ congr($(B.obj.map_comp f f') (g m))

private theorem isSheaf_semilinearMapPresheaf :
    Presheaf.IsSheaf J (semilinearMapPresheaf hT c M).presheaf := by
  have hB := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget CommRingCat.{u}) B.property)
  -- it suffices to glue elements of the sections
  refine fun E U S hS ↦ (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff _ _).mp ?_ (op E)
  intro x hx
  -- the sections and restriction maps of the presheaf are, by definition, semilinear maps to the
  -- sections of `B` and composition with the restriction maps of `B`
  let x' (V : C) (f : V ⟶ U) (hf : S f) :
      M →ₛₗ[B.obj.coefficientHom hT c (op V)] B.obj.obj (op V) :=
    x f hf
  have hcomp (m : M) : Presieve.FamilyOfElements.Compatible
      (P := B.obj ⋙ CategoryTheory.forget CommRingCat.{u})
      (fun V f hf ↦ x' V f hf m : Presieve.FamilyOfElements _ S.arrows) :=
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ h ↦ LinearMap.congr_fun (hx g₁ g₂ h₁ h₂ h) m
  have hsep {a b : B.obj.obj (op U)}
      (hab : ∀ ⦃V⦄ (f : V ⟶ U), S f → B.obj.map f.op a = B.obj.map f.op b) : a = b :=
    (hB S hS).isSeparatedFor.ext hab
  -- glue the values at each `m`; the result is semilinear since `B` is separated
  choose g hg _ using fun m ↦ hB S hS _ (hcomp m)
  have hg' (m : M) ⦃V⦄ (f : V ⟶ U) (hf : S f) : B.obj.map f.op (g m) = x' V f hf m := hg m f hf
  refine ⟨({ toFun := g
             map_add' m m' := hsep fun V f hf ↦ by
               rw [map_add, hg' _ f hf, hg' _ f hf, hg' _ f hf, map_add]
             map_smul' a m := hsep fun V f hf ↦ by
               rw [smul_eq_mul, map_mul, hg' _ f hf, hg' _ f hf, Functor.map_coefficientHom,
                 LinearMap.map_smulₛₗ, smul_eq_mul] } :
      M →ₛₗ[B.obj.coefficientHom hT c (op U)] B.obj.obj (op U)),
    fun V f hf ↦ LinearMap.ext fun m ↦ hg' m f hf, fun y hy ↦ ?_⟩
  refine LinearMap.ext fun m ↦ hsep fun V f hf ↦ ?_
  exact (LinearMap.congr_fun (hy f hf) m).trans (hg' m f hf).symm

/-- The sheaf of `B`-modules whose sections over `U` are the `L`-linear maps from `M` to `B(U)`,
where `L` acts on `B(U)` through `CategoryTheory.Functor.coefficientHom`. -/
def semilinearMapSheaf : _root_.SheafOfModules.{u} (ringCatSheaf B) :=
  ⟨semilinearMapPresheaf hT c M, isSheaf_semilinearMapPresheaf hT c M⟩

/-- **The sections of `semilinearMapSheaf`** over `U` are the `L`-linear maps from `M` to `B(U)`. -/
def semilinearMapSheafSectionsEquiv (U : Cᵒᵖ) :
    (semilinearMapSheaf hT c M).val.obj U ≃ₗ[B.obj.obj U]
      (M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U) :=
  .refl _ (M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U)

/-- The restriction maps of `semilinearMapSheaf` are those of `B`. -/
theorem semilinearMapSheafSectionsEquiv_map_apply {U V : Cᵒᵖ} (f : U ⟶ V)
    (g : (semilinearMapSheaf hT c M).val.obj U) (m : M) :
    semilinearMapSheafSectionsEquiv hT c M V ((semilinearMapSheaf hT c M).val.map f g) m =
      B.obj.map f (semilinearMapSheafSectionsEquiv hT c M U g m) :=
  (rfl)

end SheafOfModules

end

end TauCeti
