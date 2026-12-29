/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.Analysis.CStarAlgebra.Module.Category.FiniteProjective.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.ScalarExtension

/-!
# Forgetting the metric commutes with extension of scalars

A unital `⋆`-homomorphism `f : B → C` of unital C⋆-algebras induces a functor `E ↦ E ⊗_B C` from
right Hilbert `B`-modules to right Hilbert `C`-modules
(`TauCeti.HilbertModuleCat.extendScalars f`), the interior tensor product for the action of `B` on
`C` by left multiplication through `f`. It preserves finitely generated modules, and on these it
agrees with the algebraic extension of scalars, naturally in `E`
(`TauCeti.HilbertModuleCat.extendScalarsCompToFiniteProjectiveModulesIso`). Hence the isomorphism
between the Grothendieck group of finitely generated right Hilbert modules and the algebraic `K₀` is
natural in the C⋆-algebra (`TauCeti.HilbertModuleCat.map_kZeroEquiv`).

For the restriction `C(X) → C(S)` to a closed subset, this compares restriction of Hermitian vector
bundles with extension of scalars of their modules of sections.

## Main declarations

* `TauCeti.HilbertModuleCat.extendScalars f`: the functor `E ↦ E ⊗_B C` on right Hilbert modules.
* `TauCeti.HilbertModuleCat.extendScalarsFG f`: its restriction to finitely generated modules.
* `TauCeti.HilbertModuleCat.extendScalarsCompToFiniteProjectiveModulesIso f`: forgetting the metric
  commutes with extension of scalars.
* `TauCeti.HilbertModuleCat.map_kZeroEquiv`: naturality of
  `TauCeti.HilbertModuleCat.kZeroEquiv`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.8, for
  extension of scalars on `K₀`.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe v u u₁ u₂

namespace TauCeti.HilbertModuleCat

section ExtendScalars

variable {B : Type u₁} {C : Type u₂} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →⋆ₐ[ℂ] C)

/-- Extension of scalars `E ↦ E ⊗_B C` of right Hilbert C⋆-modules along a unital
`⋆`-homomorphism `f : B → C`: the interior tensor product for the action of `B` on `C` by left
multiplication through `f`. It is exposed so that the morphisms of its values are adjointable
operators between interior tensor products by definition. -/
@[expose]
def extendScalars : HilbertModuleCat.{v} Bᵐᵒᵖ ⥤ HilbertModuleCat.{max v u₂} Cᵐᵒᵖ where
  obj X := of Cᵐᵒᵖ (InteriorTensorProduct X f.leftAction)
  map T := ofHom (InteriorTensorProduct.rTensor f.leftAction T.hom)
  map_id _ := hom_ext InteriorTensorProduct.rTensor_one
  map_comp S T := hom_ext (InteriorTensorProduct.rTensor_comp T.hom S.hom)

@[simp]
theorem extendScalars_obj (X : HilbertModuleCat.{v} Bᵐᵒᵖ) :
    (extendScalars f).obj X = of Cᵐᵒᵖ (InteriorTensorProduct X f.leftAction) :=
  (rfl)

@[simp]
theorem extendScalars_map_hom {X Y : HilbertModuleCat.{v} Bᵐᵒᵖ} (T : X ⟶ Y) :
    ((extendScalars f).map T).hom = InteriorTensorProduct.rTensor f.leftAction T.hom :=
  (rfl)

instance : (extendScalars.{v} f).Additive where
  map_add {_ _ S T} := hom_ext (InteriorTensorProduct.rTensor_add S.hom T.hom)

/-- Extension of scalars preserves finitely generated Hilbert C⋆-modules. -/
theorem isFG_le_inverseImage_extendScalars :
    isFG.{v} B ≤ (isFG C).inverseImage (extendScalars f) := fun X hX ↦
  have := isFG_iff.1 hX
  isFG_iff.2 (InteriorTensorProduct.finite_leftAction (E := X) f)

/-- Extension of scalars `E ↦ E ⊗_B C` on finitely generated right Hilbert C⋆-modules, the
restriction of `TauCeti.HilbertModuleCat.extendScalars`. It is exposed for the same reason. -/
@[expose]
def extendScalarsFG : (isFG.{v} B).FullSubcategory ⥤ (isFG.{max v u₂} C).FullSubcategory :=
  (isFG C).lift ((isFG B).ι ⋙ extendScalars f)
    fun X ↦ isFG_le_inverseImage_extendScalars f X.obj X.property

@[simp]
theorem extendScalarsFG_obj_obj (X : (isFG.{v} B).FullSubcategory) :
    ((extendScalarsFG f).obj X).obj = (extendScalars f).obj X.obj :=
  (rfl)

@[simp]
theorem extendScalarsFG_map_hom {X Y : (isFG.{v} B).FullSubcategory} (T : X ⟶ Y) :
    ((extendScalarsFG f).map T).hom = (extendScalars f).map T.hom :=
  (rfl)

instance : (extendScalarsFG.{v} f).Additive where
  map_add := ObjectProperty.hom_ext _ (extendScalars f).map_add

end ExtendScalars

variable {B C : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →⋆ₐ[ℂ] C)

/-- **Forgetting the metric commutes with extension of scalars.** For a finitely generated right
Hilbert `B`-module `E`, the algebraic extension of scalars of the module underlying `E` is the
module underlying `E ⊗_B C`, naturally in `E`. -/
def extendScalarsCompToFiniteProjectiveModulesIso :
    toFiniteProjectiveModules B ⋙
        (RingHom.op (f : B →+* C)).finiteProjectiveModulesExtendScalars ≅
      extendScalarsFG f ⋙ toFiniteProjectiveModules C :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      (InteriorTensorProduct.balancedExtensionEquiv X.obj f).toModuleIso)
    fun T ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
      InteriorTensorProduct.balancedExtensionEquiv_comp_map f T.hom.hom

/-- The comparison on the object `X` is
`TauCeti.InteriorTensorProduct.balancedExtensionEquiv`. -/
@[simp]
theorem extendScalarsCompToFiniteProjectiveModulesIso_hom_app_hom_hom
    (X : (isFG.{u} B).FullSubcategory) :
    ((extendScalarsCompToFiniteProjectiveModulesIso f).hom.app X).hom.hom =
      (InteriorTensorProduct.balancedExtensionEquiv X.obj f).toLinearMap :=
  (rfl)

/-- The inverse comparison on the object `X` is the inverse of
`TauCeti.InteriorTensorProduct.balancedExtensionEquiv`. -/
@[simp]
theorem extendScalarsCompToFiniteProjectiveModulesIso_inv_app_hom_hom
    (X : (isFG.{u} B).FullSubcategory) :
    ((extendScalarsCompToFiniteProjectiveModulesIso f).inv.app X).hom.hom =
      (InteriorTensorProduct.balancedExtensionEquiv X.obj f).symm.toLinearMap :=
  (rfl)

/-- **Naturality of the comparison of `K₀`.** The isomorphism from the Grothendieck group of
finitely generated right Hilbert modules to the algebraic `K₀` takes extension of scalars of Hilbert
C⋆-modules to the map of `K₀` induced by the ring homomorphism. -/
theorem map_kZeroEquiv (x : SplitK0.{u} (isFG.{u} B).FullSubcategory) :
    KZero.map (f : B →+* C) (kZeroEquiv B x) =
      kZeroEquiv C (SplitK0.map.{u, u} (extendScalarsFG f) x) := by
  suffices h : (KZero.map (f : B →+* C)).comp (kZeroEquiv B).toAddMonoidHom =
      (kZeroEquiv C).toAddMonoidHom.comp (SplitK0.map.{u, u} (extendScalarsFG f)) from
    DFunLike.congr_fun h x
  refine SplitK0.hom_ext fun X ↦ ?_
  simpa using SplitK0.of_congr.{u} ((extendScalarsCompToFiniteProjectiveModulesIso f).app X)

end TauCeti.HilbertModuleCat
