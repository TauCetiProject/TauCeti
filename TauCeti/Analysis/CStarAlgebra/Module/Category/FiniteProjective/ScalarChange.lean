/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.Analysis.CStarAlgebra.Module.Category.FiniteProjective.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Category.ScalarChange
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.ScalarExtension
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Forgetting the metric commutes with extension of scalars

Let `f : B → C` be a unital `⋆`-homomorphism of unital C⋆-algebras. Extension of scalars
`E ↦ E ⊗_B C` of right Hilbert C⋆-modules (`TauCeti.HilbertModuleCat.extendScalars f`) preserves
finitely generated modules, and on these it agrees with the algebraic extension of scalars,
naturally in `E` (`TauCeti.HilbertModuleCat.toFiniteProjectiveModulesCompExtendScalarsIso`). Hence
the isomorphism between the Grothendieck group of finitely generated right Hilbert modules and the
algebraic `K₀` is natural in the C⋆-algebra (`TauCeti.HilbertModuleCat.map_kZeroEquiv`).

For the restriction `C(X) → C(S)` to a closed subset, this compares restriction of Hermitian vector
bundles with extension of scalars of their modules of sections.

## Main declarations

* `TauCeti.HilbertModuleCat.extendScalarsFG f`: the functor `E ↦ E ⊗_B C` on finitely generated
  right Hilbert modules.
* `TauCeti.HilbertModuleCat.toFiniteProjectiveModulesCompExtendScalarsIso f`: forgetting the metric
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

/-- Extension of scalars preserves finitely generated Hilbert C⋆-modules. -/
theorem isFG_le_inverseImage_extendScalars :
    isFG.{v} B ≤ (isFG C).inverseImage (extendScalars f) := fun X hX ↦
  have := isFG_iff.1 hX
  isFG_iff.2 (InteriorTensorProduct.finite_leftAction (E := X) f)

/-- Extension of scalars `E ↦ E ⊗_B C` on finitely generated right Hilbert C⋆-modules, the
restriction of `TauCeti.HilbertModuleCat.extendScalars`. It is exposed for the same reason. -/
@[expose]
def extendScalarsFG : (isFG.{v} B).FullSubcategory ⥤ (isFG.{max v u₂} C).FullSubcategory :=
  -- The stated type of the proof lets instance search find the instances of `ObjectProperty.lift`.
  (isFG C).lift ((isFG B).ι ⋙ extendScalars f) fun X ↦
    show isFG C (((isFG B).ι ⋙ extendScalars f).obj X) from
      isFG_le_inverseImage_extendScalars f X.obj X.property

@[simp]
theorem extendScalarsFG_obj_obj (X : (isFG.{v} B).FullSubcategory) :
    ((extendScalarsFG f).obj X).obj = (extendScalars f).obj X.obj :=
  (rfl)

@[simp]
theorem extendScalarsFG_map_hom {X Y : (isFG.{v} B).FullSubcategory} (T : X ⟶ Y) :
    ((extendScalarsFG f).map T).hom = (extendScalars f).map T.hom :=
  (rfl)

instance : (extendScalarsFG.{v} f).Additive := by
  unfold extendScalarsFG
  infer_instance

instance : (extendScalarsFG.{v} f).Linear ℂ := by
  unfold extendScalarsFG
  infer_instance

instance : (extendScalarsFG.{v} f).PreservesDagger := by
  unfold extendScalarsFG
  infer_instance

end ExtendScalars

variable {B C : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →⋆ₐ[ℂ] C)

/-- **Forgetting the metric commutes with extension of scalars.** For a finitely generated right
Hilbert `B`-module `E`, the algebraic extension of scalars of the module underlying `E` is the
module underlying `E ⊗_B C`, naturally in `E`. -/
def toFiniteProjectiveModulesCompExtendScalarsIso :
    toFiniteProjectiveModules B ⋙
        (RingHom.op (f : B →+* C)).finiteProjectiveModulesExtendScalars ≅
      extendScalarsFG f ⋙ toFiniteProjectiveModules C :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      (InteriorTensorProduct.balancedExtensionEquiv X.obj f).toModuleIso)
    fun T ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| by
      have h := InteriorTensorProduct.balancedExtensionMap_comp_map f T.hom.hom
      rw [← InteriorTensorProduct.toLinearMap_balancedExtensionEquiv,
        ← InteriorTensorProduct.toLinearMap_balancedExtensionEquiv] at h
      -- The functors are exposed, so the underlying maps of the square are those of `h` by
      -- definition; their `simp` lemmas would leave identities in the form of `eqToHom`s.
      exact h

/-- The comparison on the object `X` is
`TauCeti.InteriorTensorProduct.balancedExtensionEquiv`. -/
@[simp]
theorem toFiniteProjectiveModulesCompExtendScalarsIso_hom_app_hom_hom
    (X : (isFG.{u} B).FullSubcategory) :
    ((toFiniteProjectiveModulesCompExtendScalarsIso f).hom.app X).hom.hom =
      (InteriorTensorProduct.balancedExtensionEquiv X.obj f).toLinearMap :=
  (rfl)

/-- The inverse comparison on the object `X` is the inverse of
`TauCeti.InteriorTensorProduct.balancedExtensionEquiv`. -/
@[simp]
theorem toFiniteProjectiveModulesCompExtendScalarsIso_inv_app_hom_hom
    (X : (isFG.{u} B).FullSubcategory) :
    ((toFiniteProjectiveModulesCompExtendScalarsIso f).inv.app X).hom.hom =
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
  simpa using SplitK0.of_congr.{u} ((toFiniteProjectiveModulesCompExtendScalarsIso f).app X)

end TauCeti.HilbertModuleCat
