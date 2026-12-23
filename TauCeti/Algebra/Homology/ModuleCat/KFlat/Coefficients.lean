/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Extension
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Triangulated
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Coefficients
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Derived tensor and scalar extension of cyclic coefficients

For positive `n`, the derived self-tensor of ℤ/n over ℤ and the derived reduction of ℤ/n
along ℤ → ℤ/n each split as a copy of ℤ/n in degree zero and another in degree −1,
in `D(ℤ)` and `D(ℤ/n)` respectively. In both cases the image of the multiplication-by-`n`
triangle has zero first map, so its rotation splits.

For positive `n` and any small ℤ/n-module `M`, the shifted summand identifies maps from
this reduction to `M[1]` additively with `M`. By adjunction this computes maps from
ℤ/n to `M[1]` over ℤ. For the regular module this gives `Ext¹_ℤ(ℤ/n, ℤ/n) ≃+ ℤ/n`.
Termwise reduction of ℤ/n instead gives the free stalk, with no nonzero maps to `M[1]`.
For `n > 1`, derived reduction cannot be right adjoint to restriction.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory

universe w w'

open TauCeti

namespace Nat

variable (n : ℕ) [NeZero n] [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

local notation "kₙ" => ModuleCat.of (ZMod n) (ZMod n)
local notation "Mₙ" => ModuleCat.of ℤ (ZMod n)
local notation "Xₙ" => CategoryTheory.Functor.obj (singleFunctor (ModuleCat ℤ) 0) Mₙ
local notation "Yₙ" => CategoryTheory.Functor.obj (singleFunctor (ModuleCat (ZMod n)) 0) kₙ
local notation "πₙ" => algebraMap ℤ (ZMod n)

/-- For positive `n`, the derived self-tensor of ℤ/n over ℤ splits as two consecutive stalks. -/
theorem nonempty_iso_derivedTensor_zmod :
    Nonempty (((derivedTensor (ModuleCat ℤ)).obj Xₙ).obj Xₙ ≅ Xₙ ⊞ Xₙ⟦(1 : ℤ)⟧) :=
  -- The tensor unit of ModuleCat ℤ is ModuleCat.of ℤ ℤ by definition.
  ((derivedTensor (ModuleCat ℤ)).obj Xₙ).nonempty_iso_map_single_zmod_of_small n
    ((derivedTensorRightUnitor _).app Xₙ) (by simp)

private lemma homology_derivedTensor_zmod_biprod (i : ℤ) :
    Nonempty ((homologyFunctor _ i).obj (((derivedTensor (ModuleCat ℤ)).obj Xₙ).obj Xₙ) ≅
      (homologyFunctor _ i).obj Xₙ ⊞
        (homologyFunctor _ i).obj ((singleFunctor _ (-1)).obj Mₙ)) := by
  obtain ⟨e⟩ := nonempty_iso_derivedTensor_zmod n
  let H := homologyFunctor (ModuleCat.{0} ℤ) i
  have := preservesBinaryBiproducts_of_preservesBinaryProducts H
  exact ⟨H.mapIso (e ≪≫ biprod.mapIso (Iso.refl Xₙ)
    (((singleFunctors _).shiftIso 1 (-1) 0 rfl).app Mₙ)) ≪≫ H.mapBiprod _ _⟩

omit [NeZero n] in
/-- Degree zero of the derived self-tensor of ℤ/n is ℤ/n, including ℤ for `n = 0`. -/
theorem nonempty_iso_homology_zero_derivedTensor_zmod :
    Nonempty ((homologyFunctor _ 0).obj (((derivedTensor (ModuleCat ℤ)).obj Xₙ).obj Xₙ) ≅ Mₙ) := by
  by_cases hn : n = 0
  · subst n
    -- ZMod 0 is ℤ, and ModuleCat.of ℤ ℤ is the tensor unit by definition.
    exact ⟨(homologyFunctor _ 0).mapIso ((derivedTensorRightUnitor _).app
      ((singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ))) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app (ModuleCat.of ℤ ℤ)⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨e⟩ := homology_derivedTensor_zmod_biprod n 0
  exact ⟨e ≪≫
    (isoBiprodZero (isZero_of_isLE ((singleFunctor _ (-1)).obj Mₙ) (-1) 0 (by decide))).symm ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app Mₙ⟩

/-- Degree minus one of the derived self-tensor of ℤ/n is ℤ/n for positive `n`. -/
theorem nonempty_iso_homology_neg_one_derivedTensor_zmod :
    Nonempty ((homologyFunctor _ (-1)).obj (((derivedTensor (ModuleCat ℤ)).obj Xₙ).obj Xₙ) ≅
      Mₙ) := by
  obtain ⟨e⟩ := homology_derivedTensor_zmod_biprod n (-1)
  exact ⟨e ≪≫ (isoZeroBiprod (isZero_of_isGE Xₙ 0 (-1) (by decide))).symm ≪≫
    (singleFunctorCompHomologyFunctorIso _ (-1)).app Mₙ⟩

variable [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod n))]

/-- For positive `n`, derived reduction of ℤ/n along ℤ → ℤ/n splits in the target category. -/
theorem nonempty_iso_derivedExtendScalars_zmod :
    Nonempty ((derivedExtendScalars πₙ).obj Xₙ ≅ Yₙ ⊞ Yₙ⟦(1 : ℤ)⟧) :=
  (derivedExtendScalars πₙ).nonempty_iso_map_single_zmod_of_small n
    (RingHom.derivedExtendScalarsUnitIso πₙ) (by simp)

section

variable (M : ModuleCat.{0} (ZMod n))

local notation "Tₘ" => CategoryTheory.Functor.obj (singleFunctor (ModuleCat (ZMod n)) 0) M

-- Termwise reduction gives the free stalk, even for n = 0.
omit [NeZero n] [HasDerivedCategory (ModuleCat ℤ)] in
example : Subsingleton (Q.obj ((complexBaseChange πₙ).obj
    ((HomologicalComplex.single _ (.up ℤ) 0).obj Mₙ)) ⟶ Tₘ⟦(1 : ℤ)⟧) :=
  have := RingHom.full_restrictScalars πₙ ZMod.intCast_surjective
  (Iso.homCongr ((kₙ).complexBaseChangeSingleIso ℤ 0) (Iso.refl _)).subsingleton_congr.mpr
    (subsingleton_singleFunctor_shift_of_projective kₙ M 1 one_ne_zero)

/-- For positive `n`, maps over ℤ/n from the derived reduction of ℤ/n to `M[1]`
form an additive group isomorphic to `M`. -/
theorem nonempty_addEquiv_hom_derivedExtendScalars_zmod_shift :
    Nonempty (((derivedExtendScalars πₙ).obj Xₙ ⟶ Tₘ⟦(1 : ℤ)⟧) ≃+ M) := by
  obtain ⟨e⟩ := nonempty_iso_derivedExtendScalars_zmod n
  have := subsingleton_singleFunctor_shift_of_projective kₙ M 1 one_ne_zero
  let := uniqueOfSubsingleton (0 : Yₙ ⟶ Tₘ⟦(1 : ℤ)⟧)
  let r := (homBiprodLinearEquiv ℤ (Tₘ⟦(1 : ℤ)⟧) Yₙ (Yₙ⟦(1 : ℤ)⟧)).toAddEquiv.trans
    AddEquiv.uniqueProd
  let s := (shiftFunctor _ (1 : ℤ)).homLinearEquiv ℤ Yₙ Tₘ
  exact ⟨(Linear.homCongr ℤ e (Iso.refl _)).toAddEquiv.trans
    (r.trans (s.symm.toAddEquiv.trans (homSingleSelfEquiv (ZMod n) M 0)))⟩

omit [HasDerivedCategory (ModuleCat (ZMod n))] in
/-- For positive `n` and any ℤ/n-module `M`, maps over ℤ from ℤ/n to `M[1]`
form an additive group isomorphic to `M`. -/
theorem nonempty_addEquiv_hom_single_zmod_shift :
    Nonempty ((Xₙ ⟶ ((singleFunctor _ 0).obj (ModuleCat.of ℤ M))⟦(1 : ℤ)⟧) ≃+ M) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} (ZMod n))
  let U := ModuleCat.restrictScalars πₙ
  let i := (U.mapDerivedCategory.commShiftIso (1 : ℤ)).app Tₘ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (M.restrictScalarsMapDerivedCategorySingleIso ℤ 0)
  obtain ⟨v⟩ := nonempty_addEquiv_hom_derivedExtendScalars_zmod_shift n M
  exact ⟨(Linear.homCongr ℤ (Iso.refl _) i).symm.toAddEquiv.trans
    (((derivedExtendScalarsAdj πₙ).homAddEquiv _ _).symm.trans v)⟩

end

-- Compute Ext¹ for the regular module through derived adjunction.
omit [HasDerivedCategory (ModuleCat (ZMod n))] [HasDerivedCategory (ModuleCat ℤ)] in
example : Nonempty (Abelian.Ext.{0} Mₙ Mₙ 1 ≃+ ZMod n) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  obtain ⟨e⟩ := nonempty_addEquiv_hom_single_zmod_shift n kₙ
  exact ⟨Ext.homAddEquiv.trans e⟩

/-- For a nontrivial finite quotient of ℤ, derived reduction cannot be right
adjoint to restriction. -/
theorem isEmpty_restrictScalars_adj_derivedExtendScalars_zmod [Nontrivial (ZMod n)] :
    IsEmpty ((ModuleCat.restrictScalars πₙ).mapDerivedCategory ⊣ derivedExtendScalars πₙ) :=
  (πₙ).isEmpty_restrictScalars_adj_derivedExtendScalars_of_isSMulRegular (r := (n : ℤ))
    (IsSMulRegular.of_ne_zero (Int.natCast_ne_zero.mpr (NeZero.ne n))) (by simp)

end Nat
