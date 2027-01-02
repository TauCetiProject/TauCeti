/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Detecting quasi-isomorphisms by principal décalage

When multiplication by the parameter is injective on both cohomology modules in a
given degree, décalage reflects quasi-isomorphisms in that degree. In particular,
on maps between single-term complexes of torsion-free modules, it detects precisely
the isomorphisms of the underlying modules.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {f : R} {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

lemma isIso_homologyToPrincipalDecalage (n : ℤ) (h : IsSMulRegular (C.homology n) f) :
    IsIso (C.homologyToPrincipalDecalage f hC n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ h ?_,
    C.homologyToPrincipalDecalage_surjective hC n⟩
  change f • x = f • (0 : C.homology n)
  rw [smul_zero, ← homologyToPrincipalDecalage_apply_eq_zero_iff hC]
  exact hx

lemma quasiIsoAt_principalDecalageMap_iff (φ : C ⟶ D) (n : ℤ)
    (h : IsSMulRegular (C.homology n) f) (h' : IsSMulRegular (D.homology n) f) :
    QuasiIsoAt (principalDecalageMap hC hD φ) n ↔ QuasiIsoAt φ n := by
  have := isIso_homologyToPrincipalDecalage hC n h
  have := isIso_homologyToPrincipalDecalage hD n h'
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap,
    ← isIso_comp_left_iff (C.homologyToPrincipalDecalage f hC n),
    ← homologyMap_comp_homologyToPrincipalDecalage, isIso_comp_right_iff]

variable {A B : ModuleCat.{v} R} (j : ℤ) (hA : IsSMulRegular A f) (hB : IsSMulRegular B f)

include hA in
lemma isSMulRegular_single_X (n : ℤ) :
    IsSMulRegular (((single (ModuleCat R) (ComplexShape.up ℤ) j).obj A).X n) f := by
  by_cases h : n = j
  · subst n
    let e := (singleObjXSelf (ComplexShape.up ℤ) j A).toLinearEquiv
    exact IsSMulRegular.of_injective e.toLinearMap e.injective hA
  · have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) j A n h)
    exact fun _ _ _ ↦ Subsingleton.elim _ _

lemma quasiIsoAt_principalDecalageMap_single_iff (φ : A ⟶ B) :
    QuasiIsoAt (principalDecalageMap (isSMulRegular_single_X j hA)
      (isSMulRegular_single_X j hB) ((single (ModuleCat R) (ComplexShape.up ℤ) j).map φ)) j ↔
      IsIso φ := by
  let e (X : ModuleCat.{v} R) := (singleObjHomologySelfIso (ComplexShape.up ℤ) j X).toLinearEquiv
  rw [quasiIsoAt_principalDecalageMap_iff _ _ _ _
    (IsSMulRegular.of_injective (e A).toLinearMap (e A).injective hA)
    (IsSMulRegular.of_injective (e B).toLinearMap (e B).injective hB),
    quasiIsoAt_iff_isIso_homologyMap,
    ← isIso_comp_left_iff (singleObjHomologySelfIso (ComplexShape.up ℤ) j A).hom φ,
    ← singleObjHomologySelfIso_hom_naturality, isIso_comp_right_iff]

end CochainComplex
