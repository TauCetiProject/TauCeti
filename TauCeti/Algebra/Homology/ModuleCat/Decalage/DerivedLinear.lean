/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedCoproduct
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Linearity of derived principal décalage

Scalar endomorphisms can be checked on any termwise regular representative,
even though the free cellular replacement need not respect scalar multiples.
-/

public section

open CategoryTheory CochainComplex

universe w u

variable {R : Type u} [CommRing R] {f : R}

lemma CochainComplex.principalDecalageMap_smul {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)
    (r : R) (φ : C ⟶ D) :
    principalDecalageMap hC hD (r • φ) = r • principalDecalageMap hC hD φ := by
  ext n x
  rw [principalDecalageMap_f_apply, HomologicalComplex.smul_f_apply,
    HomologicalComplex.smul_f_apply]
  change r • φ.f n x.val = r • ((principalDecalageMap hC hD φ).f n x).val
  rw [principalDecalageMap_f_apply]

namespace DerivedCategory

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] (hf : IsRegular f)

private lemma map_smul_id_regular {C : CochainComplex (ModuleCat.{u} R) ℤ}
    (hC : ∀ n, IsSMulRegular (C.X n) f) (r : R) :
    (principalDecalage hf).map (r • 𝟙 (Q.obj C)) =
      r • 𝟙 ((principalDecalage hf).obj (Q.obj C)) := by
  rw [← cancel_mono (principalDecalageQIso hf hC).hom]
  have h := principalDecalageQIso_naturality hf hC hC (r • 𝟙 C)
  erw [principalDecalageMap_smul, principalDecalageMap_id, Q.map_smul,
    Q.map_smul, Q.map_id, Q.map_id] at h
  rw [h, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

instance : (principalDecalage hf).Linear R := by
  rw [Functor.linear_iff]
  intro X r
  let C := Q.objPreimage X
  have := quasiIso_moduleCellularResolutionπ C
  let e := asIso (Q.map ((moduleCellularResolutionπ R).app C)) ≪≫ Q.objObjPreimageIso X
  rw [← cancel_epi ((principalDecalage hf).map e.hom), ← Functor.map_comp,
    Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    Functor.map_comp, map_smul_id_regular hf (isSMulRegular_moduleCellularResolution_X hf C)]
  erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]

end DerivedCategory
