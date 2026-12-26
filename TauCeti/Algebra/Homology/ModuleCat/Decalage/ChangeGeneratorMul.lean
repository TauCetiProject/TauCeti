/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.ChangeGenerator
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PrincipalComposition

/-!
# Change of generator and composition of décalage

The comparison of successive décalage with décalage by a product respects the transition
maps of both factors. This gives the compatibility on chart overlaps for BMS1, Lemma 6.11.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ}
  {f g f' g' : R} (hf : ∀ n, IsSMulRegular (C.X n) f) (hg : ∀ n, IsSMulRegular (C.X n) g)
  (hf' : ∀ n, IsSMulRegular (C.X n) f') (hg' : ∀ n, IsSMulRegular (C.X n) g')

/-- Changing the inner generator by `u` and the outer one by `w` before composing
agrees with changing the product generator by `u * w` after composing. -/
@[reassoc]
lemma principalDecalageMulIso_hom_changeGenerator (u w : Rˣ) (hu : f' * ↑u = f)
    (hw : g' * ↑w = g) :
    principalDecalageMap
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f n) g (hg n))
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f' n) g (hg n))
        (principalDecalageChangeGenerator hf hf' u hu) ≫
      principalDecalageChangeGenerator
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f' n) g (hg n))
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f' n) g' (hg' n)) w hw ≫
      (C.principalDecalageMulIso f' g' hf' hg').hom =
    (C.principalDecalageMulIso f g hf hg).hom ≫
      principalDecalageChangeGenerator (fun n ↦ (hf n).mul (hg n))
        (fun n ↦ (hf' n).mul (hg' n)) (u * w)
        (by rw [Units.val_mul, mul_mul_mul_comm, hu, hw]) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  simp (config := { index := false }) only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    principalDecalageMulIso_hom_f_apply, principalDecalageChangeGenerator_f_apply,
    principalDecalageMap_f_apply, Submodule.coe_smul, mul_zpow, Units.val_mul, mul_smul]
  exact smul_comm _ _ _

end CochainComplex
