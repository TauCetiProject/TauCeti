/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Derived
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PrincipalComposition

/-!
# Composition of derived principal décalages

The cellular replacement is termwise regular for both parameters. The first
normalized décalage remains termwise regular for the second, so the comparison
with décalage by the product descends from a single common resolution.
-/

public section

noncomputable section

open CategoryTheory CochainComplex

universe w u

namespace DerivedCategory

variable {R : Type u} [CommRing R] {f g : R} (hf : IsRegular f) (hg : IsRegular g)

include hg in
private lemma regular_resolvedPrincipalDecalage (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) : IsSMulRegular (((resolvedPrincipalDecalage hf).obj K).X n) g :=
  IsSMulRegular.submodule (((moduleCellularResolution R).obj K).decalageSubmodule f n) g
    (isSMulRegular_moduleCellularResolution_X hg K n)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The product comparison computed using a common K-flat replacement. -/
def resolvedPrincipalDecalageCompIso :
    (resolvedPrincipalDecalage hf ⋙ Q) ⋙ principalDecalage hg ≅
      resolvedPrincipalDecalage (hf.mul hg) ⋙ Q :=
  NatIso.ofComponents (fun K ↦
    principalDecalageQIso hg (regular_resolvedPrincipalDecalage hf hg K) ≪≫
    Q.mapIso (((moduleCellularResolution R).obj K).principalDecalageMulIso f g
      (isSMulRegular_moduleCellularResolution_X hf K)
      (isSMulRegular_moduleCellularResolution_X hg K))) (by
    intro K L φ
    simp only [Functor.comp_map, Iso.trans_hom, Category.assoc]
    erw [Functor.mapIso_hom, Functor.mapIso_hom, principalDecalageQIso_naturality_assoc hg
      (regular_resolvedPrincipalDecalage hf hg K), ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    exact principalDecalageMulIso_hom_naturality f g
      (isSMulRegular_moduleCellularResolution_X hf K)
      (isSMulRegular_moduleCellularResolution_X hg K)
      (isSMulRegular_moduleCellularResolution_X hf L)
      (isSMulRegular_moduleCellularResolution_X hg L) ((moduleCellularResolution R).map φ))

/-- Derived décalage by `f` followed by décalage by `g` is naturally décalage by
`f * g` (BMS1, Lemma 6.11, principal case). -/
def principalDecalageMulIso :
    principalDecalage hf ⋙ principalDecalage hg ≅ principalDecalage (hf.mul hg) :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (Q ⋙ principalDecalage hf ⋙ principalDecalage hg) (Q ⋙ principalDecalage (hf.mul hg)) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (principalDecalageResolutionIso hf) _ ≪≫
      resolvedPrincipalDecalageCompIso hf hg ≪≫ (principalDecalageResolutionIso (hf.mul hg)).symm)

end DerivedCategory
