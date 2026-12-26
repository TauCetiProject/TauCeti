/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Resolved

/-!
# Derived principal décalage of unbounded module complexes

For a regular element `f`, localize normalized décalage on functorial K-flat
resolutions to obtain an endofunctor of the derived category. Any representative
on which `f` acts injectively termwise computes the functor. The comparison is
natural for all cochain maps between such representatives.

This uses the ordinary localization universal property, without requiring the
endofunctor to be triangulated.
-/

public section

noncomputable section

open CategoryTheory CochainComplex

universe w u

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {f : R} (hf : IsRegular f)

lemma resolvedPrincipalDecalage_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (resolvedPrincipalDecalage hf ⋙ Q) := by
  intro C D φ h
  have : QuasiIso φ := (HomologicalComplex.mem_quasiIso_iff _).mp h
  exact (isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_resolvedPrincipalDecalage_map hf φ)

/-- Derived principal décalage `Lη_f` on unbounded complexes of modules. -/
def principalDecalage : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift _ (resolvedPrincipalDecalage_inverts hf) Q

/-- The localization comparison on arbitrary complexes. -/
def principalDecalageResolutionIso :
    Q ⋙ principalDecalage hf ≅ resolvedPrincipalDecalage hf ⋙ Q :=
  Localization.fac _ (resolvedPrincipalDecalage_inverts hf) Q

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- A termwise regular representative computes derived décalage directly. -/
def principalDecalageQIso :
    (principalDecalage hf).obj (Q.obj C) ≅ Q.obj (C.principalDecalage f hC) :=
  (principalDecalageResolutionIso hf).app C ≪≫ asIso (Q.map (resolvedPrincipalDecalageπ hf hC))

@[reassoc]
lemma principalDecalageQIso_naturality (φ : C ⟶ D) :
    (principalDecalage hf).map (Q.map φ) ≫ (principalDecalageQIso hf hD).hom =
      (principalDecalageQIso hf hC).hom ≫ Q.map (principalDecalageMap hC hD φ) := by
  have h := (principalDecalageResolutionIso hf).hom.naturality φ
  simp only [Functor.comp_map] at h
  simp only [principalDecalageQIso, Iso.trans_hom, Iso.app_hom, asIso_hom, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    resolvedPrincipalDecalageπ_naturality]

omit [HasDerivedCategory (ModuleCat R)] in
private lemma oneRegular (C : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    IsSMulRegular (C.X n) (1 : R) := by
  intro x y h
  simpa using h

private def oneIso (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    C.principalDecalage (1 : R) (oneRegular C) ≅ C :=
  principalDecalageIsoOfCompEqSMul (oneRegular C) (fun _ ↦ Iso.refl _) (by simp)

omit [HasDerivedCategory (ModuleCat R)] in
private lemma oneIso_naturality (φ : C ⟶ D) :
    principalDecalageMap (oneRegular C) (oneRegular D) φ ≫ (oneIso D).hom =
      (oneIso C).hom ≫ φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ ?_
  unfold oneIso
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, principalDecalageIsoOfCompEqSMul_hom_f_apply,
    principalDecalageIsoOfCompEqSMul_hom_f_apply]
  exact principalDecalageMap_f_apply _ _ _ _ _

/-- Derived décalage for the unit ideal is naturally the identity. -/
def principalDecalageOneIso (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    principalDecalage (isRegular_one (R := R)) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (Q ⋙ principalDecalage isRegular_one) Q _ _
    (NatIso.ofComponents
      (fun K ↦ principalDecalageQIso isRegular_one (oneRegular K) ≪≫ Q.mapIso (oneIso K))
      (by
        intro K L φ
        simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
        rw [principalDecalageQIso_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
          oneIso_naturality]))

end DerivedCategory
