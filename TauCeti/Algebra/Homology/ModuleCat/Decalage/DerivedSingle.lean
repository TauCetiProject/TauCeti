/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedHomology
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Vanishing and single-degree calculations for derived décalage

Derived principal décalage vanishes exactly when the cohomology modules are killed
by the parameter. It preserves both bounds for the standard t-structure. On modules
placed in any one degree it is naturally quotient by the submodule killed by the parameter.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w u

variable {R : Type u} [CommRing R] {f : R}

lemma ModuleCat.isZero_quotientTorsionBy_iff (X : ModuleCat.{u} R) :
    IsZero ((ModuleCat.quotientTorsionBy f).obj X) ↔ ∀ x : X, f • x = 0 := by
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (X ⧸ Submodule.torsionBy R X f) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  simp [le_iff_mem_imp_mem, Submodule.mem_torsionBy_iff]

namespace DerivedCategory

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (hf : IsRegular f) (X : DerivedCategory (ModuleCat.{u} R))

lemma isZero_homology_principalDecalage_iff (n : ℤ) :
    IsZero ((homologyFunctor _ n).obj ((principalDecalage hf).obj X)) ↔
      ∀ x : (homologyFunctor (ModuleCat.{u} R) n).obj X, f • x = 0 :=
  ((principalDecalageHomologyIso hf n).app X).isZero_iff.symm.trans
    (ModuleCat.isZero_quotientTorsionBy_iff _)

lemma isZero_principalDecalage_iff :
    IsZero ((principalDecalage hf).obj X) ↔
      ∀ n : ℤ, ∀ x : (homologyFunctor (ModuleCat.{u} R) n).obj X, f • x = 0 := by
  rw [isZero_iff_forall_isZero_homologyFunctor_obj]
  exact forall_congr' (isZero_homology_principalDecalage_iff hf X)

lemma isZero_homology_principalDecalage (n : ℤ)
    (h : IsZero ((homologyFunctor _ n).obj X)) :
    IsZero ((homologyFunctor _ n).obj ((principalDecalage hf).obj X)) := by
  have := ModuleCat.subsingleton_of_isZero h
  exact (isZero_homology_principalDecalage_iff hf X n).mpr fun _ ↦ Subsingleton.elim _ _

instance isGE_principalDecalage (q : ℤ) [h : X.IsGE q] :
    ((principalDecalage hf).obj X).IsGE q :=
  (isGE_iff _ _).mpr fun n hn ↦ isZero_homology_principalDecalage hf X n
    ((isGE_iff _ _).mp h n hn)

instance isLE_principalDecalage (q : ℤ) [h : X.IsLE q] :
    ((principalDecalage hf).obj X).IsLE q :=
  (isLE_iff _ _).mpr fun n hn ↦ isZero_homology_principalDecalage hf X n
    ((isLE_iff _ _).mp h n hn)

/-- Derived principal décalage on modules placed in degree `q`. -/
def singleFunctorCompPrincipalDecalageIso (q : ℤ) :
    singleFunctor (ModuleCat.{u} R) q ⋙ principalDecalage hf ≅
      ModuleCat.quotientTorsionBy f ⋙ singleFunctor _ q :=
  let S := singleFunctor (ModuleCat.{u} R) q
  let E := principalDecalage hf
  let H := homologyFunctor (ModuleCat.{u} R) q
  let e : S ⋙ E ⋙ H ≅ ModuleCat.quotientTorsionBy f :=
    Functor.isoWhiskerLeft S (principalDecalageHomologyIso hf q).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso _ q) _ ≪≫ Functor.leftUnitor _
  have e' : S ⋙ E ≅ (S ⋙ E ⋙ H) ⋙ S :=
    NatIso.ofComponents (fun A ↦ isoSingleFunctorHomology (E.obj (S.obj A)) q)
      (fun φ ↦ isoSingleFunctorHomology_hom_naturality (q := q) (E.map (S.map φ)))
  e' ≪≫ Functor.isoWhiskerRight e S

end DerivedCategory
