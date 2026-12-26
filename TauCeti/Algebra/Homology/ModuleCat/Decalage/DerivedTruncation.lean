/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedSingle

/-!
# Good truncations and derived principal décalage

The canonical maps from the universal properties of truncations are isomorphisms.
On the retained degrees this follows from the natural quotient formula.
-/

public section

noncomputable section

open CategoryTheory Limits Triangulated

universe w u

namespace DerivedCategory

open TStructure

variable {R : Type u} [CommRing R] {f : R} [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (hf : IsRegular f)

lemma isIso_homology_map_principalDecalage {X Y : DerivedCategory (ModuleCat.{u} R)}
    (φ : X ⟶ Y) (q : ℤ) [IsIso ((homologyFunctor _ q).map φ)] :
    IsIso ((homologyFunctor _ q).map ((principalDecalage hf).map φ)) :=
  (NatIso.isIso_map_iff (principalDecalageHomologyIso hf q) φ).mp
    (inferInstanceAs (IsIso ((ModuleCat.quotientTorsionBy f).map ((homologyFunctor _ q).map φ))))

variable (n : ℤ) (X : DerivedCategory (ModuleCat.{u} R))

/-- The canonical comparison in degrees strictly below `n`. -/
def principalDecalageTruncLT :
    t.truncLT n ⋙ principalDecalage hf ⟶ principalDecalage hf ⋙ t.truncLT n where
  app X := t.liftTruncLT ((principalDecalage hf).map ((t.truncLTι n).app X))
    (n - 1) n (sub_add_cancel ..)
  naturality X Y φ := by
    dsimp only [Functor.comp_map, Functor.comp_obj]
    apply t.to_truncLT_obj_ext
    rw [Category.assoc, Category.assoc, NatTrans.naturality, Functor.id_map]
    erw [t.liftTruncLT_ι, t.liftTruncLT_ι_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality, Functor.id_map]

@[reassoc (attr := simp)]
lemma principalDecalageTruncLT_ι :
    (principalDecalageTruncLT hf n).app X ≫ (t.truncLTι n).app ((principalDecalage hf).obj X) =
      (principalDecalage hf).map ((t.truncLTι n).app X) :=
  t.liftTruncLT_ι ((principalDecalage hf).map ((t.truncLTι n).app X)) (n - 1) n (sub_add_cancel ..)

instance : IsIso ((principalDecalageTruncLT hf n).app X) := by
  rw [isIso_iff]
  intro q
  by_cases h : q < n
  · have := isIso_homologyFunctor_map_truncLTι_app X h
    have := isIso_homologyFunctor_map_truncLTι_app ((principalDecalage hf).obj X) h
    have : IsIso ((homologyFunctor _ q).map ((principalDecalageTruncLT hf n).app X) ≫
        (homologyFunctor _ q).map ((t.truncLTι n).app ((principalDecalage hf).obj X))) := by
      rw [← Functor.map_comp, principalDecalageTruncLT_ι]
      exact isIso_homology_map_principalDecalage hf _ q
    exact IsIso.of_isIso_comp_right _
      ((homologyFunctor _ q).map ((t.truncLTι n).app ((principalDecalage hf).obj X)))
  · dsimp only [Functor.comp_obj]
    exact (isZero_of_isLE _ (n - 1) q (by lia)).isIso (isZero_of_isLE _ (n - 1) q (by lia)) _

/-- Derived décalage commutes with truncation strictly below `n`. -/
def principalDecalageTruncLTIso :
    t.truncLT n ⋙ principalDecalage hf ≅ principalDecalage hf ⋙ t.truncLT n :=
  NatIso.ofComponents (fun X ↦ asIso ((principalDecalageTruncLT hf n).app X))
    (fun φ ↦ (principalDecalageTruncLT hf n).naturality φ)

/-- The canonical comparison in degrees at least `n`. -/
def principalDecalageTruncGE :
    principalDecalage hf ⋙ t.truncGE n ⟶ t.truncGE n ⋙ principalDecalage hf where
  app X := t.descTruncGE ((principalDecalage hf).map ((t.truncGEπ n).app X)) n
  naturality X Y φ := by
    dsimp only [Functor.comp_map, Functor.comp_obj]
    apply t.from_truncGE_obj_ext
    rw [← Category.assoc, ← Category.assoc, ← NatTrans.naturality, Functor.id_map,
      Category.assoc]
    erw [t.π_descTruncGE, t.π_descTruncGE]
    rw [← Functor.map_comp, ← Functor.map_comp, ← NatTrans.naturality, Functor.id_map]

@[reassoc (attr := simp)]
lemma π_principalDecalageTruncGE :
    (t.truncGEπ n).app ((principalDecalage hf).obj X) ≫ (principalDecalageTruncGE hf n).app X =
      (principalDecalage hf).map ((t.truncGEπ n).app X) :=
  t.π_descTruncGE ((principalDecalage hf).map ((t.truncGEπ n).app X)) n

instance : IsIso ((principalDecalageTruncGE hf n).app X) := by
  rw [isIso_iff]
  intro q
  by_cases h : n ≤ q
  · have := isIso_homologyFunctor_map_truncGEπ_app X h
    have := isIso_homologyFunctor_map_truncGEπ_app ((principalDecalage hf).obj X) h
    have : IsIso ((homologyFunctor _ q).map ((t.truncGEπ n).app ((principalDecalage hf).obj X)) ≫
        (homologyFunctor _ q).map ((principalDecalageTruncGE hf n).app X)) := by
      rw [← Functor.map_comp, π_principalDecalageTruncGE]
      exact isIso_homology_map_principalDecalage hf _ q
    exact IsIso.of_isIso_comp_left
      ((homologyFunctor _ q).map ((t.truncGEπ n).app ((principalDecalage hf).obj X))) _
  · dsimp only [Functor.comp_obj]
    exact (isZero_of_isGE _ n q (by lia)).isIso (isZero_of_isGE _ n q (by lia)) _

/-- Derived décalage commutes with truncation in degrees at least `n`. -/
def principalDecalageTruncGEIso :
    principalDecalage hf ⋙ t.truncGE n ≅ t.truncGE n ⋙ principalDecalage hf :=
  NatIso.ofComponents (fun X ↦ asIso ((principalDecalageTruncGE hf n).app X))
    (fun φ ↦ (principalDecalageTruncGE hf n).naturality φ)

/-- Commutation with good truncation to the interval `[a,b]`. -/
def principalDecalageIntervalIso (a b : ℤ) :
    (t.truncLT (b + 1) ⋙ t.truncGE a) ⋙ principalDecalage hf ≅
      principalDecalage hf ⋙ t.truncLT (b + 1) ⋙ t.truncGE a :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (principalDecalageTruncGEIso hf a).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (principalDecalageTruncLTIso hf (b + 1)) _ ≪≫
    Functor.associator _ _ _

end DerivedCategory
