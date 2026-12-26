/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PowerFiltration
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PrincipalFiltration

/-!
# Trivializing the power filtration

A trivialization of the twisting equivalence extends to all integer powers.
If it identifies the section with a scalar, the diagonal décalage recovers
the principal complex, naturally.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex.DecalageFiltration

variable {R : Type u} [CommRing R] (T : ModuleCat.{v} R ≌ ModuleCat.{v} R)
  (e : T.functor ≅ 𝟭 _)

private noncomputable def stepIso (n : ℤ) : (T ^ (n + 1)).functor ≅ (T ^ n).functor :=
  powerSuccIso T n ≪≫ Functor.isoWhiskerRight e (T ^ n).functor ≪≫ (T ^ n).functor.leftUnitor

/-- A compatible trivialization of every power, using the inverse step below zero. -/
noncomputable def powerTrivialization (n : ℤ) : (T ^ n).functor ≅ 𝟭 _ :=
  Int.inductionOn' (motive := fun i ↦ (T ^ i).functor ≅ 𝟭 _) n 0 (Iso.refl _)
    (fun i _ u ↦ stepIso T e i ≪≫ u)
    (fun i _ u ↦ (stepIso T e (i - 1)).symm ≪≫
      eqToIso (by rw [sub_add_cancel]) ≪≫ u)

private lemma powerTrivialization_step (n : ℤ) :
    powerTrivialization T e (n + 1) = stepIso T e n ≪≫ powerTrivialization T e n := by
  rcases le_or_gt 0 n with h | h
  · unfold powerTrivialization
    erw [Int.inductionOn'_add_one h]
  · have aux (i : ℤ) (hi : i ≤ 0) :
        powerTrivialization T e (i - 1) = (stepIso T e (i - 1)).symm ≪≫
          eqToIso (by rw [sub_add_cancel]) ≪≫ powerTrivialization T e i := by
      unfold powerTrivialization
      erw [Int.inductionOn'_sub_one hi]
    have a (i j : ℤ) (h₁ : j ≤ 0) (h₂ : j - 1 = i) :
        powerTrivialization T e i = (stepIso T e i).symm ≪≫ powerTrivialization T e (i + 1) := by
      subst i
      rw [aux j h₁]
      have cast (k l : ℤ) (hkl : k = l) :
          eqToIso (congrArg (fun m : ℤ ↦ (T ^ m).functor) hkl) ≪≫ powerTrivialization T e l =
            powerTrivialization T e k := by subst l; simp
      exact congrArg ((stepIso T e (j - 1)).symm ≪≫ ·) (cast _ _ (sub_add_cancel j 1))
    rw [a n (n + 1) (by omega) (by omega)]
    simp

variable (s : T.functor ⟶ 𝟭 _) {f : R} (hs : ∀ X, s.app X = e.hom.app X ≫ (f • 𝟙 X))

include hs in
lemma powerTrivialization_comm (n : ℤ) (X : ModuleCat.{v} R) :
    (powerStep T s n).app X ≫ (powerTrivialization T e n).hom.app X =
      (powerTrivialization T e (n + 1)).hom.app X ≫ (f • 𝟙 X) := by
  rw [powerStep_app, hs, Functor.map_comp, Category.assoc, Category.assoc,
    (powerTrivialization T e n).hom.naturality (f • 𝟙 X), powerTrivialization_step]
  simp [stepIso]

/-- Compatible isomorphisms on levels give an isomorphism of diagonal décalages. -/
noncomputable def isoOfLevels {F G : DecalageFiltration.{v} R}
    (u : ∀ n, F.level n ≅ G.level n)
    (hu : ∀ n, (u (n + 1)).hom ≫ G.step n = F.step n ≫ (u n).hom) :
    F.decalage ≅ G.decalage where
  hom := map (fun n ↦ (u n).hom) hu
  inv := map (fun n ↦ (u n).inv) (by
    intro n
    rw [← cancel_epi (u (n + 1)).hom, Iso.hom_inv_id_assoc, ← Category.assoc, hu]
    simp)
  hom_inv_id := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    rw [comp_f, ModuleCat.comp_apply, map_f_apply, map_f_apply, ← ModuleCat.comp_apply,
      ← comp_f, Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    rw [comp_f, ModuleCat.comp_apply, map_f_apply, map_f_apply, ← ModuleCat.comp_apply,
      ← comp_f, Iso.inv_hom_id]
    rfl

variable {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  (hC : ∀ i, Mono (s.app (C.X i))) (hD : ∀ i, Mono (s.app (D.X i)))
  (rC : ∀ n, IsSMulRegular (C.X n) f) (rD : ∀ n, IsSMulRegular (D.X n) f)

/-- A scalar trivialization identifies décalage by the section with principal décalage. -/
noncomputable def powersPrincipalIso :
    (powers T s hC).decalage ≅ C.principalDecalage f rC :=
  isoOfLevels (F := powers T s hC) (G := principal rC)
    (fun n ↦ ((NatIso.mapHomologicalComplex (powerTrivialization T e n) (ComplexShape.up ℤ)) ≪≫
      Functor.mapHomologicalComplexIdIso _ _).app C)
    (fun n ↦ HomologicalComplex.hom_ext _ _ fun j ↦
      (powerTrivialization_comm T e s hs n (C.X j)).symm) ≪≫ principalIso rC

lemma powersPrincipalIso_hom_f_apply (n : ℤ) (x : (powers T s hC).term n) :
    ((powersPrincipalIso T e s hs hC rC).hom.f n x).val =
      (powerTrivialization T e n).hom.app (C.X n) x.val := by
  unfold powersPrincipalIso
  rw [Iso.trans_hom, comp_f, ModuleCat.comp_apply]
  erw [principalIso_hom_f_apply]
  unfold isoOfLevels
  dsimp only
  erw [map_f_apply]
  rfl

lemma powersPrincipalIso_naturality (φ : C ⟶ D) :
    powersMap T s hC hD φ ≫ (powersPrincipalIso T e s hs hD rD).hom =
      (powersPrincipalIso T e s hs hC rC).hom ≫ principalDecalageMap rC rD φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  erw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    powersPrincipalIso_hom_f_apply T e s hs,
    powersMap_f_apply, principalDecalageMap_f_apply, powersPrincipalIso_hom_f_apply T e s hs]
  exact ConcreteCategory.congr_hom ((powerTrivialization T e n).hom.naturality (φ.f n)) x.val

end CochainComplex.DecalageFiltration
