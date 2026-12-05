/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveCover

/-!
# Tests: a finitely presented functor on `proj ℤ` without a projective cover

In `proj ℤ`, the category of finitely generated projective (that is, free) abelian groups, the
cokernel `F` of `(-, 2) : (-, ℤ) ⟶ (-, ℤ)` has no projective cover by a representable functor, just
as `ℤ/2ℤ` has no projective cover over `ℤ`. The category `proj ℤ` is not Krull-Schmidt, so the
existence theorem `TauCeti.IsKrullSchmidt.exists_isRepresentableProjectiveCover` does not apply.
The proof uses the radical criterion `TauCeti.isRepresentableProjectiveCover_iff`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

/-- A finitely generated free abelian group on which `3` acts invertibly is zero. -/
theorem subsingleton_obj_of_isIso_three_zsmul
    (P : (finiteProjectiveModules.{0} ℤ).FullSubcategory) (h3 : IsIso ((3 : ℤ) • 𝟙 P)) :
    Subsingleton P.obj := by
  -- `P` is a free abelian group, since it is finitely generated and projective.
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp P.property
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective ℤ P.obj)
  have hs' : Function.Injective s :=
    Function.LeftInverse.injective (g := Finsupp.linearCombination ℤ id) (LinearMap.congr_fun hs)
  have : Module.IsTorsionFree ℤ P.obj := hs'.moduleIsTorsionFree _ fun r m ↦ by simp
  have : Module.Free ℤ P.obj := Module.free_of_finite_type_torsion_free'
  -- A free abelian group on which `3` is invertible is zero.
  by_contra hns
  have := not_subsingleton_iff_nontrivial.1 hns
  let b := Module.Free.chooseBasis ℤ P.obj
  obtain ⟨i⟩ := b.index_nonempty
  have hu := IsIso.inv_hom_id ((3 : ℤ) • 𝟙 P)
  rw [Preadditive.comp_zsmul, Category.comp_id] at hu
  have hu' := congrArg (fun f : P ⟶ P ↦ b.repr (((ObjectProperty.ι _).map f).hom (b i)) i) hu
  simp only [Functor.map_zsmul, CategoryTheory.Functor.map_id, ModuleCat.hom_zsmul,
    ModuleCat.hom_id, LinearMap.id_apply, Module.Basis.repr_self] at hu'
  simp only [ObjectProperty.ι_obj, ObjectProperty.ι_map, ObjectProperty.hom_inv,
    Finsupp.single_eq_same] at hu'
  rw [show ∀ (L : P.obj →ₗ[ℤ] P.obj) x, ((3 : ℤ) • L) x = (3 : ℤ) • L x from fun _ _ ↦ rfl,
    map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hu'
  have : (3 : ℤ) ∣ 1 := ⟨_, hu'.symm⟩
  omega

/-- **The cokernel of `(-, 2) : (-, ℤ) ⟶ (-, ℤ)` on `proj ℤ` has no projective cover.** If
`p : (-, P) ⟶ F` were one, then `(-, 2 • 𝟙 P) ≫ p = 2 • p = 0`, since `F` is killed by `2`, so
`2 • 𝟙 P` would lie in the radical and `3 • 𝟙 P = 𝟙 P - (2 • 𝟙 P) ≫ (-𝟙 P)` would be invertible.
In the free abelian group `P` this forces `P = 0`, but `F` is not zero, as `(-, 2)` is not
surjective at `ℤ`. Here `proj ℤ` is not Krull-Schmidt. -/
example (P : (finiteProjectiveModules.{0} ℤ).FullSubcategory)
    (p : preadditiveYoneda.obj P ⟶ cokernel (preadditiveYoneda.map
      ((2 : ℤ) • 𝟙 (⟨ModuleCat.of ℤ ℤ, finiteProjectiveModules_iff.mpr
        ⟨inferInstance, inferInstance⟩⟩ : (finiteProjectiveModules.{0} ℤ).FullSubcategory)))) :
    ¬ IsRepresentableProjectiveCover p := by
  intro hp
  obtain ⟨hepi, hrad⟩ := (isRepresentableProjectiveCover_iff p).1 hp
  have e (X : (finiteProjectiveModules.{0} ℤ).FullSubcategory) :
      preadditiveYoneda.map ((2 : ℤ) • 𝟙 X) = (2 : ℤ) • 𝟙 _ := by
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
  -- The cokernel of `(-, 2)` is killed by `2`.
  have h2F (X : (finiteProjectiveModules.{0} ℤ).FullSubcategory) :
      (2 : ℤ) • 𝟙 (cokernel (preadditiveYoneda.map ((2 : ℤ) • 𝟙 X))) = 0 := by
    have h2π : (2 : ℤ) • cokernel.π (preadditiveYoneda.map ((2 : ℤ) • 𝟙 X)) = 0 :=
      calc _ = ((2 : ℤ) • 𝟙 _) ≫ cokernel.π (preadditiveYoneda.map ((2 : ℤ) • 𝟙 X)) := by
            rw [Preadditive.zsmul_comp, Category.id_comp]
        _ = preadditiveYoneda.map ((2 : ℤ) • 𝟙 X) ≫ cokernel.π _ :=
            congrArg (· ≫ _) (e X).symm
        _ = 0 := cokernel.condition _
    rw [← cancel_epi (cokernel.π _), comp_zero, Preadditive.comp_zsmul, Category.comp_id, h2π]
  have hψ : preadditiveYoneda.map ((2 : ℤ) • 𝟙 P) ≫ p = 0 := by
    rw [e P, Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id p,
      ← Preadditive.comp_zsmul, h2F, comp_zero]
  -- So `3 • 𝟙 P` is invertible.
  have h3 : IsIso ((3 : ℤ) • 𝟙 P) := by
    have := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 (hrad _ hψ) (-𝟙 P)
    rw [Preadditive.comp_neg, Category.comp_id, sub_neg_eq_add] at this
    rwa [show (3 : ℤ) • 𝟙 P = 𝟙 P + (2 : ℤ) • 𝟙 P by
      rw [show (3 : ℤ) = 1 + 2 by norm_num, add_smul, one_smul]]
  have hsub := subsingleton_obj_of_isIso_three_zsmul P h3
  have hP : IsZero P := (IsZero.iff_id_eq_zero P).2 (by ext x; exact Subsingleton.elim _ _)
  have hF := IsZero.of_epi p (Functor.map_isZero preadditiveYoneda hP)
  have hepi2 := Abelian.epi_of_cokernel_π_eq_zero _ (hF.eq_of_tgt (cokernel.π _) 0)
  rw [NatTrans.epi_iff_epi_app] at hepi2
  let Z : (finiteProjectiveModules.{0} ℤ).FullSubcategory :=
    ⟨ModuleCat.of ℤ ℤ, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : Z ⟶ Z, g ≫ ((2 : ℤ) • 𝟙 Z) = 𝟙 Z :=
    (AddCommGrpCat.epi_iff_surjective _).1 (hepi2 (op Z)) (𝟙 Z)
  rw [Preadditive.comp_zsmul, Category.comp_id] at hg
  have hg1 := congrArg (fun f : Z ⟶ Z ↦ ((ObjectProperty.ι _).map f).hom (1 : ℤ)) hg
  simp only [Functor.map_zsmul, CategoryTheory.Functor.map_id, ModuleCat.hom_zsmul,
    ModuleCat.hom_id, LinearMap.id_apply] at hg1
  simp only [ObjectProperty.ι_obj, ObjectProperty.ι_map, zsmul_eq_mul, Int.cast_ofNat,
    mul_apply_eq_comp, Module.End.ofNat_apply, nsmul_eq_mul, Nat.cast_ofNat] at hg1
  have : (2 : ℤ) ∣ 1 := ⟨_, hg1.symm⟩
  omega

end TauCeti
