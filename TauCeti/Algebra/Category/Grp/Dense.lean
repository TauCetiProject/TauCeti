/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Free groups are dense in the category of groups

Let `P` be a full subcategory of the category of groups that contains a free group `F` with at least
two generators, for example the category of the free groups of finite rank. An object of `P` over a
group `Γ` is a homomorphism from a group in `P` to `Γ`. Let `P` consist of the groups isomorphic to
some `FreeGroup (Fin n)`. A choice of such isomorphisms gives an equivalence with the category of
the pairs `(n, u : F_n → Γ)`, whose morphisms are the word maps.

This file proves that a compatible family of homomorphisms on the groups in `P` over `Γ` comes from
exactly one homomorphism on `Γ`. So `Γ` is the colimit of the groups in `P` over it. For functions
in the place of homomorphisms one generator is sufficient. The second generator is necessary for the
product: the law compares the values at two elements of `Γ` and at their product.

## Main declarations

* `CategoryTheory.ObjectProperty.existsUnique_function_of_freeGroup` and
  `CategoryTheory.ObjectProperty.existsUnique_monoidHom_of_freeGroup`: compatible families of
  functions and of homomorphisms come from `Γ`.
* `CategoryTheory.ObjectProperty.isDense_ι_of_freeGroup`: the full subcategory `P` is dense.
-/

public section

open CategoryTheory Limits

universe u

namespace CategoryTheory.ObjectProperty

variable {P : ObjectProperty GrpCat.{u}} {I : Type*} {F Γ : GrpCat.{u}}

/-- Each homomorphism from the free group `F` to `Γ` is an object of `P` over `Γ`. -/
private theorem exists_costructuredArrow (hF : P F) (b : FreeGroup I ≃* F)
    (w : FreeGroup I →* Γ) :
    ∃ (u : CostructuredArrow P.ι Γ) (j : FreeGroup I ≃* u.left.obj),
      ∀ x, u.hom.hom (j x) = w x :=
  ⟨CostructuredArrow.mk (Y := (⟨F, hF⟩ : P.FullSubcategory))
    (GrpCat.ofHom (w.comp b.symm.toMonoidHom)), b, fun x ↦ congrArg w (b.symm_apply_apply x)⟩

/-- A homomorphism over `Γ` from a free group in `P` is a morphism of objects of `P` over `Γ`. -/
private theorem exists_costructuredArrow_hom {u v : CostructuredArrow P.ι Γ}
    (j : FreeGroup I ≃* u.left.obj) (w : FreeGroup I →* v.left.obj)
    (h : ∀ x, v.hom.hom (w x) = u.hom.hom (j x)) :
    ∃ k : u ⟶ v, ∀ x, k.left.hom.hom (j x) = w x :=
  ⟨CostructuredArrow.homMk (homMk (GrpCat.ofHom (w.comp j.symm.toMonoidHom)))
    (GrpCat.hom_ext (MonoidHom.ext fun y ↦
      (h (j.symm y)).trans (congrArg u.hom.hom (j.apply_symm_apply y)))),
    fun x ↦ congrArg w (j.symm_apply_apply x)⟩

/-- **A compatible family of functions on the groups in `P` over `Γ` comes from exactly one function
on `Γ`**, if `P` contains a free group with at least one generator. -/
theorem existsUnique_function_of_freeGroup [Nonempty I] (hF : P F) (b : FreeGroup I ≃* F)
    {H : Type*} (c : ∀ u : CostructuredArrow P.ι Γ, u.left.obj → H)
    (hc : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (x : u.left.obj),
      c v (k.left.hom.hom x) = c u x) :
    ∃! f : Γ → H, ∀ (u : CostructuredArrow P.ι Γ) (x : u.left.obj), f (u.hom.hom x) = c u x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  choose o j hj using fun g : Γ ↦ exists_costructuredArrow hF b (FreeGroup.lift fun _ : I ↦ g)
  refine ⟨fun g ↦ c (o g) (j g (.of i)), fun u x ↦ ?_, fun f hf ↦ funext fun g ↦ ?_⟩
  · have h : (u.hom.hom).comp (FreeGroup.lift fun _ : I ↦ x) =
        FreeGroup.lift fun _ : I ↦ u.hom.hom x := FreeGroup.ext_hom _ _ fun _ ↦ by simp
    obtain ⟨k, hk⟩ := exists_costructuredArrow_hom (j (u.hom.hom x)) (FreeGroup.lift fun _ : I ↦ x)
      fun y ↦ (DFunLike.congr_fun h y).trans (hj _ y).symm
    exact (hc k _).symm.trans (congrArg (c u) ((hk _).trans FreeGroup.lift_apply_of))
  · exact (congrArg f ((hj g _).trans FreeGroup.lift_apply_of)).symm.trans (hf (o g) _)

/-- Two elements of `Γ` are images of two elements of one group in `P` over `Γ`, if `P` contains a
free group with at least two generators. -/
theorem exists_costructuredArrow_hom_eq_and_hom_eq [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    (g h : Γ) :
    ∃ (u : CostructuredArrow P.ι Γ) (x y : u.left.obj), u.hom.hom x = g ∧ u.hom.hom y = h := by
  classical
  obtain ⟨i, i', hi⟩ := exists_pair_ne I
  obtain ⟨u, j, hj⟩ := exists_costructuredArrow hF b (FreeGroup.lift fun k ↦ if k = i then g else h)
  exact ⟨u, j (.of i), j (.of i'), by simp [hj], by simp [hj, hi.symm]⟩

/-- **A compatible family of homomorphisms on the groups in `P` over `Γ` comes from exactly one
homomorphism on `Γ`**, if `P` contains a free group with at least two generators. -/
theorem existsUnique_monoidHom_of_freeGroup [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F)
    {H : Type*} [MulOne H] (c : ∀ u : CostructuredArrow P.ι Γ, u.left.obj →* H)
    (hc : ∀ {u v : CostructuredArrow P.ι Γ} (k : u ⟶ v) (x : u.left.obj),
      c v (k.left.hom.hom x) = c u x) :
    ∃! f : Γ →* H, ∀ (u : CostructuredArrow P.ι Γ) (x : u.left.obj), f (u.hom.hom x) = c u x := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_function_of_freeGroup hF b (fun u ↦ ⇑(c u)) hc
  have hmul (g h : Γ) : f (g * h) = f g * f h := by
    obtain ⟨u, x, y, rfl, rfl⟩ := exists_costructuredArrow_hom_eq_and_hom_eq hF b g h
    rw [← map_mul, hf, hf, hf, map_mul]
  have hone : f 1 = 1 := by
    obtain ⟨u, -⟩ := exists_costructuredArrow_hom_eq_and_hom_eq hF b (1 : Γ) 1
    rw [← map_one u.hom.hom, hf, map_one]
  exact ⟨⟨⟨f, hone⟩, hmul⟩, hf, fun f' hf' ↦ DFunLike.coe_injective (huniq f' hf')⟩

/-- **A full subcategory of the category of groups that contains a free group with at least two
generators is dense.** Each group is the colimit of the groups in `P` over it. -/
theorem isDense_ι_of_freeGroup [Nontrivial I] (hF : P F) (b : FreeGroup I ≃* F) :
    P.ι.IsDense where
  isDenseAt Γ := by
    have key (s : Cocone (CostructuredArrow.proj P.ι Γ ⋙ P.ι)) :=
      existsUnique_monoidHom_of_freeGroup (H := s.pt) hF b
        (fun u ↦ show u.left.obj →* s.pt from (s.ι.app u).hom)
        fun k x ↦ ConcreteCategory.congr_hom (s.w k) x
    exact ⟨{ desc s := GrpCat.ofHom (key s).choose
             fac s u := GrpCat.hom_ext (MonoidHom.ext ((key s).choose_spec.1 u))
             uniq s m hm := GrpCat.hom_ext ((key s).choose_spec.2 m.hom fun u x ↦
               ConcreteCategory.congr_hom (hm u) x) }⟩

end CategoryTheory.ObjectProperty
