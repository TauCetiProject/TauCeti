/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Disjoint unions of categories

The sigma category is a coproduct in `Cat`, with Mathlib's `CategoryTheory.Sigma.incl`
as its inclusions and `CategoryTheory.Sigma.desc` as its map out. A functor into a sigma
category from a connected category factors uniquely through a single summand. In particular,
this applies to strings of composable arrows and identifies the simplices of the nerve of a
sigma category.
-/

public section

universe w v u v' u'

namespace CategoryTheory.Sigma

open Limits

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- A morphism in the sigma category has source and target in the same summand. -/
theorem SigmaHom.fst_eq {X Y : Σ i, C i} (f : SigmaHom X Y) : X.1 = Y.1 := by
  cases f
  rfl

private theorem comp_incl_injective {D : Type u'} [Category.{v'} D] (i : I) :
    Function.Injective (fun G : D ⥤ C i ↦ G ⋙ incl i) := by
  intro F G h
  have hobj (d : D) : F.obj d = G.obj d :=
    sigma_mk_injective (Functor.congr_obj h d)
  refine Functor.ext hobj fun x y f ↦ (incl i).map_injective ?_
  simpa only [Functor.map_comp, eqToHom_map, Functor.comp_map] using
    Functor.congr_hom h f

private theorem exists_factorization {D : Type u'} [Category.{v'} D] (F : D ⥤ Σ i, C i)
    (i : I) (hi : ∀ d, (F.obj d).1 = i) :
    ∃ G : D ⥤ C i, G ⋙ incl i = F := by
  let obj (d : D) : C i := hi d ▸ (F.obj d).2
  have hobj (d : D) : (incl i).obj (obj d) = F.obj d := by
    suffices ∀ (z : Σ j, C j) (h : z.1 = i),
        (⟨i, h ▸ z.2⟩ : Σ j, C j) = z from this (F.obj d) (hi d)
    rintro ⟨j, x⟩ h
    cases h
    rfl
  let map {x y : D} (f : x ⟶ y) : obj x ⟶ obj y :=
    (incl i).preimage (eqToHom (hobj x) ≫ F.map f ≫ eqToHom (hobj y).symm)
  have hmap {x y : D} (f : x ⟶ y) :
      (incl i).map (map f) = eqToHom (hobj x) ≫ F.map f ≫ eqToHom (hobj y).symm :=
    (incl i).map_preimage _
  let G : D ⥤ C i :=
    { obj := obj
      map := map
      map_id := fun x ↦ (incl i).map_injective (by
        simp only [hmap, Functor.map_id, Category.id_comp, eqToHom_trans,
          eqToHom_refl])
      map_comp := fun f g ↦ (incl i).map_injective (by
        simp only [Functor.map_comp, hmap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]) }
  refine ⟨G, Functor.ext hobj fun x y f ↦ ?_⟩
  exact hmap f

variable {D : Type u'} [Category.{v'} D]

/-- Functors from a connected category into a disjoint union correspond to a choice of summand
and a functor to that summand. The forward map composes with the summand inclusion. -/
noncomputable def functorEquiv [IsConnected D] :
    (Σ i, D ⥤ C i) ≃ (D ⥤ Σ i, C i) :=
  Equiv.ofBijective (fun p ↦ p.2 ⋙ incl p.1) (by
    let d : D := Classical.choice (inferInstance : Nonempty D)
    constructor
    · rintro ⟨i, F⟩ ⟨j, G⟩ h
      have hij : i = j := congrArg (fun H : D ⥤ Σ i, C i ↦ (H.obj d).1) h
      subst j
      exact congrArg (_root_.Sigma.mk i) (comp_incl_injective i h)
    · intro F
      obtain ⟨G, hG⟩ := exists_factorization F (F.obj d).1
        (fun x ↦ constant_of_preserves_morphisms (fun y ↦ (F.obj y).1)
          (fun _ _ f ↦ (F.map f : SigmaHom _ _).fst_eq) x d)
      exact ⟨⟨(F.obj d).1, G⟩, hG⟩)

/-- The forward map of `functorEquiv` includes the functor into its summand. -/
@[simp]
theorem functorEquiv_apply [IsConnected D] (i : I) (F : D ⥤ C i) :
    functorEquiv ⟨i, F⟩ = F ⋙ incl i :=
  (rfl)

section Small

variable {J : Type u} (A : J → Type u) [∀ j, SmallCategory (A j)]

/-- The cofan of a family of small categories given by the disjoint union of objects. -/
abbrev cofan : Cofan (fun j ↦ Cat.of (A j)) :=
  Cofan.mk (Cat.of (Σ j, A j)) fun j ↦ (incl (C := A) j).toCatHom

/-- The sigma category is the coproduct in `Cat`, with its canonical inclusions. -/
def isColimitCofan : IsColimit (cofan A) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ (Sigma.desc fun j ↦ (s.inj j).toFunctor).toCatHom)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · apply Cat.ext
    exact Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  · apply Cat.ext
    have hj (j : J) : incl j ⋙ m.toFunctor = (s.inj j).toFunctor := by
      simpa using congrArg Cat.Hom.toFunctor (hm j)
    have hobj (x : Σ j, A j) : m.toFunctor.obj x = (s.inj x.1).toFunctor.obj x.2 :=
      Functor.congr_obj (hj x.1) x.2
    refine Functor.ext hobj ?_
    rintro ⟨j, x⟩ ⟨_, y⟩ ⟨f⟩
    exact Functor.congr_hom (hj j) f

end Small

end CategoryTheory.Sigma
