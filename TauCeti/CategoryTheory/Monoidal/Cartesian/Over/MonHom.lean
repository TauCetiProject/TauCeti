/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Monoid homomorphisms of a slice category on underlying morphisms

Let `G` and `H` be monoid objects of `Over S`, for the cartesian monoidal structure given by
pullbacks. A monoid homomorphism `φ : G ⟶ H` (`IsMonHom φ`) is compatible with the units and the
multiplications. This file states these compatibilities for the underlying morphism `φ.left`: it
carries the unit section of `G` to that of `H` (`CategoryTheory.Over.one_hom_left`), and the
multiplication `G ×_S G ⟶ G` of `G` to that of `H` (`CategoryTheory.Over.mul_hom_left`). For group
schemes over `S`, these say that a homomorphism preserves the identity section and the group law.

For maps over different bases, `CategoryTheory.Over.mul_left_comp_paste` composes the
multiplication laws of two commuting squares without requiring unit preservation. The proof
extracts the calculation in `CategoryTheory.Over.sectionsPullback_comp` by the Tau Ceti
contributors in `TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections`. The projection
from a chosen pullback preserves multiplication (`CategoryTheory.Over.mul_left_pullback_fst`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C} {G H : Over S} [MonObj G] [MonObj H]
  (φ : G ⟶ H) [IsMonHom φ]

/-- A monoid homomorphism of `Over S` carries the unit section of its source to that of its
target. -/
@[reassoc (attr := simp)]
theorem one_hom_left : η[G].left ≫ φ.left = η[H].left := by
  rw [← Over.comp_left, IsMonHom.one_hom]

/-- A monoid homomorphism of `Over S` carries the multiplication `G ×_S G ⟶ G` of its source to
that of its target. -/
@[reassoc]
theorem mul_hom_left :
    μ[G].left ≫ φ.left =
      pullback.map _ _ _ _ φ.left φ.left (𝟙 S) (by simp) (by simp) ≫ μ[H].left := by
  rw [← Over.comp_left, IsMonHom.mul_hom, Over.comp_left, Over.tensorHom_left]

/-- If two commuting squares preserve multiplication, their horizontal composite does too. -/
theorem mul_left_comp_paste {S' S'' : C}
    {f : S' ⟶ S} {f' : S'' ⟶ S'} {G' : Over S'} {G'' : Over S''}
    [MonObj G'] [MonObj G''] {g : G'.left ⟶ G.left} {g' : G''.left ⟶ G'.left}
    (w : g ≫ G.hom = G'.hom ≫ f)
    (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left)
    (w' : g' ≫ G'.hom = G''.hom ≫ f')
    (hμ' : μ[G''].left ≫ g' = pullback.map _ _ _ _ g' g' f' w'.symm w'.symm ≫ μ[G'].left) :
    μ[G''].left ≫ g' ≫ g =
      pullback.map _ _ _ _ (g' ≫ g) (g' ≫ g) (f' ≫ f)
        (by simp only [Category.assoc, w, reassoc_of% w'])
        (by simp only [Category.assoc, w, reassoc_of% w']) ≫ μ[G].left := by
  rw [reassoc_of% hμ', hμ, pullback.map_comp_assoc]

open scoped CategoryTheory.Obj

/-- The multiplication of the base change `(Over.pullback t).obj G` of a monoid object `G` lies over
the multiplication of `G`. -/
@[reassoc]
theorem mul_left_pullback_fst {S' : C} (t : S' ⟶ S) (G : Over S) [MonObj G] :
    μ[(Over.pullback t).obj G].left ≫ pullback.fst G.hom t =
      pullback.map _ _ _ _ (pullback.fst G.hom t) (pullback.fst G.hom t) t
        pullback.condition.symm pullback.condition.symm ≫ μ[G].left := by
  have h : ((Over.pullback t).map μ[G]).left ≫ pullback.fst G.hom t =
      pullback.fst (G ⊗ G).hom t ≫ μ[G].left := by
    simp
  rw [Functor.obj.μ_def, Over.comp_left, Category.assoc, h, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  exacts [Over.μ_pullback_left_fst_fst _ _, Over.μ_pullback_left_fst_snd _ _]

end CategoryTheory.Over
