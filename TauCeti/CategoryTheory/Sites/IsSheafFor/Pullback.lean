/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# The sheaf condition along a morphism with sheaf base changes

Let `α : G ⟶ F` be a morphism of presheaves of types on a category `C`. If `F` satisfies the
sheaf condition for a sieve `S` on `X`, and so does the base change `pullback t α` of `α` along
every morphism `t : yoneda.obj X ⟶ F`, then `G` satisfies the sheaf condition for `S`. In the
form of `CategoryTheory.Presieve.isSheafFor_iff_yonedaSheafCondition`: a morphism
`S.functor ⟶ G` extends along `S.functor ⟶ yoneda.obj X` after composition with `α`, to some
`t : yoneda.obj X ⟶ F`, and then lifts to the base change along `t`, where it extends uniquely.

So the sheaf property descends along a morphism of presheaves whose base changes along the
representable presheaves are sheaves, for instance along a morphism of presheaves on schemes
that is representable by algebraic spaces.

## Main results

* `CategoryTheory.Presieve.isSheafFor_of_isSheafFor_pullback`: the sheaf condition for one
  sieve.
* `CategoryTheory.Presieve.isSheaf_of_isSheaf_pullback`: the sheaf condition for a Grothendieck
  topology.
-/

public section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C] {G F : Cᵒᵖ ⥤ Type v} (α : G ⟶ F)

/-- **The sheaf condition along a morphism with sheaf base changes.** If `F` satisfies the sheaf
condition for a sieve `S` on `X`, and so does the base change of `α : G ⟶ F` along every morphism
`yoneda.obj X ⟶ F`, then `G` satisfies the sheaf condition for `S`. -/
theorem isSheafFor_of_isSheafFor_pullback {X : C} {S : Sieve X} (hF : IsSheafFor F S.arrows)
    (h : ∀ t : yoneda.obj X ⟶ F, IsSheafFor (Limits.pullback t α) S.arrows) :
    IsSheafFor G S.arrows := by
  simp only [isSheafFor_iff_yonedaSheafCondition] at hF h ⊢
  intro φ
  -- Extend `φ ≫ α` to `t : yoneda.obj X ⟶ F`, then extend the lift of `φ` to the base change.
  obtain ⟨t, ht, -⟩ := hF (φ ≫ α)
  obtain ⟨ζ, hζ, hζu⟩ := h t (pullback.lift S.functorInclusion φ ht)
  refine ⟨ζ ≫ pullback.snd t α, by
    beta_reduce
    rw [← Category.assoc, hζ, pullback.lift_snd], fun g hg ↦ ?_⟩
  -- An extension `g` of `φ` lies over `t`, so its lift to the base change extends that of `φ`.
  have hgt : g ≫ α = t :=
    (hF (φ ≫ α)).unique (by rw [← Category.assoc, hg]) ht
  have hlift : pullback.lift (𝟙 _) g (by rw [Category.id_comp, hgt]) = ζ :=
    hζu _ (pullback.hom_ext (by simp) (by simp [hg]))
  rw [← hlift, pullback.lift_snd]

/-- **The sheaf property along a morphism with sheaf base changes.** If `F` is a sheaf for `J`,
and so is the base change of `α : G ⟶ F` along every morphism from a representable presheaf, then
`G` is a sheaf for `J`. -/
theorem isSheaf_of_isSheaf_pullback {J : GrothendieckTopology C} (hF : IsSheaf J F)
    (h : ∀ ⦃X : C⦄ (t : yoneda.obj X ⟶ F), IsSheaf J (Limits.pullback t α)) : IsSheaf J G :=
  fun _ S hS ↦ isSheafFor_of_isSheafFor_pullback α (hF S hS) fun t ↦ h t S hS

end CategoryTheory.Presieve
