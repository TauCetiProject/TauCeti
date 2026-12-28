/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks

/-!
# Products and pullback squares, coproducts and pushout squares

## Products of morphisms that are invertible away from one index

Let `g i : X i ⟶ Y i` be a family of morphisms that are isomorphisms for every index `i ≠ i₀`.
Then the square formed by `Pi.map g`, `g i₀` and the two projections onto the factor `i₀` is a
pullback square (`CategoryTheory.IsPullback.of_pi_map_of_isIso`). Thus `Pi.map g` is a base change
of `g i₀`, and any property of morphisms stable under base change passes from `g i₀` to
`Pi.map g`.

This is the analogue for arbitrary products of Mathlib's
`CategoryTheory.IsPullback.of_prod_fst_with_id` for `prod.map f (𝟙 X)`. It shows that the
transition maps of the tower `CategoryTheory.Limits.SequentialProduct.functorMap`, which change
one factor of a product at a time, are epimorphisms whenever the morphisms `f n` defining the
tower are epimorphisms and the category's epimorphisms are stable under base change.

Dually, `Sigma.map g` is a cobase change of `g i₀` along the inclusion of the summand `i₀`
(`CategoryTheory.IsPushout.of_sigma_map_of_isIso`).

## Products over a base

Products in `Over S` are stable under base change along any morphism `f : T ⟶ S`. More precisely,
if every member of a family over `T` is the base change of the corresponding member of a family
over `S`, then the product over `T` is the base change of the product over `S`
(`CategoryTheory.IsPullback.of_isLimit_fan_over`).
-/

public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.IsPullback

variable {C : Type u} [Category.{v} C] {ι : Type w} {X Y : ι → C} [HasProduct X] [HasProduct Y]

/-- If `g i : X i ⟶ Y i` is an isomorphism for every `i ≠ i₀`, then `Pi.map g` is the base change
of `g i₀` along the projection `∏ Y ⟶ Y i₀`. -/
theorem of_pi_map_of_isIso (g : ∀ i, X i ⟶ Y i) (i₀ : ι) (hg : ∀ i, i ≠ i₀ → IsIso (g i)) :
    IsPullback (Pi.π X i₀) (Limits.Pi.map g) (g i₀) (Pi.π Y i₀) := by
  classical
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Pi.lift fun i ↦
    if h : i = i₀ then h ▸ s.fst else
      haveI := hg i h; s.snd ≫ Pi.π Y i ≫ inv (g i)) ?_ ?_ ?_⟩⟩
  · intro s
    simp
  · intro s
    refine Pi.hom_ext _ _ fun i ↦ ?_
    by_cases h : i = i₀
    · subst h
      simpa using s.condition
    · simp [h]
  · intro s m h₁ h₂
    refine Pi.hom_ext _ _ fun i ↦ ?_
    by_cases h : i = i₀
    · subst h
      simpa using h₁
    · have := hg i h
      simp [h, ← h₂]

/-- **Base change of products over a base.** Let `s` and `t` be products of families `A` over `S`
and `B` over `T`, and suppose that each `B i` is the base change of `A i` along `f : T ⟶ S`. If
`φ` lies over `f` and is compatible with the projections, then `φ` exhibits the product over `T`
as the base change of the product over `S`. The family may be empty. -/
theorem of_isLimit_fan_over {S T : C} {f : T ⟶ S} {A : ι → Over S} {B : ι → Over T}
    {s : Fan A} {t : Fan B} (hs : IsLimit s) (ht : IsLimit t)
    {g : ∀ i, (B i).left ⟶ (A i).left} (H : ∀ i, IsPullback (B i).hom (g i) f (A i).hom)
    {φ : t.pt.left ⟶ s.pt.left} (hφ : φ ≫ s.pt.hom = t.pt.hom ≫ f)
    (hφπ : ∀ i, φ ≫ (s.proj i).left = (t.proj i).left ≫ g i) :
    IsPullback t.pt.hom φ f s.pt.hom := by
  refine IsPullback.mk' hφ.symm ?_ ?_
  · intro W a b h hab
    -- Regard `a` and `b` as morphisms over `T` and compare their components.
    let a' : Over.mk (b ≫ t.pt.hom) ⟶ t.pt := Over.homMk a h
    let b' : Over.mk (b ≫ t.pt.hom) ⟶ t.pt := Over.homMk b rfl
    have he : a' = b' := by
      refine Fan.IsLimit.hom_ext ht _ _ fun i ↦ Over.OverMorphism.ext ((H i).hom_ext ?_ ?_)
      · simp
      · simpa [a', b', hφπ] using congrArg (· ≫ (s.proj i).left) hab
    exact congrArg (·.left) he
  · intro W p b h
    let c (i : ι) : Over.mk p ⟶ B i :=
      Over.homMk ((H i).lift p (b ≫ (s.proj i).left) (by simpa using h)) ((H i).lift_fst _ _ _)
    let l : Over.mk p ⟶ t.pt := Fan.IsLimit.lift ht c
    have hl (i : ι) : l.left ≫ (t.proj i).left = (c i).left :=
      congrArg Over.Hom.left (Fan.IsLimit.fac ht c i)
    have hw : l.left ≫ t.pt.hom = p := Over.w l
    -- Both morphisms to the product over `S` lie over `p ≫ f`.
    let x : Over.mk (p ≫ f) ⟶ s.pt := Over.homMk (l.left ≫ φ) (by simp [hφ, reassoc_of% hw])
    let y : Over.mk (p ≫ f) ⟶ s.pt := Over.homMk b h.symm
    have he : x = y := by
      refine Fan.IsLimit.hom_ext hs _ _ fun i ↦ Over.OverMorphism.ext ?_
      simp [x, y, hφπ, reassoc_of% hl i, c]
    exact ⟨l.left, hw, congrArg (·.left) he⟩

end CategoryTheory.IsPullback

namespace CategoryTheory.IsPushout

variable {C : Type u} [Category.{v} C] {ι : Type w} {X Y : ι → C} [HasCoproduct X] [HasCoproduct Y]

/-- If `g i : X i ⟶ Y i` is an isomorphism for every `i ≠ i₀`, then `Sigma.map g` is the cobase
change of `g i₀` along the inclusion `X i₀ ⟶ ∐ X`. -/
theorem of_sigma_map_of_isIso (g : ∀ i, X i ⟶ Y i) (i₀ : ι) (hg : ∀ i, i ≠ i₀ → IsIso (g i)) :
    IsPushout (Sigma.ι X i₀) (g i₀) (Limits.Sigma.map g) (Sigma.ι Y i₀) := by
  have h : IsPullback (Sigma.ι Y i₀).op (Limits.Sigma.map g).op (g i₀).op (Sigma.ι X i₀).op := by
    refine (IsPullback.of_pi_map_of_isIso (fun i ↦ (g i).op) i₀ fun i hi ↦ ?_).of_iso
      (opCoproductIsoProduct Y).symm (Iso.refl _) (opCoproductIsoProduct X).symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    · have := hg i hi
      infer_instance
    · simp [opCoproductIsoProduct_inv_comp_ι]
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq]
      refine Pi.hom_ext _ _ fun i ↦ ?_
      rw [Limits.Pi.map_π, Category.assoc, Category.assoc, opCoproductIsoProduct_hom_comp_π,
        ← op_comp, Sigma.ι_map, op_comp, ← Category.assoc (opCoproductIsoProduct Y).inv,
        opCoproductIsoProduct_inv_comp_ι]
    · simp
    · simp [opCoproductIsoProduct_inv_comp_ι]
  exact h.unop

end CategoryTheory.IsPushout
