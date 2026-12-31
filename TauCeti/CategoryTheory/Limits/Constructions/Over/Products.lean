/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import TauCeti.CategoryTheory.Limits.Shapes.Products.Fan

/-!
# Products in a category of objects over a base

Let `c` be a limit fan over a family `X i` of objects of `Over B`. This file describes the object
underlying the product `c.pt` when one factor is split off, and for the empty family, and it
constructs products of objects over the `X i` from their base changes to `c.pt`.

* `CategoryTheory.Over.isPullback_proj_lift_left`: the object underlying a product is the fibre
  product over `B` of one factor and of a product of the others.
* `CategoryTheory.Over.isIso_hom_of_isLimit_fan_of_isEmpty`: the product of the empty family is `B`.
* `CategoryTheory.Over.isLimitFanOfIsPullback`: the product over `B` of objects `U i` over the `X i`
  is the product over `c.pt` of the base changes of the `U i`.
-/

public section

namespace CategoryTheory.Over

open Limits

variable {C : Type*} [Category* C] {B : C} {ι : Type*} {X : ι → Over B} {c : Fan X}

/-- **Splitting off a factor of a product over `B`.** The object underlying a product of objects
`X i` over `B` is the fibre product over `B` of the factor `X i₀` and of a product `c'` of the other
factors. -/
theorem isPullback_proj_lift_left (hc : IsLimit c) (i₀ : ι)
    {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c') :
    IsPullback (c.proj i₀).left (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left (X i₀).hom
      c'.pt.hom := by
  classical exact isPullback_of_binaryFan_isLimit _ (Fan.IsLimit.splitAt hc i₀ hc')

/-- The product of the empty family of objects over `B` is `B`. -/
theorem isIso_hom_of_isLimit_fan_of_isEmpty [IsEmpty ι] (hc : IsLimit c) : IsIso c.pt.hom := by
  let e := (isLimitEquivIsTerminalOfIsEmpty _ c hc).uniqueUpToIso mkIdTerminal
  have he : e.hom.left = c.pt.hom := by simpa using Over.w e.hom
  exact he ▸ inferInstance

/-- **External products.** Let `c` be a product of objects `X i` over `B`, and let `U i ⟶ X i` be
morphisms over `B`. If `t` is a product over `c.pt` of the base changes `V i` of the `U i`, then
`t.pt`, as an object over `B`, is a product of the `U i`. -/
noncomputable def isLimitFanOfIsPullback (hc : IsLimit c) {U : ι → Over B} (u : ∀ i, U i ⟶ X i)
    {V : ι → Over c.pt.left} {t : Fan V} (ht : IsLimit t) {g : ∀ i, (V i).left ⟶ (U i).left}
    (h : ∀ i, IsPullback (g i) (V i).hom (u i).left (c.proj i).left) :
    IsLimit (Fan.mk (Over.mk (t.pt.hom ≫ c.pt.hom)) fun i ↦
      (Over.homMk ((t.proj i).left ≫ g i) (by
        rw [Category.assoc, ← Over.w (u i), (h i).w_assoc, Over.w, Over.w_assoc]
        exact (Over.mk_hom _).symm) :
          _ ⟶ U i)) :=
  -- A cone `s` over the `U i` gives a morphism `q s` to `c.pt`, and its components factor over
  -- `q s` through the base changes `V i`.
  let q (s : Fan U) : s.pt ⟶ c.pt := Fan.IsLimit.lift hc fun i ↦ s.proj i ≫ u i
  have hq (s : Fan U) (i : ι) : (s.proj i).left ≫ (u i).left = (q s).left ≫ (c.proj i).left := by
    rw [← Over.comp_left, ← Over.comp_left, Fan.IsLimit.fac]
  let l (s : Fan U) : Over.mk (q s).left ⟶ t.pt := Fan.IsLimit.lift ht fun i ↦
    Over.homMk ((h i).lift _ _ (hq s i)) ((h i).lift_snd ..)
  have hl (s : Fan U) (i : ι) : (l s).left ≫ (t.proj i).left = (h i).lift _ _ (hq s i) := by
    rw [← Over.comp_left, Fan.IsLimit.fac]
    exact Over.homMk_left _ _
  have hw (s : Fan U) : (l s).left ≫ t.pt.hom = (q s).left := Over.w (l s)
  Fan.IsLimit.mk _ (fun s ↦ Over.homMk (l s).left (by simp [reassoc_of% hw s]))
    (fun s i ↦ by ext; simp [reassoc_of% hl s i]) fun s m hm ↦ by
      have hmi (i : ι) : m.left ≫ (t.proj i).left ≫ g i = (s.proj i).left := by
        simpa using congr(($(hm i)).left)
      have hmq : m.left ≫ t.pt.hom = (q s).left := by
        let m' : s.pt ⟶ c.pt := Over.homMk (m.left ≫ t.pt.hom) (by simpa using Over.w m)
        have : m' = q s := Fan.IsLimit.hom_ext hc _ _ fun i ↦ by
          ext
          rw [Fan.IsLimit.fac]
          simp [m', ← hmi, (h i).w]
        exact congr(($this).left)
      have : (Over.homMk m.left hmq : Over.mk (q s).left ⟶ t.pt) = l s :=
        Fan.IsLimit.hom_ext ht _ _ fun i ↦ by
          ext
          exact (h i).hom_ext (by simp [hmi, reassoc_of% hl s i]) (by simp [hmq, hw])
      ext
      simpa using congr(($this).left)

end CategoryTheory.Over
