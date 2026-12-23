/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import TauCeti.CategoryTheory.Abelian.Projective.Ext

/-!
# Ext into a product

Let `X` be an object of an abelian category which has a projective resolution, for instance any
object when there are enough projectives. Then `Extⁿ` from `X` into a product is the product of the
`Extⁿ` into its factors, in every degree `n`. The comparison
`CategoryTheory.Abelian.Ext.addEquivProduct` is composition with the projections; the index set is
arbitrary and products need not be exact. This is the dual of
`CategoryTheory.Abelian.Ext.coproductAddEquiv`, which computes `Extⁿ` from a coproduct when there
are enough injectives.

## Main declarations

* `CategoryTheory.Abelian.Ext.addEquivProduct`: `Extⁿ(X, ∏ Yⱼ) ≃+ ∀ j, Extⁿ(X, Yⱼ)`.
* `CategoryTheory.Abelian.Ext.addEquivProduct_apply` and
  `CategoryTheory.Abelian.Ext.addEquivProduct_symm_comp_mk₀`: the equivalence is composition with
  the projections.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Proposition 3.3.4, for modules.
-/

public section

open CategoryTheory Limits

universe w v u t

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {J : Type t} {Y : J → C} {c : Fan Y}

/-- Composition with the projections of a fan, in degree `n`. -/
private noncomputable def project (X : C) (c : Fan Y) (n : ℕ) :
    Ext.{w} X c.pt n →+ ∀ j, Ext.{w} X (Y j) n :=
  AddMonoidHom.pi fun j ↦ (mk₀ (c.proj j)).postcomp X (add_zero n)

private lemma project_apply (X : C) (c : Fan Y) (n : ℕ) (e : Ext.{w} X c.pt n) (j : J) :
    project X c n e j = e.comp (mk₀ (c.proj j)) (add_zero n) :=
  (rfl)

/-- On the class of a cocycle of a projective resolution, `project` composes the cocycle with the
projections. -/
private lemma project_extMk {X : C} (P : ProjectiveResolution X) (c : Fan Y) {n : ℕ}
    (f : P.complex.X n ⟶ c.pt) (hf : P.complex.d (n + 1) n ≫ f = 0) (j : J) :
    project X c n (P.extMk f (n + 1) rfl hf) j =
      P.extMk (f ≫ c.proj j) (n + 1) rfl (by rw [reassoc_of% hf, Limits.zero_comp]) := by
  rw [project_apply, P.extMk_comp_mk₀]

private lemma injective_project {X : C} (P : ProjectiveResolution X) (hc : IsLimit c) (n : ℕ) :
    Function.Injective (project X c n) := by
  refine (injective_iff_map_eq_zero _).2 fun e he ↦ ?_
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 1) rfl
  have he' (j : J) : P.extMk (f ≫ c.proj j) (n + 1) rfl
      (by rw [reassoc_of% hf, Limits.zero_comp]) = 0 :=
    (project_extMk P c f hf j).symm.trans (congrFun he j)
  cases n with
  | zero =>
    refine (P.extMk_eq_zero_iff_eq_zero f 1 rfl hf).2 (Fan.IsLimit.hom_ext hc _ _ fun j ↦ ?_)
    rw [(P.extMk_eq_zero_iff_eq_zero _ 1 rfl _).1 (he' j), Limits.zero_comp]
  | succ n =>
    -- Each component is a coboundary, and the bounding cochains assemble to one into the product.
    choose g hg using fun j ↦ (P.extMk_eq_zero_iff _ _ rfl _ n rfl).1 (he' j)
    refine (P.extMk_eq_zero_iff _ _ rfl _ n rfl).2
      ⟨Fan.IsLimit.lift hc g, Fan.IsLimit.hom_ext hc _ _ fun j ↦ ?_⟩
    rw [Category.assoc, Fan.IsLimit.fac, hg]

private lemma surjective_project {X : C} (P : ProjectiveResolution X) (hc : IsLimit c) (n : ℕ) :
    Function.Surjective (project X c n) := by
  intro e
  choose f hf he using fun j ↦ P.extMk_surjective (e j) (n + 1) rfl
  refine ⟨P.extMk (Fan.IsLimit.lift hc f) (n + 1) rfl
    (Fan.IsLimit.hom_ext hc _ _ fun j ↦ by simp [hf]), funext fun j ↦ ?_⟩
  rw [project_extMk, ← he j]
  congr 1
  exact Fan.IsLimit.fac hc f j

/-- For an object `X` with a projective resolution, `Extⁿ` from `X` into a product is the product
of the `Extⁿ` into its factors, by composition with the projections. This holds in every degree and
for arbitrary index sets. -/
noncomputable def addEquivProduct (X : C) [HasProjectiveResolution X] (hc : IsLimit c) (n : ℕ) :
    Ext.{w} X c.pt n ≃+ ∀ j, Ext.{w} X (Y j) n :=
  AddEquiv.ofBijective (project X c n)
    ⟨injective_project (projectiveResolution X) hc n,
      surjective_project (projectiveResolution X) hc n⟩

/-- The product comparison composes a class with the indicated projection. -/
@[simp]
theorem addEquivProduct_apply (X : C) [HasProjectiveResolution X] (hc : IsLimit c) (n : ℕ)
    (e : Ext.{w} X c.pt n) (j : J) :
    addEquivProduct X hc n e j = e.comp (mk₀ (c.proj j)) (add_zero n) :=
  (rfl)

/-- The class assembled from a family has the members of the family as its components. -/
@[simp]
theorem addEquivProduct_symm_comp_mk₀ (X : C) [HasProjectiveResolution X] (hc : IsLimit c) (n : ℕ)
    (e : ∀ j, Ext.{w} X (Y j) n) (j : J) :
    ((addEquivProduct X hc n).symm e).comp (mk₀ (c.proj j)) (add_zero n) = e j :=
  congrFun ((addEquivProduct X hc n).apply_symm_apply e) j

end CategoryTheory.Abelian.Ext
