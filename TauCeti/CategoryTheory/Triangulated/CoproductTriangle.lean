/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Coproducts of distinguished triangles

Mathlib proves that a product of distinguished triangles is distinguished. This file proves the dual
statement for coproducts of any size. As a result, a class of objects that is closed under
coproducts gives a class of morphisms `P.trW` that is closed under coproducts. Here `P.trW` is the
class of the morphisms with a cone in `P`.

These statements are necessary for localizing subcategories. They apply to the categories `Ind Perf`
of Fargues and Scholze, in which the colimits of the equivariant cocycle algebras are formed.

## Main definitions

* `CategoryTheory.Pretriangulated.coproductTriangle`: the coproduct of a family of triangles.
* `CategoryTheory.Pretriangulated.coproductTriangle.ι`: the inclusion of a member of the family.

## Main results

* `CategoryTheory.Pretriangulated.coproductTriangle_distinguished`: a coproduct of distinguished
  triangles is distinguished.
* `CategoryTheory.ObjectProperty.trW_isStableUnderCoproductsOfShape`: the morphisms with a cone in
  `P` are closed under the coproducts under which `P` is closed.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.5](https://arxiv.org/abs/2102.13459)
* A. Neeman, *Triangulated categories*, Proposition 1.2.1
-/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

namespace Pretriangulated

section Definition

variable {C : Type*} [Category* C] [HasShift C ℤ] {J : Type*} (T : J → Triangle C)
  [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃] [HasCoproduct fun j ↦ (T j).obj₁⟦(1 : ℤ)⟧]

/-- The coproduct of a family of triangles. -/
@[expose, simps!, implicit_reducible]
noncomputable def coproductTriangle : Triangle C :=
  Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) (Limits.Sigma.map fun j ↦ (T j).mor₂)
    (Limits.Sigma.map (fun j ↦ (T j).mor₃) ≫
      sigmaComparison (shiftFunctor C (1 : ℤ)) fun j ↦ (T j).obj₁)

/-- The inclusion of a triangle into the coproduct of the family. -/
@[expose, simps]
noncomputable def coproductTriangle.ι (j : J) : T j ⟶ coproductTriangle T where
  hom₁ := Sigma.ι (fun j ↦ (T j).obj₁) j
  hom₂ := Sigma.ι (fun j ↦ (T j).obj₂) j
  hom₃ := Sigma.ι (fun j ↦ (T j).obj₃) j
  comm₁ := (Sigma.ι_map (fun j ↦ (T j).mor₁) j).symm
  comm₂ := (Sigma.ι_map (fun j ↦ (T j).mor₂) j).symm
  comm₃ := by rw [coproductTriangle_mor₃, Sigma.ι_map_assoc, ι_comp_sigmaComparison]

end Definition

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ] {J : Type*}

/-- A family of morphisms `X j⟦1⟧ ⟶ A` is the restriction of a morphism `(∐ X)⟦1⟧ ⟶ A`. -/
private theorem exists_shift_map_ι_comp {X : J → C} [HasCoproduct X] {A : C}
    (d : ∀ j, (X j)⟦(1 : ℤ)⟧ ⟶ A) :
    ∃ e : (∐ X)⟦(1 : ℤ)⟧ ⟶ A, ∀ j, (Sigma.ι X j)⟦(1 : ℤ)⟧' ≫ e = d j := by
  let h := isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _ (coproductIsCoproduct X)
  exact ⟨Cofan.IsColimit.desc h d, fun j ↦ Cofan.IsColimit.fac h d j⟩

/-- Two morphisms `(∐ X)⟦1⟧ ⟶ A` are equal if they agree on the shifts of the summands. -/
private theorem shift_sigma_hom_ext {X : J → C} [HasCoproduct X] {A : C}
    {f g : (∐ X)⟦(1 : ℤ)⟧ ⟶ A}
    (h : ∀ j, (Sigma.ι X j)⟦(1 : ℤ)⟧' ≫ f = (Sigma.ι X j)⟦(1 : ℤ)⟧' ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _ (coproductIsCoproduct X)) _ _ h

end Shift

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {J : Type*}

/-- The comparison of the coproduct of the third objects with a cone of the coproduct of the first
morphisms is an isomorphism. The proof is a diagram chase on the morphisms to an object `A`. -/
private theorem isIso_desc_hom₃ {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
    [HasCoproduct fun j ↦ (T j).obj₃] {Z : C} {f₂ : (∐ fun j ↦ (T j).obj₂) ⟶ Z}
    {f₃ : Z ⟶ (∐ fun j ↦ (T j).obj₁)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) f₂ f₃ ∈ distTriang C)
    (c : ∀ j, (T j).obj₃ ⟶ Z) (h₂ : ∀ j, (T j).mor₂ ≫ c j = Sigma.ι _ j ≫ f₂)
    (h₃ : ∀ j, (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' = c j ≫ f₃) :
    IsIso (Sigma.desc c) := by
  have h₃₁ : f₃ ≫ (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ hT'
  refine isIso_of_coyoneda_map_bijective _ fun A ↦ ⟨fun f g hfg ↦ ?_, fun a ↦ ?_⟩
  · rw [← sub_eq_zero]
    have hc (j : J) : c j ≫ (f - g) = 0 := by
      have := congrArg (Sigma.ι (fun j ↦ (T j).obj₃) j ≫ ·) hfg
      simpa [Preadditive.comp_sub, sub_eq_zero] using this
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ hT' (f - g) (Sigma.hom_ext _ _ fun j ↦ by
      rw [Triangle.mk_mor₂, ← Category.assoc, ← h₂, Category.assoc, hc, comp_zero, comp_zero])
    replace hu : f - g = f₃ ≫ u := hu
    have hj (j : J) : ∃ v : (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A,
        (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ u = (T j).mor₁⟦(1 : ℤ)⟧' ≫ v := by
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (hT j))
        ((Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ u) (by
          rw [Triangle.rotate_mor₂, ← Category.assoc, h₃, Category.assoc, ← hu, hc])
      exact ⟨-v, by rw [Preadditive.comp_neg, ← Preadditive.neg_comp]; exact hv⟩
    choose v hv using hj
    obtain ⟨w, hw⟩ := exists_shift_map_ι_comp v
    have huw : u = (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' ≫ w :=
      shift_sigma_hom_ext fun j ↦ by
        rw [hv, ← hw, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Sigma.ι_map]
    rw [hu, huw, ← Category.assoc, h₃₁, zero_comp]
  · obtain ⟨b, hb⟩ : ∃ b : Z ⟶ A, Limits.Sigma.map (fun j ↦ (T j).mor₂) ≫ a = f₂ ≫ b :=
      Triangle.yoneda_exact₂ _ hT' (Limits.Sigma.map (fun j ↦ (T j).mor₂) ≫ a)
      (Sigma.hom_ext _ _ fun j ↦ by
        simp [reassoc_of% (comp_distTriang_mor_zero₁₂ _ (hT j))])
    have hj (j : J) : ∃ d : (T j).obj₁⟦(1 : ℤ)⟧ ⟶ A,
        Sigma.ι (fun j ↦ (T j).obj₃) j ≫ a - c j ≫ b = (T j).mor₃ ≫ d := by
      refine Triangle.yoneda_exact₃ _ (hT j) _ ?_
      have := congrArg (Sigma.ι (fun j ↦ (T j).obj₂) j ≫ ·) hb
      rw [Preadditive.comp_sub, sub_eq_zero, reassoc_of% (h₂ j)]
      simpa using this
    choose d hd using hj
    obtain ⟨e, he⟩ := exists_shift_map_ι_comp d
    refine ⟨b + f₃ ≫ e, Sigma.hom_ext _ _ fun j ↦ ?_⟩
    rw [Sigma.ι_comp_desc_assoc, Preadditive.comp_add, ← Category.assoc (c j), ← h₃,
      Category.assoc, he, ← hd, add_sub_cancel]

/-- **A coproduct of distinguished triangles is distinguished.** -/
theorem coproductTriangle_distinguished {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
    [HasCoproduct fun j ↦ (T j).obj₃] [HasCoproduct fun j ↦ (T j).obj₁⟦(1 : ℤ)⟧] :
    coproductTriangle T ∈ distTriang C := by
  obtain ⟨Z, f₂, f₃, hT'⟩ := distinguished_cocone_triangle (Limits.Sigma.map fun j ↦ (T j).mor₁)
  have H (j : J) : ∃ c : (T j).obj₃ ⟶ Z,
      (T j).mor₂ ≫ c = Sigma.ι (fun j ↦ (T j).obj₂) j ≫ f₂ ∧
      (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' = c ≫ f₃ :=
    complete_distinguished_triangle_morphism _ _ (hT j) hT' _ _
      (Sigma.ι_map (fun j ↦ (T j).mor₁) j).symm
  choose c h₂ h₃ using H
  have := isIso_desc_hom₃ hT hT' c h₂ h₃
  let e : (∐ fun j ↦ (T j).obj₃) ≅ Z := asIso (Sigma.desc c)
  refine isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    e ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Sigma.hom_ext _ _ fun j ↦ ?_) (Sigma.hom_ext _ _ fun j ↦ ?_))
  · simpa [e] using h₂ j
  · simpa [e] using h₃ j

end Pretriangulated

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If `P` is closed under the coproducts with index type `J`, then the morphisms with a cone in `P`
are closed under these coproducts. -/
theorem trW_isStableUnderCoproductsOfShape (P : ObjectProperty C) (J : Type*)
    [HasCoproductsOfShape J C] [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    P.trW.IsStableUnderCoproductsOfShape J := by
  have : P.trW.RespectsIso := inferInstance
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ _ fun X Y _ _ f hf ↦ ?_
  choose Z g h hT hZ using fun j ↦ (P.trW_iff (f j)).mp (hf j)
  exact trW.mk P (coproductTriangle_distinguished hT) (P.prop_colimit _ fun j ↦ hZ j.as)

end ObjectProperty

end CategoryTheory
