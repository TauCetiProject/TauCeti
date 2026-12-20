/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Coproducts of distinguished triangles

Mathlib proves that a product of distinguished triangles is distinguished. This file proves a
stronger form of the dual statement, for families of any size. Let the coproducts of the first and
of the second objects of a family of distinguished triangles exist. Then the third objects have a
coproduct too, and it is a cone of the coproduct of the first morphisms. So the coproduct of the
triangles is distinguished.

As a result, a class of objects `P` that is closed under coproducts gives a class of morphisms
`P.trW` that is closed under all coproducts that exist. Here `P.trW` is the class of the morphisms
with a cone in `P`. This is necessary for localizing subcategories: a coproduct of localization
morphisms is again a localization morphism.

## Main definitions

* `CategoryTheory.Pretriangulated.coproductTriangle`: the coproduct of a family of triangles.
* `CategoryTheory.Pretriangulated.coproductTriangle.ι`: the inclusion of a member of the family.
* `CategoryTheory.Pretriangulated.coproductTriangle.desc`: the morphism from the coproduct that a
  family of morphisms gives.
* `CategoryTheory.Pretriangulated.coproductTriangle.isColimitCofan`: the universal property.

## Main results

* `CategoryTheory.Pretriangulated.exists_distinguished_isColimit_obj₃`: for a family of
  distinguished triangles, the coproduct of the first morphisms has a cone that is a coproduct of
  the third objects.
* `CategoryTheory.Pretriangulated.coproductTriangle_distinguished`: a coproduct of distinguished
  triangles is distinguished.
* `CategoryTheory.ObjectProperty.trW_isStableUnderCoproductsOfShape`: if `P` is closed under the
  coproducts with index type `J`, the morphisms with a cone in `P` are closed under them.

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
  [HasCoproduct fun j ↦ (T j).obj₃]

/-- The coproduct of a family of triangles. -/
@[expose, simps!, implicit_reducible]
noncomputable def coproductTriangle : Triangle C :=
  Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) (Limits.Sigma.map fun j ↦ (T j).mor₂)
    (Sigma.desc fun j ↦ (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧')

namespace coproductTriangle

/-- The inclusion of a triangle into the coproduct of the family. -/
noncomputable def ι (j : J) : T j ⟶ coproductTriangle T where
  hom₁ := Sigma.ι (fun j ↦ (T j).obj₁) j
  hom₂ := Sigma.ι (fun j ↦ (T j).obj₂) j
  hom₃ := Sigma.ι (fun j ↦ (T j).obj₃) j
  comm₁ := (Sigma.ι_map (fun j ↦ (T j).mor₁) j).symm
  comm₂ := (Sigma.ι_map (fun j ↦ (T j).mor₂) j).symm
  comm₃ := by rw [coproductTriangle_mor₃, Sigma.ι_comp_desc]

@[simp]
theorem ι_hom₁ (j : J) : (ι T j).hom₁ = Sigma.ι (fun j ↦ (T j).obj₁) j :=
  (rfl)

@[simp]
theorem ι_hom₂ (j : J) : (ι T j).hom₂ = Sigma.ι (fun j ↦ (T j).obj₂) j :=
  (rfl)

@[simp]
theorem ι_hom₃ (j : J) : (ι T j).hom₃ = Sigma.ι (fun j ↦ (T j).obj₃) j :=
  (rfl)

/-- The cofan given by the inclusions into `coproductTriangle T`. -/
noncomputable abbrev cofan : Cofan T := Cofan.mk (coproductTriangle T) (ι T)

variable {T}

/-- A family of morphisms `T j ⟶ T'` gives a morphism `coproductTriangle T ⟶ T'`. -/
noncomputable def desc {T' : Triangle C} (φ : ∀ j, T j ⟶ T') : coproductTriangle T ⟶ T' where
  hom₁ := Sigma.desc fun j ↦ (φ j).hom₁
  hom₂ := Sigma.desc fun j ↦ (φ j).hom₂
  hom₃ := Sigma.desc fun j ↦ (φ j).hom₃
  comm₁ := Sigma.hom_ext _ _ fun j ↦ by simp
  comm₂ := Sigma.hom_ext _ _ fun j ↦ by simp
  comm₃ := Sigma.hom_ext _ _ fun j ↦ by simp [← Functor.map_comp]

@[simp]
theorem desc_hom₁ {T' : Triangle C} (φ : ∀ j, T j ⟶ T') :
    (desc φ).hom₁ = Sigma.desc fun j ↦ (φ j).hom₁ :=
  (rfl)

@[simp]
theorem desc_hom₂ {T' : Triangle C} (φ : ∀ j, T j ⟶ T') :
    (desc φ).hom₂ = Sigma.desc fun j ↦ (φ j).hom₂ :=
  (rfl)

@[simp]
theorem desc_hom₃ {T' : Triangle C} (φ : ∀ j, T j ⟶ T') :
    (desc φ).hom₃ = Sigma.desc fun j ↦ (φ j).hom₃ :=
  (rfl)

/-- The morphism `desc φ` restricts to `φ j` on the triangle with index `j`. This is not a simp
lemma, because `simp` rewrites the composition of morphisms of triangles to their components. -/
@[reassoc]
theorem ι_desc {T' : Triangle C} (φ : ∀ j, T j ⟶ T') (j : J) : ι T j ≫ desc φ = φ j := by
  ext <;> simp

variable (T)

/-- The triangle `coproductTriangle T` satisfies the universal property of the coproduct of the
triangles `T j`. -/
noncomputable def isColimitCofan : IsColimit (cofan T) :=
  Cofan.IsColimit.mk _ (fun s ↦ desc s.inj) (fun s j ↦ ι_desc s.inj j) fun s m hm ↦ by
    ext1
    all_goals exact Sigma.hom_ext _ _ fun j ↦ by simp [← hm]

end coproductTriangle

end Definition

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {J : Type*}

/-- Let `Z` be a cone of the coproduct of the first morphisms, and let the morphisms `c j` complete
the inclusions to morphisms of triangles. Then `Z` is the coproduct of the third objects. The proof
is a diagram chase on the morphisms from `Z` to an object `A`. -/
private theorem nonempty_isColimit_cofan_obj₃ {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂] {Z : C}
    {f₂ : (∐ fun j ↦ (T j).obj₂) ⟶ Z} {f₃ : Z ⟶ (∐ fun j ↦ (T j).obj₁)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) f₂ f₃ ∈ distTriang C)
    (c : ∀ j, (T j).obj₃ ⟶ Z) (h₂ : ∀ j, (T j).mor₂ ≫ c j = Sigma.ι _ j ≫ f₂)
    (h₃ : ∀ j, (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' = c j ≫ f₃) :
    Nonempty (IsColimit (Cofan.mk Z c)) := by
  -- The shift preserves the coproducts of the first and of the second objects.
  let s₁ := isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _
    (coproductIsCoproduct fun j ↦ (T j).obj₁)
  let s₂ := isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _
    (coproductIsCoproduct fun j ↦ (T j).obj₂)
  have h₃₁ : f₃ ≫ (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ hT'
  have huniq {A : C} (f : Z ⟶ A) (hf : ∀ j, c j ≫ f = 0) : f = 0 := by
    obtain ⟨u, hu⟩ : ∃ u, f = f₃ ≫ u :=
      Triangle.yoneda_exact₃ _ hT' f (Sigma.hom_ext _ _ fun j ↦ by
        rw [Triangle.mk_mor₂, ← reassoc_of% (h₂ j), hf, comp_zero, comp_zero])
    have hj (j : J) : ∃ v : (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A,
        (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ u = (T j).mor₁⟦(1 : ℤ)⟧' ≫ v := by
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (hT j))
        ((Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ u) (by
          rw [Triangle.rotate_mor₂, reassoc_of% (h₃ j), ← hu, hf])
      exact ⟨-v, by rw [Preadditive.comp_neg, ← Preadditive.neg_comp]; exact hv⟩
    choose v hv using hj
    have huw : u = (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' ≫ Cofan.IsColimit.desc s₂ v :=
      Cofan.IsColimit.hom_ext s₁ _ _ fun j ↦ by
        have hw : (Sigma.ι (fun j ↦ (T j).obj₂) j)⟦(1 : ℤ)⟧' ≫ Cofan.IsColimit.desc s₂ v = v j :=
          Cofan.IsColimit.fac s₂ v j
        refine (hv j).trans ?_
        rw [← hw]
        simp only [← Category.assoc, ← Functor.map_comp, Cofan.mk_ι_app, Cofan.inj, Sigma.ι_map]
    rw [hu, huw, reassoc_of% h₃₁, zero_comp]
  have hex {A : C} (a : ∀ j, (T j).obj₃ ⟶ A) : ∃ b : Z ⟶ A, ∀ j, c j ≫ b = a j := by
    obtain ⟨b, hb⟩ : ∃ b : Z ⟶ A, (Sigma.desc fun j ↦ (T j).mor₂ ≫ a j) = f₂ ≫ b :=
      Triangle.yoneda_exact₂ _ hT' _ (Sigma.hom_ext _ _ fun j ↦ by
        simp [reassoc_of% (comp_distTriang_mor_zero₁₂ _ (hT j))])
    have hj (j : J) : ∃ d : (T j).obj₁⟦(1 : ℤ)⟧ ⟶ A, a j - c j ≫ b = (T j).mor₃ ≫ d := by
      refine Triangle.yoneda_exact₃ _ (hT j) _ ?_
      rw [Preadditive.comp_sub, sub_eq_zero, reassoc_of% (h₂ j), ← hb, Sigma.ι_comp_desc]
    choose d hd using hj
    have he (j : J) :
        (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ Cofan.IsColimit.desc s₁ d = d j :=
      Cofan.IsColimit.fac s₁ d j
    refine ⟨b + f₃ ≫ Cofan.IsColimit.desc s₁ d, fun j ↦ ?_⟩
    rw [Preadditive.comp_add, ← reassoc_of% (h₃ j), he, ← hd, add_sub_cancel]
  refine ⟨Cofan.IsColimit.mk _ (fun s ↦ (hex s.inj).choose) (fun s j ↦ (hex s.inj).choose_spec j)
    fun s m hm ↦ sub_eq_zero.1 (huniq _ fun j ↦ ?_)⟩
  rw [Preadditive.comp_sub, (hex s.inj).choose_spec j, sub_eq_zero]
  exact hm j

/-- **The third objects have a coproduct.** For a family of distinguished triangles such that the
first objects and the second objects have a coproduct, the coproduct of the first morphisms has a
cone that is a coproduct of the third objects. -/
theorem exists_distinguished_isColimit_obj₃ {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂] :
    ∃ (Z : C) (f₂ : (∐ fun j ↦ (T j).obj₂) ⟶ Z) (f₃ : Z ⟶ (∐ fun j ↦ (T j).obj₁)⟦(1 : ℤ)⟧)
      (c : ∀ j, (T j).obj₃ ⟶ Z),
      Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) f₂ f₃ ∈ distTriang C ∧
      (∀ j, (T j).mor₂ ≫ c j = Sigma.ι (fun j ↦ (T j).obj₂) j ≫ f₂) ∧
      (∀ j, (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' = c j ≫ f₃) ∧
      Nonempty (IsColimit (Cofan.mk Z c)) := by
  obtain ⟨Z, f₂, f₃, hT'⟩ := distinguished_cocone_triangle (Limits.Sigma.map fun j ↦ (T j).mor₁)
  have H (j : J) : ∃ c : (T j).obj₃ ⟶ Z,
      (T j).mor₂ ≫ c = Sigma.ι (fun j ↦ (T j).obj₂) j ≫ f₂ ∧
      (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' = c ≫ f₃ :=
    complete_distinguished_triangle_morphism _ _ (hT j) hT' _ _
      (Sigma.ι_map (fun j ↦ (T j).mor₁) j).symm
  choose c h₂ h₃ using H
  exact ⟨Z, f₂, f₃, c, hT', h₂, h₃, nonempty_isColimit_cofan_obj₃ hT hT' c h₂ h₃⟩

/-- **A coproduct of distinguished triangles is distinguished.** -/
theorem coproductTriangle_distinguished {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
    [HasCoproduct fun j ↦ (T j).obj₃] :
    coproductTriangle T ∈ distTriang C := by
  obtain ⟨Z, f₂, f₃, c, hT', h₂, h₃, ⟨hc⟩⟩ := exists_distinguished_isColimit_obj₃ hT
  let e : (∐ fun j ↦ (T j).obj₃) ≅ Z := (coproductIsCoproduct _).coconePointUniqueUpToIso hc
  have he (j : J) : Sigma.ι (fun j ↦ (T j).obj₃) j ≫ e.hom = c j :=
    (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hc ⟨j⟩
  refine isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    e ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Sigma.hom_ext _ _ fun j ↦ ?_) (Sigma.hom_ext _ _ fun j ↦ ?_))
  · simpa [he] using h₂ j
  · simpa [reassoc_of% (he j)] using h₃ j

end Pretriangulated

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If `P` is closed under the coproducts with index type `J`, then the morphisms with a cone in `P`
are closed under these coproducts. The category need not have all coproducts with index type `J`. -/
theorem trW_isStableUnderCoproductsOfShape (P : ObjectProperty C) (J : Type*)
    [P.IsClosedUnderColimitsOfShape (Discrete J)] :
    P.trW.IsStableUnderCoproductsOfShape J := by
  have : P.trW.RespectsIso := inferInstance
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ _ fun X Y _ _ f hf ↦ ?_
  choose Z g h hT hZ using fun j ↦ (P.trW_iff (f j)).mp (hf j)
  have : HasCoproduct fun j ↦ (Triangle.mk (f j) (g j) (h j)).obj₁ :=
    inferInstanceAs (HasCoproduct X)
  have : HasCoproduct fun j ↦ (Triangle.mk (f j) (g j) (h j)).obj₂ :=
    inferInstanceAs (HasCoproduct Y)
  obtain ⟨_, _, _, _, hT', -, -, ⟨hc⟩⟩ := exists_distinguished_isColimit_obj₃ hT
  exact trW.mk P hT' (P.prop_of_isColimit hc fun j ↦ hZ j.as)

end ObjectProperty

end CategoryTheory
