/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.FiveLemma
import TauCeti.CategoryTheory.Preadditive.Coproduct
import TauCeti.Algebra.Exact.Pi
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Coproducts of distinguished triangles

A coproduct of distinguished triangles is distinguished. We derive existence of the coproduct
of the third objects from the coproducts of the first and second objects. We do not assume that
the shifted first objects have a coproduct.

The construction dualizes Mathlib's `productTriangle`, `productTriangle.π`, `productTriangle.fan`,
`productTriangle.lift` and `productTriangle.isLimitFan` in
`Mathlib/CategoryTheory/Triangulated/Basic.lean`. The component formulas and the proof of the
universal property follow those declarations.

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
* `CategoryTheory.Pretriangulated.isIso_sigmaComparison_obj₁` and its variants for the second and
  third objects: for a family of distinguished triangles, if a triangulated functor commutes with
  the coproducts of two of the three families of objects, it commutes with the third.
* `CategoryTheory.ObjectProperty.trW_isStableUnderCoproductsOfShape`: if `P` is closed under the
  coproducts with index type `J`, the morphisms with a cone in `P` are closed under them.
* an instance: if `P` and `Q` are closed under coproducts of shape `J`, so is
  `P.extensionProduct Q`.

## References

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
applies the five lemma to the long exact sequences of the morphisms to an object `A`. -/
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
  have h₁ (j : J) : (T j).mor₁⟦(1 : ℤ)⟧' ≫ (Sigma.ι (fun j ↦ (T j).obj₂) j)⟦(1 : ℤ)⟧' =
      (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫
        (Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, Sigma.ι_map]
  have hc (A : C) : Function.Bijective (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A (c j)) := by
    have hr := rot_of_distTriang _ hT'
    have hr' (j : J) := rot_of_distTriang _ (hT j)
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (Preadditive.leftComp A (-(Limits.Sigma.map fun j ↦ (T j).mor₁)⟦(1 : ℤ)⟧'))
      (Preadditive.leftComp A f₃)
      (Preadditive.leftComp A f₂) (Preadditive.leftComp A (Limits.Sigma.map fun j ↦ (T j).mor₁))
      (AddMonoidHom.piMap fun j ↦ Preadditive.leftComp A (-(T j).mor₁⟦(1 : ℤ)⟧'))
      (AddMonoidHom.piMap fun j ↦ Preadditive.leftComp A (T j).mor₃)
      (AddMonoidHom.piMap fun j ↦ Preadditive.leftComp A (T j).mor₂)
      (AddMonoidHom.piMap fun j ↦ Preadditive.leftComp A (T j).mor₁)
      (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A ((Sigma.ι (fun j ↦ (T j).obj₂) j)⟦(1 : ℤ)⟧'))
      (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A ((Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧'))
      (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A (c j))
      (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A (Sigma.ι (fun j ↦ (T j).obj₂) j))
      (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A (Sigma.ι (fun j ↦ (T j).obj₁) j))
      ?_ ?_ ?_ ?_ (Triangle.exact_leftComp (rot_of_distTriang _ hr) A)
      (Triangle.exact_leftComp hr A) (Triangle.exact_leftComp hT' A)
      (Function.Exact.piMap fun j ↦ Triangle.exact_leftComp (rot_of_distTriang _ (hr' j)) A)
      (Function.Exact.piMap fun j ↦ Triangle.exact_leftComp (hr' j) A)
      (Function.Exact.piMap fun j ↦ Triangle.exact_leftComp (hT j) A)
      (Preadditive.bijective_leftComp_of_isColimit s₂ A).surjective
      (Preadditive.bijective_leftComp_of_isColimit s₁ A)
      (Preadditive.bijective_leftComp_of_isColimit (coproductIsCoproduct _) A)
      (Preadditive.bijective_leftComp_of_isColimit (coproductIsCoproduct _) A).injective
    · ext f j
      simp [Preadditive.leftComp, reassoc_of% (h₁ j)]
    · ext f j
      simp [Preadditive.leftComp, reassoc_of% (h₃ j)]
    · ext f j
      simp [Preadditive.leftComp, reassoc_of% (h₂ j)]
    · ext f j
      simp [Preadditive.leftComp]
  exact ⟨Cofan.IsColimit.mk _ (fun s ↦ ((hc s.pt).surjective s.inj).choose)
    (fun s ↦ congr_fun ((hc s.pt).surjective s.inj).choose_spec)
    fun s m hm ↦ (hc s.pt).injective
      ((funext hm).trans ((hc s.pt).surjective s.inj).choose_spec.symm)⟩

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

/-- The third objects have a coproduct if the first and second objects do. -/
theorem hasCoproduct_obj₃ {T : J → Triangle C} (hT : ∀ j, T j ∈ distTriang C)
    [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂] :
    HasCoproduct fun j ↦ (T j).obj₃ := by
  obtain ⟨Z, _, _, c, -, -, -, ⟨hc⟩⟩ := exists_distinguished_isColimit_obj₃ hT
  exact ⟨⟨⟨Cofan.mk Z c, hc⟩⟩⟩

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

section Functor

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {T : J → Triangle C}
  [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃] [HasCoproduct fun j ↦ G.obj (T j).obj₁]
  [HasCoproduct fun j ↦ G.obj (T j).obj₂] [HasCoproduct fun j ↦ G.obj (T j).obj₃]

include G in
/-- The comparison of a triangulated functor with the coproduct of a family of distinguished
triangles is a morphism of distinguished triangles whose components are the comparison morphisms
`sigmaComparison`. The existential packages the coproduct triangle of the images, whose
coproduct instances are those of the `G.obj (T j).objᵢ` but are not found by instance search. -/
private theorem exists_hom_sigmaComparison (hT : ∀ j, T j ∈ distTriang C) :
    ∃ (S₁ S₂ : Triangle D) (φ : S₁ ⟶ S₂), S₁ ∈ distTriang D ∧ S₂ ∈ distTriang D ∧
      (IsIso φ.hom₁ ↔ IsIso (sigmaComparison G fun j ↦ (T j).obj₁)) ∧
      (IsIso φ.hom₂ ↔ IsIso (sigmaComparison G fun j ↦ (T j).obj₂)) ∧
      (IsIso φ.hom₃ ↔ IsIso (sigmaComparison G fun j ↦ (T j).obj₃)) := by
  have : HasCoproduct fun j ↦ (G.mapTriangle.obj (T j)).obj₁ :=
    inferInstanceAs (HasCoproduct fun j ↦ G.obj (T j).obj₁)
  have : HasCoproduct fun j ↦ (G.mapTriangle.obj (T j)).obj₂ :=
    inferInstanceAs (HasCoproduct fun j ↦ G.obj (T j).obj₂)
  have : HasCoproduct fun j ↦ (G.mapTriangle.obj (T j)).obj₃ :=
    inferInstanceAs (HasCoproduct fun j ↦ G.obj (T j).obj₃)
  let φ := coproductTriangle.desc fun j ↦ G.mapTriangle.map (coproductTriangle.ι T j)
  -- The components of `φ` are the comparison morphisms of `G` with the three coproducts.
  have h₁ : φ.hom₁ = sigmaComparison G fun j ↦ (T j).obj₁ :=
    Sigma.hom_ext _ _ fun j ↦ by simp [φ]
  have h₂ : φ.hom₂ = sigmaComparison G fun j ↦ (T j).obj₂ :=
    Sigma.hom_ext _ _ fun j ↦ by simp [φ]
  have h₃ : φ.hom₃ = sigmaComparison G fun j ↦ (T j).obj₃ :=
    Sigma.hom_ext _ _ fun j ↦ by simp [φ]
  exact ⟨_, _, φ, coproductTriangle_distinguished fun j ↦ G.map_distinguished _ (hT j),
    G.map_distinguished _ (coproductTriangle_distinguished hT), by rw [h₁], by rw [h₂],
    by rw [h₃]⟩

/-- **Two out of three for coproducts.** Let `G` be a triangulated functor and `T j` a family of
distinguished triangles. If `G` commutes with the coproducts of the second and of the third
objects, it commutes with the coproduct of the first objects. -/
theorem isIso_sigmaComparison_obj₁ (hT : ∀ j, T j ∈ distTriang C)
    (h₂ : IsIso (sigmaComparison G fun j ↦ (T j).obj₂))
    (h₃ : IsIso (sigmaComparison G fun j ↦ (T j).obj₃)) :
    IsIso (sigmaComparison G fun j ↦ (T j).obj₁) := by
  obtain ⟨S₁, S₂, φ, hS₁, hS₂, e₁, e₂, e₃⟩ := exists_hom_sigmaComparison G hT
  exact e₁.1 (isIso₁_of_isIso₂₃ φ hS₁ hS₂ (e₂.2 h₂) (e₃.2 h₃))

/-- **Two out of three for coproducts.** Let `G` be a triangulated functor and `T j` a family of
distinguished triangles. If `G` commutes with the coproducts of the first and of the third
objects, it commutes with the coproduct of the second objects. -/
theorem isIso_sigmaComparison_obj₂ (hT : ∀ j, T j ∈ distTriang C)
    (h₁ : IsIso (sigmaComparison G fun j ↦ (T j).obj₁))
    (h₃ : IsIso (sigmaComparison G fun j ↦ (T j).obj₃)) :
    IsIso (sigmaComparison G fun j ↦ (T j).obj₂) := by
  obtain ⟨S₁, S₂, φ, hS₁, hS₂, e₁, e₂, e₃⟩ := exists_hom_sigmaComparison G hT
  exact e₂.1 (isIso₂_of_isIso₁₃ φ hS₁ hS₂ (e₁.2 h₁) (e₃.2 h₃))

/-- **Two out of three for coproducts.** Let `G` be a triangulated functor and `T j` a family of
distinguished triangles. If `G` commutes with the coproducts of the first and of the second
objects, it commutes with the coproduct of the third objects. -/
theorem isIso_sigmaComparison_obj₃ (hT : ∀ j, T j ∈ distTriang C)
    (h₁ : IsIso (sigmaComparison G fun j ↦ (T j).obj₁))
    (h₂ : IsIso (sigmaComparison G fun j ↦ (T j).obj₂)) :
    IsIso (sigmaComparison G fun j ↦ (T j).obj₃) := by
  obtain ⟨S₁, S₂, φ, hS₁, hS₂, e₁, e₂, e₃⟩ := exists_hom_sigmaComparison G hT
  exact e₃.1 (isIso₃_of_isIso₁₂ φ hS₁ hS₂ (e₁.2 h₁) (e₂.2 h₂))

end Functor

end Pretriangulated

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If `P` is closed under the coproducts with index type `J`, then the morphisms with a cone in `P`
are closed under these coproducts. The category need not have all coproducts with index type `J`. -/
instance trW_isStableUnderCoproductsOfShape (P : ObjectProperty C) (J : Type*)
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

/-- The extension product of two classes closed under coproducts of shape `J` is closed under
coproducts of shape `J`. -/
instance {P Q : ObjectProperty C} {J : Type*} [HasCoproductsOfShape J C]
    [P.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsClosedUnderColimitsOfShape (Discrete J)] :
    (P.extensionProduct Q).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    intro X ⟨h⟩
    choose Y Z f g δ hT hY hZ using fun j ↦ h.prop_diag_obj ⟨j⟩
    have e : h.diag ≅ Discrete.functor fun j ↦ h.diag.obj ⟨j⟩ := Discrete.natIsoFunctor
    refine prop_of_iso _ ((HasColimit.isoOfNatIso e).symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso h.isColimit)
      ⟨_, _, _, _, _, coproductTriangle_distinguished hT, P.prop_colimit _ fun j ↦ hY j.as,
        Q.prop_colimit _ fun j ↦ hZ j.as⟩

end ObjectProperty

end CategoryTheory
