/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Restriction and extension as pseudofunctors

In an equipment `D`, restriction and extension along pairs of tight arrows assemble into a
contravariant pseudofunctor `restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` and a
covariant pseudofunctor `extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat` valued in the
globular hom-categories `LooseHom a b`. Their unit comparisons are `restrictFunctorIdIso` and
`(extendFunctorIdIso _ _).symm`, and their composition comparisons are `restrictFunctorCompIso'`
and `extendFunctorCompIso'`. Their coherence laws follow from the cleavage and cocleavage of the
source–target functor `srcTgt` through the embedding `looseHomToFiber`.

When the universes of loose arrows and cells absorb those of objects and tight arrows,
`looseHomToFiber` assembles into strong transformations whose components are equivalences,
identifying `restrictPseudofunctor` with `srcTgtCleavage.pseudofunctor` and `extendPseudofunctor`
with `srcTgtCocleavage.pseudofunctor`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1 and §5.
-/

public section

universe u v w x

open CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct Opposite LooseArrow

section Pseudofunctors

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- Associativity of the restriction composition comparisons at arbitrary supplied composites. -/
@[reassoc]
theorem restrictFunctorCompIso'_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hf₁₂₃ : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃)
    (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg₂₃ : g₂ ≫ g₃ = g₂₃) (hg₁₂₃ : g₁ ≫ g₂₃ = g₁₂₃)
    (n : LooseHom a₃ b₃) :
    (restrictFunctorCompIso' f₁ f₂₃ f₁₂₃ hf₁₂₃ g₁ g₂₃ g₁₂₃ hg₁₂₃).hom.app n ≫
        (restrictFunctor f₁ g₁).map
          ((restrictFunctorCompIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃).hom.app n) =
      (restrictFunctorCompIso' f₁₂ f₃ f₁₂₃
          (by rw [← hf₁₂₃, ← hf₂₃, ← hf₁₂, Category.assoc])
          g₁₂ g₃ g₁₂₃
          (by rw [← hg₁₂₃, ← hg₂₃, ← hg₁₂, Category.assoc])).hom.app n ≫
        (restrictFunctorCompIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂).hom.app
          ((restrictFunctor f₃ g₃).obj n) := by
  apply (fiberEquivLooseHom a₀ b₀).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app
    (CategoryTheory.Prod.mkHom f₁ g₁) (CategoryTheory.Prod.mkHom f₂ g₂)
    (CategoryTheory.Prod.mkHom f₃ g₃) (CategoryTheory.Prod.mkHom f₁₂ g₁₂)
    (CategoryTheory.Prod.mkHom f₂₃ g₂₃) (CategoryTheory.Prod.mkHom f₁₂₃ g₁₂₃)
    (Prod.ext hf₁₂ hg₁₂) (Prod.ext hf₂₃ hg₂₃) (Prod.ext hf₁₂₃ hg₁₂₃)
    ((looseHomToFiber a₃ b₃).obj n)
  simp only [← Iso.app_hom] at hc
  erw [srcTgtCleavage_pullbackComp'_app f₁ f₂₃ f₁₂₃ hf₁₂₃ g₁ g₂₃ g₁₂₃ hg₁₂₃ n,
    srcTgtCleavage_pullbackComp'_app f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃ n,
    srcTgtCleavage_pullbackComp'_app f₁₂ f₃ f₁₂₃
      (by rw [← hf₁₂₃, ← hf₂₃, ← hf₁₂, Category.assoc])
      g₁₂ g₃ g₁₂₃ (by rw [← hg₁₂₃, ← hg₂₃, ← hg₁₂, Category.assoc]) n,
    srcTgtCleavage_pullbackComp'_app f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂
      ((restrictFunctor f₃ g₃).obj n)] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp]
  simp only [looseHomToFiber_map] at hc ⊢
  erw [srcTgtCleavage_pullback_map] at hc
  exact hc

/-- Right unit cancellation for the restriction composition comparison. -/
@[reassoc]
theorem restrictFunctorCompIso'_comp_id {a b c d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (n : LooseHom c d) :
    (restrictFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app n ≫
        (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n) =
      𝟙 ((restrictFunctor f g).obj n) := by
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_map_pullbackId_hom_app
    (CategoryTheory.Prod.mkHom f g) (Prod.ext hf hg) ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom, CategoryTheory.prod_id] at hc
  rw [srcTgtCleavage_pullbackComp'_app f (𝟙 c) f hf g (𝟙 d) g hg n,
    srcTgtCleavage_pullbackId_app n] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  simp only [looseHomToFiber_map] at hc ⊢
  erw [srcTgtCleavage_pullback_map] at hc
  exact hc

/-- Left unit cancellation for the restriction composition comparison. -/
@[reassoc]
theorem restrictFunctorCompIso'_id_comp {a b c d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (n : LooseHom c d) :
    (restrictFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app n ≫
        (restrictFunctorIdIso a b).hom.app ((restrictFunctor f g).obj n) =
      𝟙 ((restrictFunctor f g).obj n) := by
  apply (fiberEquivLooseHom a b).inverse.map_injective
  have hc := srcTgtCleavage.pullbackComp'_hom_app_pullbackId_hom_app
    (CategoryTheory.Prod.mkHom f g) (Prod.ext hf hg) ((looseHomToFiber c d).obj n)
  simp only [← Iso.app_hom, CategoryTheory.prod_id] at hc
  erw [srcTgtCleavage_pullbackComp'_app (𝟙 a) f f hf (𝟙 b) g g hg n,
    srcTgtCleavage_pullbackId_app ((restrictFunctor f g).obj n)] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  exact hc

/-- The contravariant pseudofunctor of restriction on globular hom-categories. It sends
`(a, b)` to `LooseHom a b` and a reversed pair of tight arrows `(f, g)` to `restrictFunctor f g`.
-/
-- Exposed so the object, functor, and comparison lemmas elaborate with concrete globular
-- hom-categories as endpoints.
@[expose]
noncomputable def restrictPseudofunctor :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun A ↦ Cat.of (LooseHom A.unop.1 A.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun A ↦ restrictFunctorIdIso A.unop.1 A.unop.2)
    (fun f g fg h ↦ restrictFunctorCompIso' g.unop.1 f.unop.1 fg.unop.1
      (congrArg (fun p ↦ p.unop.1) h)
      g.unop.2 f.unop.2 fg.unop.2 (congrArg (fun p ↦ p.unop.2) h))
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' n ↦ by
      obtain rfl : fgh = fg ≫ h := hfgh.symm
      exact restrictFunctorCompIso'_assoc h.unop.1 g.unop.1 f.unop.1 gh.unop.1 fg.unop.1
        (fg ≫ h).unop.1 (congrArg (fun p ↦ p.unop.1) hgh) (congrArg (fun p ↦ p.unop.1) hfg) rfl
        h.unop.2 g.unop.2 f.unop.2 gh.unop.2 fg.unop.2 (fg ≫ h).unop.2
        (congrArg (fun p ↦ p.unop.2) hgh) (congrArg (fun p ↦ p.unop.2) hfg) rfl n)
    (fun f hf n ↦ restrictFunctorCompIso'_comp_id f.unop.1 (congrArg (fun p ↦ p.unop.1) hf)
      f.unop.2 (congrArg (fun p ↦ p.unop.2) hf) n)
    (fun f hf n ↦ restrictFunctorCompIso'_id_comp f.unop.1 (congrArg (fun p ↦ p.unop.1) hf)
      f.unop.2 (congrArg (fun p ↦ p.unop.2) hf) n)

@[simp]
theorem restrictPseudofunctor_obj (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj A = Cat.of (LooseHom A.as.unop.1 A.as.unop.2) := (rfl)

@[simp]
theorem restrictPseudofunctor_map_toFunctor {A B : LocallyDiscrete (D × D)ᵒᵖ} (f : A ⟶ B) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 := (rfl)

/-- The unit comparison of `restrictPseudofunctor` is `restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId (A : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.mapId A =
      Cat.Hom.isoMk (restrictFunctorIdIso A.as.unop.1 A.as.unop.2) := (rfl)

/-- The composition comparison of `restrictPseudofunctor` is `restrictFunctorCompIso`. -/
@[simp]
theorem restrictPseudofunctor_mapComp {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) :
    restrictPseudofunctor.mapComp f g =
      Cat.Hom.isoMk (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2) := by
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext n
  exact (restrictFunctorCompIso'_rfl g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2 ▸ rfl)

/-- Component of the flexible composition comparison of `restrictPseudofunctor`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_hom_toNatTrans_app {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (n : LooseHom A.as.unop.1 A.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1
        (by cases h; rfl) g.as.unop.2 f.as.unop.2 fg.as.unop.2 (by cases h; rfl)).hom.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Component of the inverse flexible composition comparison of `restrictPseudofunctor`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_inv_toNatTrans_app {A B C : LocallyDiscrete (D × D)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (n : LooseHom A.as.unop.1 A.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1
        (by cases h; rfl) g.as.unop.2 f.as.unop.2 fg.as.unop.2 (by cases h; rfl)).inv.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Associativity of the extension composition comparisons at arbitrary supplied composites. -/
@[reassoc]
theorem extendFunctorCompIso'_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃)
    (hf₁₂₃ : f₁₂ ≫ f₃ = f₁₂₃) (hf₁₂₃' : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃)
    (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hg₁₂₃ : g₁₂ ≫ g₃ = g₁₂₃) (hg₁₂₃' : g₁ ≫ g₂₃ = g₁₂₃)
    (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso' f₁₂ f₃ f₁₂₃ hf₁₂₃ g₁₂ g₃ g₁₂₃ hg₁₂₃).hom.app m ≫
        (extendFunctor f₃ g₃).map
          ((extendFunctorCompIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂).hom.app m) =
      (extendFunctorCompIso' f₁ f₂₃ f₁₂₃ hf₁₂₃' g₁ g₂₃ g₁₂₃ hg₁₂₃').hom.app m ≫
        (extendFunctorCompIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃).hom.app
          ((extendFunctor f₁ g₁).obj m) := by
  apply (fiberEquivLooseHom a₃ b₃).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardComp'_hom_app
    (CategoryTheory.Prod.mkHom f₁ g₁) (CategoryTheory.Prod.mkHom f₂ g₂)
    (CategoryTheory.Prod.mkHom f₃ g₃) (CategoryTheory.Prod.mkHom f₁₂ g₁₂)
    (CategoryTheory.Prod.mkHom f₂₃ g₂₃) (CategoryTheory.Prod.mkHom f₁₂₃ g₁₂₃)
    (Prod.ext hf₁₂ hg₁₂) (Prod.ext hf₂₃ hg₂₃) (Prod.ext hf₁₂₃ hg₁₂₃) (Prod.ext hf₁₂₃' hg₁₂₃')
    ((looseHomToFiber a₀ b₀).obj m)
  simp only [← Iso.app_hom] at hc
  erw [srcTgtCocleavage_pushforwardComp'_app f₁₂ f₃ f₁₂₃ hf₁₂₃ g₁₂ g₃ g₁₂₃ hg₁₂₃ m,
    srcTgtCocleavage_pushforwardComp'_app f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂ m,
    srcTgtCocleavage_pushforwardComp'_app f₁ f₂₃ f₁₂₃ hf₁₂₃' g₁ g₂₃ g₁₂₃ hg₁₂₃' m,
    srcTgtCocleavage_pushforwardComp'_app f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃
      ((extendFunctor f₁ g₁).obj m)] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp]
  simp only [looseHomToFiber_map] at hc ⊢
  erw [srcTgtCocleavage_pushforward_map] at hc
  exact hc

/-- Left unit cancellation for the extension composition comparison. -/
@[reassoc]
theorem extendFunctorCompIso'_id_comp {a b c d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (m : LooseHom a b) :
    (extendFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app m ≫
        (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m) =
      𝟙 ((extendFunctor f g).obj m) := by
  apply (fiberEquivLooseHom c d).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardId_hom_app
    (CategoryTheory.Prod.mkHom f g) (Prod.ext hf hg) ((looseHomToFiber a b).obj m)
  simp only [← Iso.app_hom, CategoryTheory.prod_id] at hc
  rw [srcTgtCocleavage_pushforwardComp'_app (𝟙 a) f f hf (𝟙 b) g g hg m,
    srcTgtCocleavage_pushforwardId_app m] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  simp only [looseHomToFiber_map] at hc ⊢
  erw [srcTgtCocleavage_pushforward_map] at hc
  exact hc

/-- Right unit cancellation for the extension composition comparison. -/
@[reassoc]
theorem extendFunctorCompIso'_comp_id {a b c d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (m : LooseHom a b) :
    (extendFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app m ≫
        (extendFunctorIdIso c d).inv.app ((extendFunctor f g).obj m) =
      𝟙 ((extendFunctor f g).obj m) := by
  apply (fiberEquivLooseHom c d).inverse.map_injective
  have hc := srcTgtCocleavage.pushforwardComp'_hom_app_pushforwardId_hom_app
    (CategoryTheory.Prod.mkHom f g) (Prod.ext hf hg) ((looseHomToFiber a b).obj m)
  simp only [← Iso.app_hom, CategoryTheory.prod_id] at hc
  erw [srcTgtCocleavage_pushforwardComp'_app f (𝟙 c) f hf g (𝟙 d) g hg m,
    srcTgtCocleavage_pushforwardId_app ((extendFunctor f g).obj m)] at hc
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom] at hc
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_id]
  exact hc

/-- The covariant pseudofunctor of extension on globular hom-categories. It sends
`(a, b)` to `LooseHom a b` and a pair of tight arrows `(f, g)` to `extendFunctor f g`. -/
-- Exposed so the object, functor, and comparison lemmas elaborate with concrete globular
-- hom-categories as endpoints.
@[expose]
noncomputable def extendPseudofunctor :
    LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun A ↦ Cat.of (LooseHom A.1 A.2))
    (fun f ↦ extendFunctor f.1 f.2)
    (fun A ↦ (extendFunctorIdIso A.1 A.2).symm)
    (fun f g fg h ↦ extendFunctorCompIso' f.1 g.1 fg.1 (congrArg Prod.fst h)
      f.2 g.2 fg.2 (congrArg Prod.snd h))
    (fun _ _ _ _ _ _ hfg hgh hfgh hfgh' m ↦
      extendFunctorCompIso'_assoc _ _ _ _ _ _
        (congrArg Prod.fst hfg) (congrArg Prod.fst hgh)
        (congrArg Prod.fst hfgh) (congrArg Prod.fst hfgh')
        _ _ _ _ _ _
        (congrArg Prod.snd hfg) (congrArg Prod.snd hgh)
        (congrArg Prod.snd hfgh) (congrArg Prod.snd hfgh') m)
    (fun _ hf m ↦ extendFunctorCompIso'_id_comp _ (congrArg Prod.fst hf)
      _ (congrArg Prod.snd hf) m)
    (fun _ hf m ↦ extendFunctorCompIso'_comp_id _ (congrArg Prod.fst hf)
      _ (congrArg Prod.snd hf) m)

@[simp]
theorem extendPseudofunctor_obj (A : LocallyDiscrete (D × D)) :
    extendPseudofunctor.obj A = Cat.of (LooseHom A.as.1 A.as.2) := (rfl)

@[simp]
theorem extendPseudofunctor_map_toFunctor {A B : LocallyDiscrete (D × D)} (f : A ⟶ B) :
    (extendPseudofunctor.map f).toFunctor = extendFunctor f.as.1 f.as.2 := (rfl)

/-- The unit comparison of `extendPseudofunctor` is `(extendFunctorIdIso _ _).symm`. -/
@[simp]
theorem extendPseudofunctor_mapId (A : LocallyDiscrete (D × D)) :
    extendPseudofunctor.mapId A =
      Cat.Hom.isoMk (extendFunctorIdIso A.as.1 A.as.2).symm := (rfl)

/-- The composition comparison of `extendPseudofunctor` is `extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) :
    extendPseudofunctor.mapComp f g =
      Cat.Hom.isoMk (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2) := by
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext m
  exact (extendFunctorCompIso'_rfl f.as.1 g.as.1 f.as.2 g.as.2 ▸ rfl)

/-- Component of the flexible composition comparison of `extendPseudofunctor`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (m : LooseHom A.as.1 A.as.2) :
    (extendPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app m =
      (extendFunctorCompIso' f.as.1 g.as.1 fg.as.1 (by cases h; rfl)
        f.as.2 g.as.2 fg.as.2 (by cases h; rfl)).hom.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

/-- Component of the inverse flexible composition comparison of `extendPseudofunctor`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {A B C : LocallyDiscrete (D × D)}
    (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (h : f ≫ g = fg)
    (m : LooseHom A.as.1 A.as.2) :
    (extendPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app m =
      (extendFunctorCompIso' f.as.1 g.as.1 fg.as.1 (by cases h; rfl)
        f.as.2 g.as.2 fg.as.2 (by cases h; rfl)).inv.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mkCatPseudofunctor` stores this component; `Cat` wrappers and `LocallyDiscrete.as` reduce.
  rfl

end Pseudofunctors

section FiberEquivalence

variable {D : Type u} [Category.{v} D]
  [PseudoDoubleCategory.{u, v, max u w, max v x} D] [IsEquipment D]

/-- The strong transformation identifying `restrictPseudofunctor` with the pseudofunctor of the
restriction cleavage `srcTgtCleavage` via `looseHomToFiber`. -/
-- Exposed so the component and naturality equations elaborate with concrete endpoints.
@[expose]
noncomputable def restrictPseudofunctorToCleavage :
    restrictPseudofunctor (D := D) ⟶ srcTgtCleavage.pseudofunctor where
  app A := (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom
  naturality f := Cat.Hom.isoMk
    (eqToIso (restrictFunctor_comp_looseHomToFiber f.as.unop.1 f.as.unop.2))
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (restrictPseudofunctor (D := D)) srcTgtCleavage.pseudofunctor
      (fun A ↦ (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk
        (eqToIso (restrictFunctor_comp_looseHomToFiber f.as.unop.1 f.as.unop.2))) η
  naturality_id A := by
    rcases A with ⟨⟨⟨a, b⟩⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun n ↦ ?_
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    -- The `eqToIso` endpoints agree after unfolding `restrictFunctor` and `srcTgtCleavage`.
    erw [eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp]
    exact congrArg Iso.hom (srcTgtCleavage_pullbackId_app n)
  naturality_comp {A B C} f g := by
    rcases A with ⟨⟨⟨a, b⟩⟩⟩
    rcases B with ⟨⟨⟨c, d⟩⟩⟩
    rcases C with ⟨⟨⟨e, e'⟩⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun n ↦ ?_
    rw [restrictPseudofunctor_mapComp, Functor.Cleavage.pseudofunctor_mapComp]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    -- The `eqToIso` endpoints agree after unfolding `restrictFunctor` and `srcTgtCleavage`.
    erw [eqToIso.hom, eqToHom_app, eqToHom_refl, eqToIso.hom, eqToHom_app, eqToHom_refl,
      eqToIso.hom, eqToHom_app, eqToHom_refl, Functor.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
    have hc := congrArg Iso.hom (srcTgtCleavage_pullbackComp'_app g.as.unop.1 f.as.unop.1 _ rfl
      g.as.unop.2 f.as.unop.2 _ rfl n)
    rw [Functor.mapIso_hom, Iso.app_hom, restrictFunctorCompIso'_rfl] at hc
    exact hc

@[simp]
theorem restrictPseudofunctorToCleavage_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorToCleavage (D := D)).app A =
      (looseHomToFiber A.as.unop.1 A.as.unop.2).toCatHom := (rfl)

@[simp]
theorem restrictPseudofunctorToCleavage_naturality {A B : LocallyDiscrete (D × D)ᵒᵖ} (f : A ⟶ B) :
    (restrictPseudofunctorToCleavage (D := D)).naturality f =
      Cat.Hom.isoMk (eqToIso (restrictFunctor_comp_looseHomToFiber f.as.unop.1 f.as.unop.2)) :=
  (rfl)

/-- Every component of `restrictPseudofunctorToCleavage` is an equivalence of categories. -/
instance isEquivalence_restrictPseudofunctorToCleavage_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToCleavage (D := D)).app A).toFunctor.IsEquivalence := by
  rw [restrictPseudofunctorToCleavage_app, Functor.toCatHom_toFunctor, ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom A.as.unop.1 A.as.unop.2).isEquivalence_inverse

/-- `restrictPseudofunctor` is equivalent to the pseudofunctor of the restriction cleavage
`srcTgtCleavage`. -/
-- The body is exposed so the unit and counit component equations can be stated with concrete
-- endpoints.
@[expose]
noncomputable def restrictPseudofunctorEquivCleavage :
    CategoryTheory.Bicategory.Equivalence
      (restrictPseudofunctor (D := D)) srcTgtCleavage.pseudofunctor :=
  (restrictPseudofunctorToCleavage (D := D)).equivalenceMk
    (fun A ↦ (fiberToLooseHom A.as.unop.1 A.as.unop.2).toCatHom)
    (fun A ↦ Cat.Hom.isoMk
      (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.unop.1 A.as.unop.2).symm))
    (fun A ↦ Cat.Hom.isoMk (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.unop.1 A.as.unop.2)))
    (fun A ↦ by
      have h : ∀ {C E : Type (max u w)} [Category.{max v x} C] [Category.{max v x} E]
          (F : C ⥤ E) (G : E ⥤ C) (hFG : 𝟭 C = F ⋙ G) (hGF : G ⋙ F = 𝟭 E),
          leftZigzagIso (Cat.Hom.isoMk (eqToIso hFG)) (Cat.Hom.isoMk (eqToIso hGF)) =
            λ_ F.toCatHom ≪≫ (ρ_ F.toCatHom).symm := by
        intro C E _ _ F G hFG hGF
        apply Iso.ext
        ext X
        simp [leftZigzagIso_hom, leftZigzag, bicategoricalComp, eqToHom_app, eqToHom_map]
      exact h (looseHomToFiber A.as.unop.1 A.as.unop.2) (fiberToLooseHom A.as.unop.1 A.as.unop.2)
        (looseHomToFiber_comp_fiberToLooseHom A.as.unop.1 A.as.unop.2).symm
        (fiberToLooseHom_comp_looseHomToFiber A.as.unop.1 A.as.unop.2))

@[simp]
theorem restrictPseudofunctorEquivCleavage_hom :
    (restrictPseudofunctorEquivCleavage (D := D)).hom = restrictPseudofunctorToCleavage :=
  equivalenceMk_hom ..

@[simp]
theorem restrictPseudofunctorEquivCleavage_inv_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorEquivCleavage (D := D)).inv.app A =
      (fiberToLooseHom A.as.unop.1 A.as.unop.2).toCatHom :=
  equivalenceMk_inv_app ..

theorem restrictPseudofunctorEquivCleavage_unit_hom_as_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorEquivCleavage (D := D)).unit.hom.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.unop.1 A.as.unop.2).symm)).hom :=
  equivalenceMk_unit_hom_as_app ..

theorem restrictPseudofunctorEquivCleavage_unit_inv_as_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorEquivCleavage (D := D)).unit.inv.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.unop.1 A.as.unop.2).symm)).inv :=
  equivalenceMk_unit_inv_as_app ..

theorem restrictPseudofunctorEquivCleavage_counit_hom_as_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorEquivCleavage (D := D)).counit.hom.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.unop.1 A.as.unop.2))).hom :=
  equivalenceMk_counit_hom_as_app ..

theorem restrictPseudofunctorEquivCleavage_counit_inv_as_app (A : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorEquivCleavage (D := D)).counit.inv.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.unop.1 A.as.unop.2))).inv :=
  equivalenceMk_counit_inv_as_app ..

/-- The strong transformation identifying `extendPseudofunctor` with the pseudofunctor of the
extension cocleavage `srcTgtCocleavage` via `looseHomToFiber`. -/
-- Exposed so the component and naturality equations elaborate with concrete endpoints.
@[expose]
noncomputable def extendPseudofunctorToCocleavage :
    extendPseudofunctor (D := D) ⟶ srcTgtCocleavage.pseudofunctor where
  app A := (looseHomToFiber A.as.1 A.as.2).toCatHom
  naturality f := Cat.Hom.isoMk
    (eqToIso (extendFunctor_comp_looseHomToFiber f.as.1 f.as.2))
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (extendPseudofunctor (D := D)) srcTgtCocleavage.pseudofunctor
      (fun A ↦ (looseHomToFiber A.as.1 A.as.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk
        (eqToIso (extendFunctor_comp_looseHomToFiber f.as.1 f.as.2))) η
  naturality_id A := by
    rcases A with ⟨⟨a, b⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun m ↦ ?_
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    -- The `eqToIso` endpoints agree after unfolding `extendFunctor` and `srcTgtCocleavage`.
    erw [eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app m)
  naturality_comp {A B C} f g := by
    rcases A with ⟨⟨a, b⟩⟩
    rcases B with ⟨⟨c, d⟩⟩
    rcases C with ⟨⟨e, e'⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun m ↦ ?_
    rw [extendPseudofunctor_mapComp, Functor.Cocleavage.pseudofunctor_mapComp]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    -- The `eqToIso` endpoints agree after unfolding `extendFunctor` and `srcTgtCocleavage`.
    erw [eqToIso.hom, eqToHom_app, eqToHom_refl, eqToIso.hom, eqToHom_app, eqToHom_refl,
      eqToIso.hom, eqToHom_app, eqToHom_refl, Functor.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
    have hc := congrArg Iso.hom (srcTgtCocleavage_pushforwardComp'_app f.as.1 g.as.1 _ rfl
      f.as.2 g.as.2 _ rfl m)
    rw [Functor.mapIso_hom, Iso.app_hom, extendFunctorCompIso'_rfl] at hc
    exact hc

@[simp]
theorem extendPseudofunctorToCocleavage_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorToCocleavage (D := D)).app A =
      (looseHomToFiber A.as.1 A.as.2).toCatHom := (rfl)

@[simp]
theorem extendPseudofunctorToCocleavage_naturality {A B : LocallyDiscrete (D × D)} (f : A ⟶ B) :
    (extendPseudofunctorToCocleavage (D := D)).naturality f =
      Cat.Hom.isoMk (eqToIso (extendFunctor_comp_looseHomToFiber f.as.1 f.as.2)) :=
  (rfl)

/-- Every component of `extendPseudofunctorToCocleavage` is an equivalence of categories. -/
instance isEquivalence_extendPseudofunctorToCocleavage_app (A : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToCocleavage (D := D)).app A).toFunctor.IsEquivalence := by
  rw [extendPseudofunctorToCocleavage_app, Functor.toCatHom_toFunctor, ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom A.as.1 A.as.2).isEquivalence_inverse

/-- `extendPseudofunctor` is equivalent to the pseudofunctor of the extension cocleavage
`srcTgtCocleavage`. -/
-- The body is exposed so the unit and counit component equations can be stated with concrete
-- endpoints.
@[expose]
noncomputable def extendPseudofunctorEquivCocleavage :
    CategoryTheory.Bicategory.Equivalence
      (extendPseudofunctor (D := D)) srcTgtCocleavage.pseudofunctor :=
  (extendPseudofunctorToCocleavage (D := D)).equivalenceMk
    (fun A ↦ (fiberToLooseHom A.as.1 A.as.2).toCatHom)
    (fun A ↦ Cat.Hom.isoMk (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.1 A.as.2).symm))
    (fun A ↦ Cat.Hom.isoMk (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.1 A.as.2)))
    (fun A ↦ by
      have h : ∀ {C E : Type (max u w)} [Category.{max v x} C] [Category.{max v x} E]
          (F : C ⥤ E) (G : E ⥤ C) (hFG : 𝟭 C = F ⋙ G) (hGF : G ⋙ F = 𝟭 E),
          leftZigzagIso (Cat.Hom.isoMk (eqToIso hFG)) (Cat.Hom.isoMk (eqToIso hGF)) =
            λ_ F.toCatHom ≪≫ (ρ_ F.toCatHom).symm := by
        intro C E _ _ F G hFG hGF
        apply Iso.ext
        ext X
        simp [leftZigzagIso_hom, leftZigzag, bicategoricalComp, eqToHom_app, eqToHom_map]
      exact h (looseHomToFiber A.as.1 A.as.2) (fiberToLooseHom A.as.1 A.as.2)
        (looseHomToFiber_comp_fiberToLooseHom A.as.1 A.as.2).symm
        (fiberToLooseHom_comp_looseHomToFiber A.as.1 A.as.2))

@[simp]
theorem extendPseudofunctorEquivCocleavage_hom :
    (extendPseudofunctorEquivCocleavage (D := D)).hom = extendPseudofunctorToCocleavage :=
  equivalenceMk_hom ..

@[simp]
theorem extendPseudofunctorEquivCocleavage_inv_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorEquivCocleavage (D := D)).inv.app A =
      (fiberToLooseHom A.as.1 A.as.2).toCatHom :=
  equivalenceMk_inv_app ..

theorem extendPseudofunctorEquivCocleavage_unit_hom_as_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorEquivCocleavage (D := D)).unit.hom.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.1 A.as.2).symm)).hom :=
  equivalenceMk_unit_hom_as_app ..

theorem extendPseudofunctorEquivCocleavage_unit_inv_as_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorEquivCocleavage (D := D)).unit.inv.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (looseHomToFiber_comp_fiberToLooseHom A.as.1 A.as.2).symm)).inv :=
  equivalenceMk_unit_inv_as_app ..

theorem extendPseudofunctorEquivCocleavage_counit_hom_as_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorEquivCocleavage (D := D)).counit.hom.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.1 A.as.2))).hom :=
  equivalenceMk_counit_hom_as_app ..

theorem extendPseudofunctorEquivCocleavage_counit_inv_as_app (A : LocallyDiscrete (D × D)) :
    (extendPseudofunctorEquivCocleavage (D := D)).counit.inv.as.app A =
      (Cat.Hom.isoMk
        (eqToIso (fiberToLooseHom_comp_looseHomToFiber A.as.1 A.as.2))).inv :=
  equivalenceMk_counit_inv_as_app ..

end FiberEquivalence

end TauCeti.IsEquipment
