/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Basic
public import TauCeti.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts in the chain complex of a category

The coproduct description gives a split monomorphism in each degree in which a functor
is injective on simplices.
-/

public section

noncomputable section

universe v u' v'

open CategoryTheory Limits

namespace TauCeti

variable {J : Type v} [Category.{v} J] {A : Type u'} [Category.{v'} A]
  [HasCoproducts.{v} A] [Preadditive A]

@[simp] lemma categoryChainComplexXCofan_inj (D : J ⥤ A) (n : ℕ) (σ : ComposableArrows J n) :
    (categoryChainComplexXCofan D n).inj σ = ιCategoryChainComplex D σ := (rfl)

/-- Isomorphism between `(categoryChainComplex D).X n` and the explicit coproduct
`∐ fun σ : ComposableArrows J n ↦ D.obj (σ.obj 0)`. -/
def categoryChainComplexSigmaIso (D : J ⥤ A) (n : ℕ) :
    (categoryChainComplex D).X n ≅ ∐ fun σ : ComposableArrows J n ↦ D.obj (σ.obj 0) :=
  (isColimitCategoryChainComplexXCofan D n).coconePointUniqueUpToIso (coproductIsCoproduct _)

@[reassoc (attr := simp)]
lemma ι_categoryChainComplexSigmaIso_inv (D : J ⥤ A) (n : ℕ) (σ : ComposableArrows J n) :
    Sigma.ι (fun τ : ComposableArrows J n ↦ D.obj (τ.obj 0)) σ ≫
        (categoryChainComplexSigmaIso D n).inv = ιCategoryChainComplex D σ := by
  exact (coproductIsCoproduct _).fac (categoryChainComplexXCofan D n) (Discrete.mk σ)

/-- The image of a map out of `(categoryChainComplex D).X n` is the supremum of the images of its
restrictions to the simplex summands. -/
lemma iSup_imageSubobject_ιCategoryChainComplex_comp [HasImages A]
    (D : J ⥤ A) {n : ℕ} {B : A} [OrderSupSet (Subobject B)]
    (p : (categoryChainComplex D).X n ⟶ B) :
    ⨆ σ : ComposableArrows J n, imageSubobject (ιCategoryChainComplex D σ ≫ p) =
      imageSubobject p := by
  have hc : IsColimit (Cofan.mk ((categoryChainComplex D).X n) (ιCategoryChainComplex D)) :=
    isColimitCategoryChainComplexXCofan D n
  exact (Subobject.isLUB_imageSubobject_cofan (A := B) hc p).iSup_eq

/-- The pushforward on chains is the map of coproducts induced by the map of simplices. -/
lemma categoryChainComplexPushforward_f_eq {I : Type v} [Category.{v} I]
    (F : I ⥤ J) (D : J ⥤ A) (n : ℕ) :
    (categoryChainComplexPushforward F D).f n =
      (categoryChainComplexSigmaIso (F ⋙ D) n).hom ≫
        Sigma.map' (F.mapComposableArrows n).obj
          (fun τ ↦ 𝟙 (D.obj (((F.mapComposableArrows n).obj τ).obj 0))) ≫
        (categoryChainComplexSigmaIso D n).inv := by
  rw [← Iso.inv_comp_eq]
  refine Sigma.hom_ext _ _ fun τ ↦ ?_
  rw [ι_categoryChainComplexSigmaIso_inv_assoc, ιCategoryChainComplex_pushforward_f]
  symm
  refine (Sigma.ι_comp_map'_assoc (f := fun σ : ComposableArrows J n ↦ D.obj (σ.obj 0))
    (g := fun τ : ComposableArrows I n ↦ D.obj (F.obj (τ.obj 0))) _ _ τ _).trans ?_
  exact (Category.id_comp _).trans (ι_categoryChainComplexSigmaIso_inv D n _)

/-- Injectivity on the simplices in a given degree gives a split monomorphism in that degree. -/
lemma isSplitMono_categoryChainComplexPushforward_f {I : Type v} [Category.{v} I]
    (F : I ⥤ J) (D : J ⥤ A) (n : ℕ) (hf : Function.Injective (F.mapComposableArrows n).obj) :
    IsSplitMono ((categoryChainComplexPushforward F D).f n) := by
  have := isSplitMono_sigmaMap' (fun σ : ComposableArrows J n ↦ D.obj (σ.obj 0)) _ hf
  rw [categoryChainComplexPushforward_f_eq]
  infer_instance

end TauCeti
