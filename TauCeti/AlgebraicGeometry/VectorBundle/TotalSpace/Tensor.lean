/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Points of the total space of a tensor-product bundle

For finite locally free sheaves `E` and `F` on a scheme `X`, the tensor product `E ⊗ F` is finite
locally free, so it has a geometric total space `𝕍(E ⊗ F) = Spec_X (Sym (E ⊗ F)^∨)`. This file
identifies its points: for a scheme `q : T ⟶ X`
over `X`, morphisms `T ⟶ 𝕍(E ⊗ F)` over `X` correspond to global sections
`𝒪_T ⟶ q^* E ⊗ q^* F` of the tensor product of the pulled-back sheaves
(`totalSpaceTensorHomEquiv`). The correspondence is natural in both bundles: the map of total
spaces induced by `a ⊗ b` acts on points as `q^* a ⊗ q^* b` acts on sections
(`totalSpaceTensorHomEquiv_comp_map`).

The bijection combines the section-valued universal property `totalSpaceHomEquiv` of the total
space with the tensor comparison `q^* (E ⊗ F) ≅ q^* E ⊗ q^* F` of module pullback, which is an
isomorphism for arbitrary module sheaves
(`AlgebraicGeometry.Scheme.Modules.isIso_pullback_δ`).

Pulling sections back along a morphism of schemes over `X` is compatible with tensor products of
sections (`pullbackSectionsPresheaf_map_tensorHom`), because module pullback is a monoidal functor
and its composition and congruence isomorphisms are monoidal. Hence tensoring sections is a
morphism of schemes: the *fibrewise tensor product* `𝕍(E) ×_X 𝕍(F) ⟶ 𝕍(E ⊗ F)`
(`totalSpaceTensor`) sends a pair of points with sections `s` and `s'` to the point with section
`s ⊗ s'` (`totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor`) and is natural in both bundles
(`totalSpaceScheme_map_tensorHom_comp_totalSpaceTensor`). Restricted to the diagonal it is the
*squaring map* `𝕍(E) ⟶ 𝕍(E ⊗ E)`, `s ↦ s ⊗ s` (`totalSpaceSquare`,
`totalSpaceTensorHomEquiv_comp_totalSpaceSquare`), which is natural in `E`
(`totalSpaceScheme_map_comp_totalSpaceSquare`) and even, `(-s) ⊗ (-s) = s ⊗ s`
(`neg_comp_totalSpaceSquare`). For a line bundle `E` the squaring map is the map whose fibres over a
section of `E ⊗ E` are the double covers of `TauCeti.AlgebraicGeometry.squareRootScheme`.

Here `𝕍(E)` means `Spec_X (Sym E^∨)`, covariantly in the sheaf of sections `E`; see
`TauCeti.AlgebraicGeometry.totalSpaceScheme`. In the convention `V(F) = Spec_X (Sym F)` of the
references, `𝕍(E ⊗ F)` is `V((E ⊗ F)^∨)`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique II*, 1.7.
* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal CartesianMonoidalCategory AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- **Points of the tensor-product bundle are sections of the tensor product.** For finite
locally free sheaves `E` and `F` on `X` and a scheme `q : T ⟶ X` over `X`, morphisms
`T ⟶ 𝕍(E ⊗ F)` over `X` correspond to global sections `𝒪_T ⟶ q^* E ⊗ q^* F`. -/
def totalSpaceTensorHomEquiv (E F : FiniteLocallyFreeSheaf X) (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ F))) ≃
      (𝟙_ T.left.Modules ⟶
        (Scheme.Modules.pullback T.hom).obj E.obj ⊗ (Scheme.Modules.pullback T.hom).obj F.obj) :=
  (totalSpaceHomEquiv (E ⊗ F) T).trans
    ((Iso.refl _).homCongr (asIso (δ (Scheme.Modules.pullback T.hom) E.obj F.obj)))

/-- The section of `q^* E ⊗ q^* F` of a point `t : T ⟶ 𝕍(E ⊗ F)` is its section of
`q^* (E ⊗ F)`, carried across the tensor comparison of pullback. -/
theorem totalSpaceTensorHomEquiv_apply (E F : FiniteLocallyFreeSheaf X) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ F))) :
    totalSpaceTensorHomEquiv E F T t =
      totalSpaceHomEquiv (E ⊗ F) T t ≫ δ (Scheme.Modules.pullback T.hom) E.obj F.obj :=
  -- Unfolding the bijection leaves the identity of the conjugation by `Iso.refl`.
  Category.id_comp (totalSpaceHomEquiv (E ⊗ F) T t ≫ δ (Scheme.Modules.pullback T.hom) E.obj F.obj)

/-- The point of `𝕍(E ⊗ F)` of a section `s` of `q^* E ⊗ q^* F` is the point whose section of
`q^* (E ⊗ F)` is `s` read through the inverse tensor comparison of pullback. -/
theorem totalSpaceTensorHomEquiv_symm_apply (E F : FiniteLocallyFreeSheaf X) (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶
      (Scheme.Modules.pullback T.hom).obj E.obj ⊗ (Scheme.Modules.pullback T.hom).obj F.obj) :
    (totalSpaceTensorHomEquiv E F T).symm s =
      (totalSpaceHomEquiv (E ⊗ F) T).symm
        (s ≫ inv (δ (Scheme.Modules.pullback T.hom) E.obj F.obj)) :=
  congrArg (totalSpaceHomEquiv (E ⊗ F) T).symm
    (Category.id_comp (s ≫ inv (δ (Scheme.Modules.pullback T.hom) E.obj F.obj)))

/-- **Naturality in both bundles.** Composing a point of `𝕍(E ⊗ F)` with the map of total spaces
induced by `a ⊗ b`, for `a : E ⟶ E'` and `b : F ⟶ F'`, corresponds to applying `q^* a ⊗ q^* b` to
its section of `q^* E ⊗ q^* F`. -/
theorem totalSpaceTensorHomEquiv_comp_map {E E' F F' : FiniteLocallyFreeSheaf X} (a : E ⟶ E')
    (b : F ⟶ F') (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ F))) :
    totalSpaceTensorHomEquiv E' F' T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map (a ⊗ₘ b))) =
      totalSpaceTensorHomEquiv E F T t ≫
        ((Scheme.Modules.pullback T.hom).map a.hom ⊗ₘ
          (Scheme.Modules.pullback T.hom).map b.hom) := by
  rw [totalSpaceTensorHomEquiv_apply, totalSpaceTensorHomEquiv_apply,
    totalSpaceHomEquiv_comp_map, Category.assoc, Category.assoc]
  -- The tensor comparison of pullback is natural in both factors.
  exact congrArg (_ ≫ ·) (δ_natural (Scheme.Modules.pullback T.hom) a.hom b.hom).symm

section TensorMap

variable (E F : FiniteLocallyFreeSheaf X)

/-- **Restriction of sections is monoidal.** Pulling back the tensor product
`𝒪_T ≅ 𝒪_T ⊗ 𝒪_T ⟶ q^* E ⊗ q^* F ≅ q^* (E ⊗ F)` of sections `x` and `y` along a morphism
`g : T' ⟶ T` over `X` gives the tensor product of the pulled-back sections. -/
theorem pullbackSectionsPresheaf_map_tensorHom {T' T : Over X} (g : T' ⟶ T)
    (x : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj)
    (y : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj F.obj) :
    ((pullbackSectionsPresheaf X).obj (E ⊗ F)).map g.op
        ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ inv (δ (Scheme.Modules.pullback T.hom) E.obj F.obj)) ≫
      δ (Scheme.Modules.pullback T'.hom) E.obj F.obj =
    (λ_ _).inv ≫ (((pullbackSectionsPresheaf X).obj E).map g.op x ⊗ₘ
      ((pullbackSectionsPresheaf X).obj F).map g.op y) := by
  simp only [pullbackSectionsPresheaf_obj_map_apply, Quiver.Hom.unop_op]
  -- The unit comparison of `g^*` is the identification `g^* 𝒪 ≅ 𝒪`; left unitality of the
  -- oplax monoidal functor `g^*`, solved for `g^* λ⁻¹ ≫ δ`.
  have hu : (Scheme.Modules.pullback g.left).map (λ_ (𝟙_ T.left.Modules)).inv ≫
      δ (Scheme.Modules.pullback g.left) (𝟙_ _) (𝟙_ _) =
      (λ_ _).inv ≫ (Scheme.Modules.pullbackObjUnitIso g.left).inv ▷ _ := by
    rw [left_unitality, Scheme.Modules.pullback_η, Category.assoc, Category.assoc,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  -- The congruence and composition isomorphisms of pullback are monoidal.
  have hc : (Scheme.Modules.pullbackCongr (Over.w g)).hom.app (E ⊗ F).obj ≫
      δ (Scheme.Modules.pullback T'.hom) E.obj F.obj =
      δ (Scheme.Modules.pullback (g.left ≫ T.hom)) E.obj F.obj ≫
        ((Scheme.Modules.pullbackCongr (Over.w g)).hom.app E.obj ⊗ₘ
          (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F.obj) :=
    Scheme.Modules.pullbackCongr_hom_app_comp_δ _ (Over.w g) E.obj F.obj
  have hm : (Scheme.Modules.pullbackComp g.left T.hom).hom.app (E ⊗ F).obj ≫
      δ (Scheme.Modules.pullback (g.left ≫ T.hom)) E.obj F.obj =
      (Scheme.Modules.pullback g.left).map (δ (Scheme.Modules.pullback T.hom) E.obj F.obj) ≫
        δ (Scheme.Modules.pullback g.left) _ _ ≫
          ((Scheme.Modules.pullbackComp g.left T.hom).hom.app E.obj ⊗ₘ
            (Scheme.Modules.pullbackComp g.left T.hom).hom.app F.obj) :=
    pullbackComp_hom_app_comp_δ g.left T.hom E.obj F.obj
  simp only [Category.assoc]
  rw [hc, reassoc_of% hm, ← Functor.map_comp_assoc]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rw [← δ_natural_assoc, reassoc_of% hu, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc]
  simp only [tensorHom_comp_tensorHom]

/-- **The fibrewise tensor product of total spaces.** The morphism
`𝕍(E) ×_X 𝕍(F) ⟶ 𝕍(E ⊗ F)` over `X` sending a pair of points with sections `s` and `s'` to the
point with section `s ⊗ s'` (`totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor`). -/
def totalSpaceTensor :
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) ⊗
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj F) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ F)) :=
  (totalSpaceTensorHomEquiv E F _).symm
    ((λ_ _).inv ≫ (totalSpaceHomEquiv E _ (fst _ _) ⊗ₘ totalSpaceHomEquiv F _ (snd _ _)))

/-- **The tensor product of points is the tensor product of sections.** For points `e` of `𝕍(E)`
and `e'` of `𝕍(F)` over `q : T ⟶ X`, the point `(e, e') ↦ e ⊗ e'` of `𝕍(E ⊗ F)` has section
`𝒪_T ≅ 𝒪_T ⊗ 𝒪_T ⟶ q^* E ⊗ q^* F`, the tensor product of the sections of `e` and `e'`. -/
theorem totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj F)) :
    totalSpaceTensorHomEquiv E F T (lift e e' ≫ totalSpaceTensor E F) =
      (λ_ _).inv ≫ (totalSpaceHomEquiv E T e ⊗ₘ totalSpaceHomEquiv F T e') := by
  -- Both sections are pulled back along `lift e e'` from the universal pair on `𝕍(E) ×_X 𝕍(F)`.
  have h₁ := (congrArg (totalSpaceHomEquiv E T) (lift_fst e e').symm).trans
    (totalSpaceHomEquiv_comp E (lift e e') (fst _ _))
  have h₂ := (congrArg (totalSpaceHomEquiv F T) (lift_snd e e').symm).trans
    (totalSpaceHomEquiv_comp F (lift e e') (snd _ _))
  rw [h₁, h₂, totalSpaceTensorHomEquiv_apply, totalSpaceHomEquiv_comp, totalSpaceTensor,
    totalSpaceTensorHomEquiv_symm_apply, Equiv.apply_symm_apply]
  simpa only [pullbackSectionsPresheaf_obj_map_apply, Quiver.Hom.unop_op, Category.assoc] using
    pullbackSectionsPresheaf_map_tensorHom E F (lift e e') _ _

variable {E F} in
/-- The fibrewise tensor product of total spaces is natural in both vector bundles. -/
@[reassoc]
theorem totalSpaceScheme_map_tensorHom_comp_totalSpaceTensor
    {E' F' : FiniteLocallyFreeSheaf X} (a : E ⟶ E') (a' : F ⟶ F') :
    ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) ⊗ₘ
        (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a')) ≫
        totalSpaceTensor E' F' =
      totalSpaceTensor E F ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map (a ⊗ₘ a')) := by
  apply (totalSpaceTensorHomEquiv E' F' _).injective
  have hTensor := totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor E F (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at hTensor
  rw [← lift_fst_comp_snd_comp, totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor,
    totalSpaceTensorHomEquiv_comp_map, hTensor, totalSpaceHomEquiv_comp_map,
    totalSpaceHomEquiv_comp_map, Category.assoc, tensorHom_comp_tensorHom]

/-- **The squaring map of a vector bundle.** The morphism `𝕍(E) ⟶ 𝕍(E ⊗ E)` over `X` sending a
point with section `s` to the point with section `s ⊗ s`
(`totalSpaceTensorHomEquiv_comp_totalSpaceSquare`). -/
def totalSpaceSquare :
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ E)) :=
  lift (𝟙 _) (𝟙 _) ≫ totalSpaceTensor E E

/-- **Squaring points squares sections.** The square of a point `e` of `𝕍(E)` over `q : T ⟶ X` is
the point of `𝕍(E ⊗ E)` whose section is `𝒪_T ≅ 𝒪_T ⊗ 𝒪_T ⟶ q^* E ⊗ q^* E`, the tensor square of
the section of `e`. -/
theorem totalSpaceTensorHomEquiv_comp_totalSpaceSquare {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceTensorHomEquiv E E T (e ≫ totalSpaceSquare E) =
      (λ_ _).inv ≫ (totalSpaceHomEquiv E T e ⊗ₘ totalSpaceHomEquiv E T e) := by
  rw [totalSpaceSquare, ← Category.assoc, comp_lift, Category.comp_id,
    totalSpaceTensorHomEquiv_lift_comp_totalSpaceTensor]

/-- **Squaring is even**: a point and its negative have the same square, since
`(-s) ⊗ (-s) = s ⊗ s`. -/
@[reassoc (attr := simp)]
theorem neg_comp_totalSpaceSquare {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    (-e) ≫ totalSpaceSquare E = e ≫ totalSpaceSquare E := by
  apply (totalSpaceTensorHomEquiv E E T).injective
  let : MonoidalPreadditive T.left.Modules := SheafOfModules.monoidalPreadditive T.left.sheaf
  rw [totalSpaceTensorHomEquiv_comp_totalSpaceSquare,
    totalSpaceTensorHomEquiv_comp_totalSpaceSquare, ← totalSpaceHomAddEquiv_apply, map_neg,
    tensorHom_def, tensorHom_def, neg_whiskerRight, whiskerLeft_neg, Preadditive.neg_comp_neg,
    totalSpaceHomAddEquiv_apply]

variable {E} in
/-- **Squaring is natural in the vector bundle**: for `a : E ⟶ F`, squaring the image of a point
under `a` is applying `a ⊗ a` to its square, as `(a s) ⊗ (a s) = (a ⊗ a) (s ⊗ s)`. -/
@[reassoc]
theorem totalSpaceScheme_map_comp_totalSpaceSquare {F : FiniteLocallyFreeSheaf X} (a : E ⟶ F) :
    (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) ≫ totalSpaceSquare F =
      totalSpaceSquare E ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map (a ⊗ₘ a)) := by
  simp only [totalSpaceSquare, Category.assoc,
    ← totalSpaceScheme_map_tensorHom_comp_totalSpaceTensor, lift_map_assoc, Category.id_comp,
    comp_lift_assoc, Category.comp_id]

end TensorMap

end

end TauCeti.AlgebraicGeometry
