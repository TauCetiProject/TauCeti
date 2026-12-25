/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice
public import TauCeti.CategoryTheory.Comma.StructuredArrow.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Nerves of comma categories

The nerve of the ordinary comma category `StructuredArrow b F` is the comma
simplicial set of `nerveMap F` under `b`. The comparison is over the nerve of the
source category and the coslice under `b`, so it identifies the comma diagrams
used in pointwise Kan extension formulas and finality criteria.

The pullback square is obtained from `StructuredArrow.isPullback_proj_pre` by
Mathlib's nerve adjunction, using `CategoryTheory.nerve.cosliceIso` to identify
the nerve of the undercategory with the simplicial coslice.

For arbitrary functors `L : A ⥤ T` and `R : B ⥤ T` and a string `G` of `n` composable arrows of
`B`, viewed as a functor from the linear order `Fin (n + 1)`, the pullback of the nerve of
`Comma L R` along the simplex `Δ[n] ⟶ nerve B` given by `G` is the nerve of `Comma L (G ⋙ R)`
(`CategoryTheory.Comma.isPullback_nerveMap_preRight`).

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.9, 4.3.2–4.3.3 and Theorem 4.1.3.1.
-/

public section

universe v u w

open SSet CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Functor

open nerve

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- The nerve of the structured arrow category over `x` is the pullback of the nerve
map of `F` along the simplicial coslice projection at `x`. -/
theorem isPullback_nerveMap_structuredArrow_coslice (F : C ⥤ D) (x : D) :
    IsPullback (nerveMap (StructuredArrow.proj x F))
      (nerveMap (StructuredArrow.pre x F (𝟭 D)) ≫ (cosliceIso x).hom)
      (nerveMap F) (coslice.π (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve D)) := by
  have : nerveFunctor.{u, u}.IsRightAdjoint := nerveAdjunction.isRightAdjoint
  have h : IsPullback (nerveMap (StructuredArrow.proj x F))
      (nerveMap (StructuredArrow.pre x F (𝟭 D))) (nerveMap F) (nerveMap (Under.forget x)) :=
    (StructuredArrow.isPullback_proj_pre x F (𝟭 D)).map nerveFunctor
  refine h.of_iso (Iso.refl _) (Iso.refl _) (cosliceIso x) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (cosliceIso_hom_comp_π x).symm

/-- The nerve of the ordinary comma category is the simplicial comma construction. -/
noncomputable def nerveCommaIso (F : C ⥤ D) (b : D) :
    nerve (StructuredArrow b F) ≅ SSet.comma (nerveMap F) (nerveEquiv.symm b) :=
  (F.isPullback_nerveMap_structuredArrow_coslice b).isoIsPullback _ _
    (SSet.comma.isPullback _ _)

/-- The nerve comparison identifies the comma projection with the nerve of the
projection to the source category. -/
@[reassoc (attr := simp)]
lemma nerveCommaIso_hom_π (F : C ⥤ D) (b : D) :
    (F.nerveCommaIso b).hom ≫ SSet.comma.π (nerveMap F) (nerveEquiv.symm b) =
      nerveMap (StructuredArrow.proj b F) :=
  (F.isPullback_nerveMap_structuredArrow_coslice b).isoIsPullback_hom_fst _ _ _

/-- The nerve comparison identifies the underlying arrow through the isomorphism
from the nerve of the undercategory to the simplicial coslice. -/
@[reassoc (attr := simp)]
lemma nerveCommaIso_hom_toCoslice (F : C ⥤ D) (b : D) :
    (F.nerveCommaIso b).hom ≫ SSet.comma.toCoslice (nerveMap F) (nerveEquiv.symm b) =
      nerveMap (StructuredArrow.pre b F (𝟭 D)) ≫ (cosliceIso b).hom :=
  (F.isPullback_nerveMap_structuredArrow_coslice b).isoIsPullback_hom_snd _ _ _

end CategoryTheory.Functor

namespace CategoryTheory

/-- The map from the nerve of `C` to the standard simplex given by a functor `H` to the linear order
`Fin (n + 1)`: it sends a string of composable arrows to the monotone sequence of the values of `H`
at its objects. The nerve of `C` may lie in any universe, so this is not a `nerveMap`. -/
def nerve.toStdSimplex {C : Type u} [Category.{v} C] {n : ℕ} (H : C ⥤ Fin (n + 1)) :
    nerve C ⟶ Δ[n] where
  app m := ↾fun s ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun i ↦ H.obj (s.obj i), (s ⋙ H).monotone⟩)

@[simp]
lemma nerve.toStdSimplex_app_apply {C : Type u} [Category.{v} C] {n m : ℕ} (H : C ⥤ Fin (n + 1))
    (s : (nerve C) _⦋m⦌) (i : Fin (m + 1)) :
    dsimp% (nerve.toStdSimplex H).app (op ⦋m⦌) s i = H.obj (s.obj i) := (rfl)

/-- The map `nerve C ⟶ Δ[n]` given by `H`, followed by the simplex of the nerve of `D` given by a
string `G`, is the map of nerves given by `H ⋙ G`. -/
@[reassoc]
lemma nerve.toStdSimplex_comp_yonedaEquiv_symm {C D : Type u} [Category.{v} C] [Category.{v} D]
    {n : ℕ} (H : C ⥤ Fin (n + 1)) (G : ComposableArrows D n) :
    nerve.toStdSimplex H ≫ (SSet.yonedaEquiv (X := nerve D)).symm G = nerveMap (H ⋙ G) := by
  rfl

namespace Comma

variable {A B : Type (max u v)} {T : Type w} [Category.{v} A] [Category.{v} B] [Category.{v} T]

/-- The pullback of the nerve of `Comma L R` along the simplex of the nerve of `B` given by a string
`G` of composable arrows is the nerve of `Comma L (G ⋙ R)`. -/
theorem isPullback_nerveMap_preRight (L : A ⥤ T) (R : B ⥤ T) {n : ℕ} (G : ComposableArrows B n) :
    IsPullback (nerveMap (preRight L G R)) (nerve.toStdSimplex (snd L (G ⋙ R)))
      (nerveMap (snd L R)) ((SSet.yonedaEquiv (X := nerve B)).symm G) := by
  -- The maps of nerves act on a string by definition as the composition with a functor, so the
  -- conditions on simplices are equations of functors.
  refine .of_forall_isPullback_app fun m ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun s t h ↦ ?_, fun s t h ↦ ?_⟩
  · refine functor_ext_of_comp_preRight h.1 (Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ rfl)
    exact congrArg (fun x : (Δ[n] : SSet.{max u v}).obj m ↦ stdSimplex.objEquiv x i) h.2
  · obtain ⟨F, hF, hF'⟩ := exists_comp_preRight_eq_and_comp_snd_eq s
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor h
    refine ⟨F, hF, stdSimplex.objEquiv.injective ?_⟩
    ext i
    exact congrArg Fin.val (Functor.congr_obj hF' i)

end Comma

end CategoryTheory
