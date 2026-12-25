/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.SubdivisionSum
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.SimplexCategory.SumFinal

/-!
# Cofinality of edgewise subdivision

On opposite nerves, subdivision into one block is the identity. Passing from `r` blocks
to `r + 1` factors through the diagonal on the opposite simplex category, subdivision on
the first factor, and opposite ordinal sum. The first two maps are right anodyne and the
last is final.

For a cyclic diagram in a small quasicategory this gives the underlying equivalence of
geometric realizations in Nikolaus–Scholze, Proposition B.19. We compare the cocones on
the underlying simplicial diagrams. Equivariance of the comparison under the circle
action is a separate question.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, Proposition B.19.
-/

public section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory MorphismProperty

namespace TauCeti.simplexSubdivision

variable (r : ℕ) [NeZero r]

instance : (simplexSubdivision r).Faithful where
  map_injective {_ _} _ _ h := by
    apply ParacyclicCategory.fromSimplex.map_injective
    apply (ParacyclicCategory.subdivision r).map_injective
    rw [← ParacyclicCategory.fromSimplex_map_simplexSubdivision_map,
      ← ParacyclicCategory.fromSimplex_map_simplexSubdivision_map, h]

instance : Mono (nerveMap (simplexSubdivision r).op) := by
  apply Functor.mono_nerveMap
  intro a b h
  apply Opposite.unop_injective
  apply SimplexCategory.ext
  have h' := congrArg (fun X ↦ X.unop.len + 1) h
  change ((simplexSubdivision r).obj a.unop).len + 1 =
    ((simplexSubdivision r).obj b.unop).len + 1 at h'
  rw [simplexSubdivision_obj_len_succ, simplexSubdivision_obj_len_succ] at h'
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h')

universe u

private lemma rightAnodyne_prod_id {C D E : Type u} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) (h : rightAnodyneExtensions (nerveMap F)) :
    rightAnodyneExtensions (nerveMap (F.prod (𝟭 E))) := by
  refine (rightAnodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk
    (nerve.prodIso C E) (nerve.prodIso D E) ?_)).2 (h.whiskerRight (nerve E))
  change (nerve.prodIso C E).hom ≫ nerveMap F ▷ nerve E =
    nerveMap (F.prod (𝟭 E)) ≫ (nerve.prodIso D E).hom
  ext : 1
  · rw [Category.assoc, Category.assoc, nerve.prodIso_hom_fst, whiskerRight_fst,
      nerve.prodIso_hom_fst_assoc, ← Functor.nerveMap_comp, ← Functor.nerveMap_comp]
    rfl
  · rw [Category.assoc, Category.assoc, nerve.prodIso_hom_snd, whiskerRight_snd,
      nerve.prodIso_hom_snd, ← Functor.nerveMap_comp]
    rfl

private lemma rightAnodyne_diag :
    rightAnodyneExtensions (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) := by
  have : Mono (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) :=
    mono_of_mono_fac (nerve.nerveMap_diag_comp_prodIso_hom _)
  exact (isFinal_iff_rightAnodyneExtensions _).1 isFinal_nerveMap_diag_simplexCategory_op

private lemma rightAnodyne_prodOpEquiv_inverse (C : Type u) [Category.{u} C] :
    rightAnodyneExtensions (nerveMap (prodOpEquiv C C).inverse) := by
  have : IsIso (nerveMap (prodOpEquiv C C).inverse) := by
    refine ⟨nerveMap (prodOpEquiv C C).functor, ?_, ?_⟩
    · rw [← Functor.nerveMap_comp]
      exact nerveMap_id _
    · rw [← Functor.nerveMap_comp]
      exact nerveMap_id _
  exact of_isIso _ _

/-- The r-fold edgewise subdivision of the opposite simplex category is cofinal on nerves. -/
theorem isFinal_nerveMap_op :
    SSet.IsFinal (nerveMap (simplexSubdivision r).op) := by
  suffices ∀ n : ℕ, SSet.IsFinal (nerveMap (simplexSubdivision (n + 1)).op) by
    cases r with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact this n
  intro n
  induction n with
  | zero =>
    change SSet.IsFinal (nerveMap (simplexSubdivision 1).op)
    rw [one]
    change SSet.IsFinal (nerveMap (𝟭 SimplexCategoryᵒᵖ))
    rw [nerveMap_id]
    exact (rightAnodyneExtensions.id_mem _).isFinal
  | succ n ih =>
    rw [succ (n + 1)]
    change SSet.IsFinal (nerveMap (Functor.diag SimplexCategoryᵒᵖ) ≫
      nerveMap ((simplexSubdivision (n + 1)).op.prod (𝟭 SimplexCategoryᵒᵖ)) ≫
      nerveMap (prodOpEquiv SimplexCategory SimplexCategory).inverse ≫
      nerveMap SimplexCategory.ordinalSum.op)
    have hi := (isFinal_iff_rightAnodyneExtensions _).1 ih
    rw [rightAnodyne_diag.isFinal_comp_iff,
      (rightAnodyne_prod_id _ hi).isFinal_comp_iff,
      (rightAnodyne_prodOpEquiv_inverse _).isFinal_comp_iff]
    exact SimplexCategory.isFinal_nerveMap_ordinalSum_op

instance : (simplexSubdivision r).op.Final :=
  Functor.final_of_isFinal_nerveMap _ (isFinal_nerveMap_op r)

open Simplicial

variable {C : SSet.{0}} (X : nerve CyclicCategoryᵒᵖ ⟶ C)

/-- Restriction of cocones over a cyclic diagram to its edgewise subdivision,
using simplicial indices on both sides. -/
noncomputable def restrictCocone :
    coslice (nerveMap CyclicCategory.fromSimplex.op ≫ X) ⟶
      coslice (nerveMap (CyclicCover.fromSimplex r).op ≫
        nerveMap (CyclicCover.subdivision r).op ≫ X) :=
  coslice.map (nerveMap (simplexSubdivision r).op) (𝟙 C) (by
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, ← Functor.nerveMap_comp,
      ← Functor.nerveMap_comp]
    have h := congrArg CategoryTheory.Functor.op (CyclicCover.fromSimplex_comp_subdivision r)
    exact congrArg (fun F ↦ nerveMap F ≫ X) h.symm)

/-- Restriction leaves the vertex of a cocone unchanged. -/
@[reassoc]
lemma restrictCocone_π :
    restrictCocone r X ≫ coslice.π _ = coslice.π (nerveMap CyclicCategory.fromSimplex.op ≫ X) := by
  rw [restrictCocone, coslice.map_π, Category.comp_id]

/-- Geometric realization of a cyclic diagram is preserved and reflected by subdivision. -/
theorem isColimit_restrictCocone_iff [Quasicategory C]
    (c : (coslice (nerveMap CyclicCategory.fromSimplex.op ≫ X)) _⦋0⦌) :
    coslice.IsColimit _ ((restrictCocone r X).app _ c) ↔
      coslice.IsColimit (nerveMap CyclicCategory.fromSimplex.op ≫ X) c := by
  rw [restrictCocone, coslice.isColimit_map_iff_of_isFinal (isFinal_nerveMap_op r)]

/-- **Nikolaus–Scholze, Proposition B.19**, underlying equivalence. Given realizations
of a cyclic diagram and its subdivision, the comparison from the subdivided realization to
the original one is an equivalence in the target quasicategory. -/
theorem exists_equivalence_of_isColimit [Quasicategory C]
    {c : (coslice (nerveMap CyclicCategory.fromSimplex.op ≫ X)) _⦋0⦌}
    {d : (coslice (nerveMap (CyclicCover.fromSimplex r).op ≫
      nerveMap (CyclicCover.subdivision r).op ≫ X)) _⦋0⦌}
    (hc : coslice.IsColimit _ c) (hd : coslice.IsColimit _ d) :
    ∃ e : C.Edge ((coslice.π _).app _ d) ((coslice.π _).app _ c), e.IsEquivalence := by
  obtain ⟨e⟩ := hd.nonempty_edge ((restrictCocone r X).app _ c)
  have he := (hd.isEquivalence ((isColimit_restrictCocone_iff r X c).2 hc) e).map (coslice.π _)
  rw [← restrictCocone_π r X, NatTrans.comp_app_apply]
  exact ⟨_, he⟩

end TauCeti.simplexSubdivision
