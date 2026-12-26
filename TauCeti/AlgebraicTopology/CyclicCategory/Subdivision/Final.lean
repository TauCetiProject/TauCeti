/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Subdivision.Sum
public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum.Final
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Nerve

/-!
# Cofinality of edgewise subdivision

On opposite nerves, subdivision into one block is the identity. Passing from `r` blocks
to `r + 1` factors through the diagonal on the opposite simplex category, subdivision on
the first factor, and opposite ordinal sum. The first two maps are right anodyne and the
last is final.

For a cyclic diagram in a quasicategory of any size this gives the underlying equivalence of
geometric realizations in Nikolaus–Scholze, Proposition B.19. We compare the cocones on
the underlying simplicial diagrams. Equivariance of the comparison under the circle
action is a separate question.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, Proposition B.19.
-/

public section

open CategoryTheory SSet MorphismProperty

universe u

namespace TauCeti.simplexSubdivision

variable (r : ℕ) [NeZero r]

private lemma op_obj_injective : Function.Injective (simplexSubdivision r).op.obj := by
  intro a b h
  apply Opposite.unop_injective
  apply SimplexCategory.ext
  have h' := congrArg (fun X ↦ X.unop.len + 1) h
  -- Removing the opposite reads the lengths in the original simplex category.
  change ((simplexSubdivision r).obj a.unop).len + 1 =
    ((simplexSubdivision r).obj b.unop).len + 1 at h'
  rw [simplexSubdivision_obj_len_succ, simplexSubdivision_obj_len_succ] at h'
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h')

instance : Mono (nerveMap (simplexSubdivision r).op) :=
  Functor.mono_nerveMap _ (op_obj_injective r)

private abbrev Indices := AsSmall.{u} SimplexCategoryᵒᵖ

private def lifted : Indices.{u} ⥤ Indices.{u} :=
  AsSmall.down ⋙ (simplexSubdivision r).op ⋙ AsSmall.up

private instance : Mono (nerveMap (lifted.{u} r)) := by
  have : (lifted.{u} r).Faithful := by
    have : (AsSmall.down.{0, 0, u} (C := SimplexCategoryᵒᵖ)).Faithful :=
      inferInstanceAs AsSmall.equiv.inverse.Faithful
    have : (AsSmall.up.{0, 0, u} (C := SimplexCategoryᵒᵖ)).Faithful :=
      inferInstanceAs AsSmall.equiv.functor.Faithful
    unfold lifted
    infer_instance
  apply Functor.mono_nerveMap
  intro a b h
  exact ULift.ext (op_obj_injective r (congrArg ULift.down h))

private lemma rightAnodyne_diag :
    rightAnodyneExtensions (nerveMap (Functor.diag Indices.{u})) := by
  have : Mono (nerveMap (Functor.diag Indices.{u})) :=
    mono_of_mono_fac (nerve.nerveMap_diag_comp_prodIso_hom _)
  have h : SSet.IsSifted (nerve Indices.{u}) :=
    SSet.IsSifted.of_iso (nerve.asSmallIso.{u} SimplexCategoryᵒᵖ).symm
  exact (isFinal_iff_rightAnodyneExtensions _).1 ((isSifted_nerve_iff _).1 h).2

private lemma nerveMap_lifted_succ :
    nerveMap (lifted.{u} (r + 1)) =
      nerveMap (Functor.diag Indices.{u}) ≫
      nerveMap ((lifted r).prod (𝟭 Indices.{u})) ≫
      nerveMap SimplexCategory.liftedOrdinalSumOp := by
  rw [← Functor.nerveMap_comp, ← Functor.nerveMap_comp, lifted, succ r,
    SimplexCategory.liftedOrdinalSumOp_def]
  -- Both functors lower the input and lift the opposite ordinal sum of its two images.
  rfl

private theorem isFinal_nerveMap_lifted :
    SSet.IsFinal (nerveMap (lifted.{u} r)) := by
  suffices ∀ n : ℕ, SSet.IsFinal (nerveMap (lifted.{u} (n + 1))) by
    cases r with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact this n
  intro n
  induction n with
  | zero =>
    have h : lifted.{u} 1 = 𝟭 _ := by
      rw [lifted, one]
      -- Lowering and lifting an object or a morphism cancels definitionally.
      rfl
    -- Normalize the block count together with its dependent nonzero witness.
    change SSet.IsFinal (nerveMap (lifted.{u} 1))
    rw [h, nerveMap_id]
    exact (rightAnodyneExtensions.id_mem _).isFinal
  | succ n ih =>
    rw [nerveMap_lifted_succ (n + 1)]
    have hi := (isFinal_iff_rightAnodyneExtensions _).1 ih
    rw [rightAnodyne_diag.isFinal_comp_iff,
      (rightAnodyneExtensions.nerveMap_prod_id _ hi).isFinal_comp_iff]
    exact SimplexCategory.isFinal_nerveMap_liftedOrdinalSumOp

/-- The opposite subdivision functor is cofinal on nerves after any universe lift. -/
theorem isFinal_uliftFunctor_map_nerveMap_op :
    SSet.IsFinal (SSet.uliftFunctor.{u}.map (nerveMap (simplexSubdivision r).op)) := by
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
    (rlp_of_isIso _ (nerve.asSmallIso SimplexCategoryᵒᵖ).hom),
    ← nerve.asSmallIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact isFinal_nerveMap_lifted r

/-- The r-fold edgewise subdivision of the opposite simplex category is cofinal on nerves. -/
theorem isFinal_nerveMap_op :
    SSet.IsFinal (nerveMap (simplexSubdivision r).op) := by
  let e := SSet.uliftFunctorTrivial.{0, 0}
  have h := e.hom.naturality (nerveMap (simplexSubdivision r).op)
  rw [Functor.id_map] at h
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
    (rlp_of_isIso _ (e.hom.app (nerve SimplexCategoryᵒᵖ))),
    ← h,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact isFinal_uliftFunctor_map_nerveMap_op r

instance : (simplexSubdivision r).op.Final :=
  Functor.final_of_isFinal_nerveMap _ (isFinal_nerveMap_op r)

open Simplicial

variable {C : SSet.{u}} (Y : SSet.uliftFunctor.obj (nerve SimplexCategoryᵒᵖ) ⟶ C)
  {Z : SSet.uliftFunctor.obj (nerve SimplexCategoryᵒᵖ) ⟶ C}

/-- Restrict cocones on a simplicial diagram to its edgewise subdivision. The equation
`h` allows the subdivided diagram to be given by restriction of a cyclic diagram. -/
noncomputable def restrictCocone
    (h : SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op) ≫ Y = Z) :
    coslice Y ⟶ coslice Z :=
  coslice.map (SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op)) (𝟙 C)
    (by rw [Category.comp_id, h])

variable (h : SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op) ≫ Y = Z)

lemma restrictCocone_def :
    restrictCocone r Y h =
      coslice.map (SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op)) (𝟙 C)
        (by rw [Category.comp_id, h]) := (rfl)

/-- Restriction leaves the vertex of a cocone unchanged. -/
@[reassoc]
lemma restrictCocone_π :
    restrictCocone r Y h ≫ coslice.π Z = coslice.π Y := by
  rw [restrictCocone_def, coslice.map_π, Category.comp_id]

/-- Geometric realization of any simplicial diagram is preserved and reflected by
edgewise subdivision. -/
theorem isColimit_restrictCocone_iff [Quasicategory C] (c : (coslice Y) _⦋0⦌) :
    coslice.IsColimit Z ((restrictCocone r Y h).app _ c) ↔ coslice.IsColimit Y c := by
  rw [restrictCocone_def, coslice.isColimit_map_iff_of_isFinal
    (isFinal_uliftFunctor_map_nerveMap_op r)]

/-- There exists a comparison of a realizing cocone on the subdivision with the
restriction of a realizing cocone on the original diagram. Every such comparison
induces an equivalence on vertices. -/
theorem nonempty_edge_and_isEquivalence_of_isColimit [Quasicategory C]
    {c : (coslice Y) _⦋0⦌} {d : (coslice Z) _⦋0⦌}
    (hc : coslice.IsColimit Y c) (hd : coslice.IsColimit Z d) :
    Nonempty ((coslice Z).Edge d ((restrictCocone r Y h).app _ c)) ∧
      ∀ e : (coslice Z).Edge d ((restrictCocone r Y h).app _ c),
        (e.map (coslice.π Z)).IsEquivalence :=
  ⟨hd.nonempty_edge _, fun e ↦
    (hd.isEquivalence ((isColimit_restrictCocone_iff r Y h c).2 hc) e).map _⟩

variable (X : SSet.uliftFunctor.obj (nerve CyclicCategoryᵒᵖ) ⟶ C)

/-- The simplicial diagram underlying a subdivided cyclic diagram is the subdivision
of its underlying simplicial diagram. -/
lemma nerveMap_fromSimplex_comp_subdivision :
    SSet.uliftFunctor.map (nerveMap (simplexSubdivision r).op) ≫
        SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ X =
      SSet.uliftFunctor.map (nerveMap (CyclicCover.fromSimplex r).op) ≫
        SSet.uliftFunctor.map (nerveMap (CyclicCover.subdivision r).op) ≫ X := by
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.nerveMap_comp, ← Functor.nerveMap_comp]
  have h := congrArg CategoryTheory.Functor.op (CyclicCover.fromSimplex_comp_subdivision r)
  exact congrArg (fun F ↦ SSet.uliftFunctor.map (nerveMap F) ≫ X) h.symm

/-- **Nikolaus–Scholze, Proposition B.19**, underlying comparison. For a cyclic
diagram, comparison edges from a realizing cocone of the subdivision to the restricted
realizing cocone exist and all induce equivalences on vertices. -/
theorem nonempty_edge_and_isEquivalence_of_isColimit_cyclic [Quasicategory C]
    {c : (coslice (SSet.uliftFunctor.map (nerveMap CyclicCategory.fromSimplex.op) ≫ X)) _⦋0⦌}
    {d : (coslice (SSet.uliftFunctor.map (nerveMap (CyclicCover.fromSimplex r).op) ≫
      SSet.uliftFunctor.map (nerveMap (CyclicCover.subdivision r).op) ≫ X)) _⦋0⦌}
    (hc : coslice.IsColimit _ c) (hd : coslice.IsColimit _ d) :
    Nonempty ((coslice _).Edge d
        ((restrictCocone r _ (nerveMap_fromSimplex_comp_subdivision r X)).app _ c)) ∧
      ∀ e : (coslice _).Edge d
        ((restrictCocone r _ (nerveMap_fromSimplex_comp_subdivision r X)).app _ c),
        (e.map (coslice.π _)).IsEquivalence :=
  nonempty_edge_and_isEquivalence_of_isColimit r _
    (nerveMap_fromSimplex_comp_subdivision r X) hc hd

end TauCeti.simplexSubdivision
