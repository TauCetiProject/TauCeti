/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.Topology.Homotopy.CompactApproximation
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation

/-!
# Geometric realization of filtered colimits of simplicial sets

Let `c` be a colimit cocone over a filtered diagram `X : J ⥤ SSet` of simplicial sets. The legs
`|X j| → |c.pt|` of its realization need not be injective, so `|c.pt|` is in general not an
increasing union of copies of the spaces `|X j|`; still, the diagram approximates `|c.pt|` exactly
on compact spaces:

* every continuous map from a compact space `T` to `|c.pt|` factors through some `|X j|`
  (`SSet.exists_toTop_map_comp_eq_of_isColimit`);
* two continuous maps `T → |X j|` which agree in `|c.pt|` agree in some later `|X k|`
  (`SSet.exists_toTop_map_comp_eq_comp_of_isColimit`).

Both follow from two facts about finite simplicial sets: a compact subset of a realization lies in
the realization of a finite subcomplex (`SSet.exists_finite_subcomplex_of_isCompact`), and finite
simplicial sets are finitely presentable, so that a map from one of them to `c.pt` factors through
some `X j`, and two such factorizations agree at a later stage. A map into a realization whose
image lies in the realization of a subcomplex factors through it, since monomorphisms of
simplicial sets realize to closed embeddings (`SSet.exists_toTop_map_comp_eq_of_range_subset`).

Applied to the inclusions of compact subsets, they say that the spaces `|X j|` approximate
`|c.pt|` coherently on compact sets (`SSet.isCoherentCompactApprox_toTop_mapCocone`), so that they
also determine its homotopy groups, at the image of any point of a stage.

Taking for `T` the standard topological simplices shows that the singular simplicial set of the
realization, `X ↦ Sing |X|`, preserves filtered colimits
(`SSet.preservesFilteredColimits_toTop_comp_toSSet`). Hence so does the singular homology of the
realization, with coefficients in any abelian category in which colimits of the given shape are
exact, such as a category of modules
(`SSet.preservesColimitsOfShape_toTop_comp_singularHomology`).

## Main results

* `SSet.exists_toTop_map_comp_eq_of_isColimit` and
  `SSet.exists_toTop_map_comp_eq_comp_of_isColimit`: maps from compact spaces into the
  realization of a filtered colimit come from the diagram, uniquely up to a later stage.
* `SSet.isCoherentCompactApprox_toTop_mapCocone`: the realization of a filtered colimit is
  approximated coherently on compact sets by the realizations of the stages.
* `SSet.modelCategoryQuillen.weakEquivalence_of_isColimit`: weak equivalences of simplicial sets are
  stable under filtered colimits.
* `SSet.preservesFilteredColimits_toTop_comp_toSSet`: `Sing |-|` preserves filtered colimits.
* `SSet.preservesColimitsOfShape_toTop_comp_singularHomology`: singular homology of geometric
  realizations commutes with filtered colimits of simplicial sets.

## References

* A. Hatcher, *Algebraic Topology*, Appendix, Proposition A.1 (compact subsets of CW complexes).
* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, proof of Proposition 3, p. 92.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial AlgebraicTopology

universe u

namespace SSet

variable {J : Type u} [SmallCategory J] {X : J ⥤ SSet.{u}} {c : Cocone X}

/-- **Maps from compact spaces into the realization of a filtered colimit come from the
diagram.** Every continuous map from a compact space to the realization of the colimit of a
filtered diagram of simplicial sets factors through the realization of some member of the
diagram. -/
theorem exists_toTop_map_comp_eq_of_isColimit [IsFiltered J] (hc : IsColimit c) {T : Type*}
    [TopologicalSpace T] [CompactSpace T] (g : C(T, |c.pt|)) :
    ∃ (j : J) (g' : C(T, |X.obj j|)), (toTop.map (c.ι.app j)).hom.comp g' = g := by
  -- The image of `g` lies in a finite subcomplex `A`, whose inclusion factors through a stage.
  obtain ⟨A, hA, hgA⟩ := exists_finite_subcomplex_of_isCompact (isCompact_range g.continuous)
  obtain ⟨g', rfl⟩ := exists_toTop_map_comp_eq_of_range_subset A.ι g hgA
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc A.ι
  refine ⟨j, (toTop.map p).hom.comp g', ?_⟩
  rw [← ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← Functor.map_comp, hp]

/-- **Maps from compact spaces into a filtered diagram are compared at a later stage.** Two
continuous maps from a compact space to the realization of a member `X j` of a filtered diagram of
simplicial sets which agree in the realization of the colimit already agree in the realization of
some later member `X k`. -/
theorem exists_toTop_map_comp_eq_comp_of_isColimit [IsFilteredOrEmpty J] (hc : IsColimit c)
    {T : Type*} [TopologicalSpace T] [CompactSpace T] {j : J} (x y : C(T, |X.obj j|))
    (h : (toTop.map (c.ι.app j)).hom.comp x = (toTop.map (c.ι.app j)).hom.comp y) :
    ∃ (k : J) (f : j ⟶ k),
      (toTop.map (X.map f)).hom.comp x = (toTop.map (X.map f)).hom.comp y := by
  -- `J` is filtered, being nonempty as it contains `j`.
  have : IsFiltered J := { nonempty := ⟨j⟩ }
  -- Both maps factor through the realization of a finite subcomplex `A` of `X j`.
  obtain ⟨A, hA, hxyA⟩ := exists_finite_subcomplex_of_isCompact
    ((isCompact_range x.continuous).union (isCompact_range y.continuous))
  obtain ⟨x', rfl⟩ :=
    exists_toTop_map_comp_eq_of_range_subset A.ι x (Set.subset_union_left.trans hxyA)
  obtain ⟨y', rfl⟩ :=
    exists_toTop_map_comp_eq_of_range_subset A.ι y (Set.subset_union_right.trans hxyA)
  -- The image `B` of `A` in `c.pt` is finite, so its inclusion factors through a stage `X k`, and
  -- the two resulting maps from `A` to the diagram agree at a later stage `X m`.
  let B := Subcomplex.range (A.ι ≫ c.ι.app j)
  let q : (A : SSet.{u}) ⟶ B := Subcomplex.toRange (A.ι ≫ c.ι.app j)
  obtain ⟨k, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc B.ι
  obtain ⟨m, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc A.ι (q ≫ p)
    (by rw [Category.assoc, hp, Subcomplex.toRange_ι])
  -- The maps `|q| ∘ x'` and `|q| ∘ y'` agree after the injective map `|B.ι|`, so they agree.
  have hB (z : C(T, |(A : SSet.{u})|)) : (toTop.map B.ι).hom.comp ((toTop.map q).hom.comp z) =
      (toTop.map (c.ι.app j)).hom.comp ((toTop.map A.ι).hom.comp z) := by
    simp only [← ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← Functor.map_comp, q, B,
      Subcomplex.toRange_ι]
  have hq : (toTop.map q).hom.comp x' = (toTop.map q).hom.comp y' := by
    ext t
    exact (isClosedEmbedding_toTop_map B.ι).injective
      (ContinuousMap.congr_fun ((hB x').trans (h.trans (hB y').symm)) t)
  have hu (z : C(T, |(A : SSet.{u})|)) :
      (toTop.map (X.map u)).hom.comp ((toTop.map A.ι).hom.comp z) =
        (toTop.map (p ≫ X.map v)).hom.comp ((toTop.map q).hom.comp z) := by
    simp only [← ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← Functor.map_comp, huv,
      Category.assoc]
  exact ⟨m, u, by rw [hu, hu, hq]⟩

/-- **The realization of a filtered colimit is approximated coherently by the realizations of the
stages.** For a colimit cocone `c` over a filtered (or empty) diagram of simplicial sets, the
realization of `c` approximates `|c.pt|` coherently on compact sets, with constant homotopies. Hence
the homotopy groups of `|c.pt|` are the colimits of those of the realizations of the stages. -/
theorem isCoherentCompactApprox_toTop_mapCocone [IsFilteredOrEmpty J] (hc : IsColimit c) :
    (toTop.mapCocone c).IsCoherentCompactApprox := by
  refine .of_exists_comp_eq fun j K K' hK hK' hKK' ↦ ?_
  have : IsFiltered J := { nonempty := ⟨j⟩ }
  have := isCompact_iff_compactSpace.1 hK
  have := isCompact_iff_compactSpace.1 hK'
  have hw {a b : J} (φ : a ⟶ b) {T : Type u} [TopologicalSpace T] (z : C(T, |X.obj a|)) :
      (toTop.map (c.ι.app b)).hom.comp ((toTop.map (X.map φ)).hom.comp z) =
        (toTop.map (c.ι.app a)).hom.comp z := by
    rw [← ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← Functor.map_comp, c.w]
  let r : C(K, K') := ⟨hKK'.restrict, (toTop.map (c.ι.app j)).hom.continuous.restrict hKK'⟩
  -- The inclusion of `K'` lifts to a map `e` into a stage `i`, which we push on to a stage `k`
  -- after `j`.
  obtain ⟨i, e, he⟩ := exists_toTop_map_comp_eq_of_isColimit hc (ContinuousMap.subtypeVal K')
  obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i j
  -- On `K`, the lift and the map of the diagram agree in `|c.pt|`, hence in a later stage `m`.
  obtain ⟨m, h, hm⟩ := exists_toTop_map_comp_eq_comp_of_isColimit hc
    ((toTop.map (X.map f)).hom.comp (e.comp r))
    ((toTop.map (X.map g)).hom.comp (ContinuousMap.subtypeVal K)) (by
      rw [hw, hw, ← ContinuousMap.comp_assoc, he]
      -- Both sides send a point of `K` to its image under `|c.ι.app j|`.
      exact ContinuousMap.ext fun _ ↦ rfl)
  refine ⟨m, g ≫ h, (toTop.map (X.map h)).hom.comp ((toTop.map (X.map f)).hom.comp e), ?_, ?_⟩
  · exact (hw h _).trans ((hw f e).trans he)
  · rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
    refine hm.trans ?_
    rw [Functor.comp_map, X.map_comp, toTop.map_comp, TopCat.hom_comp, ContinuousMap.comp_assoc]

open HomotopicalAlgebra modelCategoryQuillen in
/-- **Weak equivalences of simplicial sets are stable under filtered colimits.** Let `α : X ⟶ Y` be
a natural transformation of filtered (or empty) diagrams of simplicial sets whose components are
weak equivalences. Then the induced map `φ` of the colimits is a weak equivalence. -/
theorem modelCategoryQuillen.weakEquivalence_of_isColimit [IsFilteredOrEmpty J] {Y : J ⥤ SSet.{u}}
    {d : Cocone Y} (hc : IsColimit c) (hd : IsColimit d) (α : X ⟶ Y)
    [hα : ∀ j, WeakEquivalence (α.app j)] {φ : c.pt ⟶ d.pt}
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) : WeakEquivalence φ := by
  obtain _ | _ := isEmpty_or_nonempty J
  · -- The colimits of the empty diagrams are initial.
    have : IsIso φ := isIso_of_isInitial (isColimitEquivIsInitialOfIsEmpty _ c hc)
      (isColimitEquivIsInitialOfIsEmpty _ d hd) φ
    infer_instance
  rw [weakEquivalence_iff]
  refine (isCoherentCompactApprox_toTop_mapCocone hc).isWeakHomotopyEquivalence_of_natTrans
    (isCoherentCompactApprox_toTop_mapCocone hd) (α := Functor.whiskerRight α toTop)
    (φ := toTop.map φ) (fun j ↦ (weakEquivalence_iff _).1 (hα j)) fun j ↦ ?_
  -- The legs of `toTop.mapCocone c` are the realizations of those of `c`.
  exact (toTop.map_comp _ _).symm.trans ((congrArg toTop.map (w j)).trans (toTop.map_comp _ _))

/-- **The singular simplicial set of the realization preserves filtered colimits.** The functor
`X ↦ Sing |X|` from simplicial sets to simplicial sets preserves filtered colimits. -/
instance preservesFilteredColimits_toTop_comp_toSSet :
    PreservesFilteredColimits (toTop.{u} ⋙ TopCat.toSSet.{u}) where
  preserves_filtered_colimits _ _ _ := ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨by
    -- Singular `n`-simplices are maps from the compact standard simplex.
    refine evaluationJointlyReflectsColimits _ fun n ↦
      Types.FilteredColimit.isColimitOf' _ _ (fun σ ↦ ?_) (fun j x y hxy ↦ ?_)
    · obtain ⟨j, g, hg⟩ :=
        exists_toTop_map_comp_eq_of_isColimit hc ((toTop.obj c.pt).toSSetObjEquiv n σ)
      refine ⟨j, ((toTop.obj _).toSSetObjEquiv n).symm g, ?_⟩
      apply ((toTop.obj c.pt).toSSetObjEquiv n).injective
      simp only [Functor.mapCocone_pt, Functor.comp_obj, evaluation_obj_obj,
        Functor.mapCocone_ι_app, Functor.comp_map, evaluation_obj_map, Functor.const_obj_obj,
        TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm, hg, Equiv.symm_apply_apply]
    · obtain ⟨k, f, hf⟩ := exists_toTop_map_comp_eq_comp_of_isColimit hc
        ((toTop.obj _).toSSetObjEquiv n x) ((toTop.obj _).toSSetObjEquiv n y)
        (by simpa only [Functor.const_obj_obj, Functor.mapCocone_pt, Functor.comp_obj,
          evaluation_obj_obj, Functor.mapCocone_ι_app, Functor.comp_map, evaluation_obj_map,
          TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] using
          congrArg ((toTop.obj c.pt).toSSetObjEquiv n) hxy)
      refine ⟨k, f, ((toTop.obj _).toSSetObjEquiv n).injective ?_⟩
      simpa only [Functor.comp_map, Functor.comp_obj, evaluation_obj_map, evaluation_obj_obj,
        TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] using hf⟩⟩⟩

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ)

/-- **Singular homology of realizations commutes with filtered colimits.** For a small filtered
category `J` whose colimits are exact in an abelian category `C`, the `n`-th singular homology
`Hₙ(|X|; R)` of the realization of a simplicial set, with coefficients in `R : C`, preserves
colimits of shape `J`. -/
instance preservesColimitsOfShape_toTop_comp_singularHomology [IsFiltered J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (toTop.{u} ⋙ (singularHomologyFunctor C n).obj R) :=
  -- `Hₙ(|X|; R)` is the homology of the simplicial chains of `Sing |X|` with coefficients in `R`,
  -- by definition of `singularHomologyFunctor`.
  inferInstanceAs (PreservesColimitsOfShape J ((toTop ⋙ TopCat.toSSet) ⋙
    (SSet.chainComplexFunctor C).obj R ⋙ HomologicalComplex.homologyFunctor C _ n))

end SSet
