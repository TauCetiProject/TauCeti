/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.CategoryTheory.Abelian.DiagramLemmas.Braid
public import TauCeti.Topology.Category.TopTriple

/-!
# The long exact sequence of a triple for a homology pretheory

Let `HP` be a homology pretheory (`TopPair.HomologyPretheory`) with the long exact sequence of
pairs (`TopPair.HomologyPretheory.HasPairSequence`). For a triple `B ⊆ A ⊆ X` of topological
spaces (`TauCeti.TopTriple`), the relative groups of the three pairs `(A, B)`, `(X, B)` and
`(X, A)` form the long exact sequence of the triple

`⋯ ⟶ Hᵢ(A, B) ⟶ Hᵢ(X, B) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A, B) ⟶ Hⱼ(X, B) ⟶ ⋯` (for `c.Rel i j`).

The first two maps are induced by the maps of pairs `(A, B) ⟶ (X, B) ⟶ (X, A)`. The connecting
morphism `HP.tripleδ i j` is the boundary `Hᵢ(X, A) ⟶ Hⱼ(A)` of the pair `(X, A)` followed by
the map `Hⱼ(A) ⟶ Hⱼ(A, B)`; it is natural in the triple, and morphisms of homology pretheories
commute with it.

Exactness is derived from the exactness axiom for the three pairs by the braid lemma, in any abelian
coefficient category. When `i` has no successor in the complex shape, the sequence ends with the
epimorphism `Hᵢ(X, B) ⟶ Hᵢ(X, A)`. Since the coefficient category is arbitrary, the results also
apply to a pretheory valued in an opposite category `Dᵒᵖ`, whose functors are contravariant in the
pair: read in `D`, they give the long exact sequence of a triple in cohomology.

## Main declarations

* `TopPair.HomologyPretheory.tripleδ`: the connecting morphism `Hᵢ(X, A) ⟶ Hⱼ(A, B)` of a
  triple, as a natural transformation.
* `TopPair.HomologyPretheory.Hom.tripleδ_comm`: morphisms of homology pretheories commute with
  the connecting morphisms of triples.
* `TopPair.HomologyPretheory.exact_triple_total`, `exact_triple_outer`, `exact_triple_inner`:
  exactness of the sequence of a triple at `Hᵢ(X, B)`, at `Hᵢ(X, A)` and at `Hⱼ(A, B)`.
* `TopPair.HomologyPretheory.epi_map_totalToOuter_of_not_rel`: the sequence ends with an
  epimorphism.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 10.
-/

public section

open CategoryTheory Limits ComposableArrows TauCeti TauCeti.TopTriple

universe u

namespace TopPair.HomologyPretheory

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

section HasZeroMorphisms

variable [HasZeroMorphisms C] (HP : HomologyPretheory.{u} C c)

/-- The boundary `Hᵢ(X, A) ⟶ Hⱼ(A)` of a pair, with its target written as the homology of the
subspace `X.snd`, so that it composes with maps out of `Hⱼ(A)` up to reducible unfolding. -/
private def pairδ (i j : ι) (X : TopPair.{u}) : (HP.Hₚ i).obj X ⟶ (HP.H j).obj X.snd :=
  (HP.δ i j).app X

@[reassoc]
private lemma map_comp_pairδ (i j : ι) {X Y : TopPair.{u}} (f : X ⟶ Y) :
    (HP.Hₚ i).map f ≫ HP.pairδ i j Y = HP.pairδ i j X ≫ (HP.H j).map (Hom.snd f) :=
  (HP.δ i j).naturality f

/-- The connecting morphism `Hᵢ(X, A) ⟶ Hⱼ(A, B)` of the long exact sequence of a triple
`(X, A, B)`: the boundary `Hᵢ(X, A) ⟶ Hⱼ(A)` of the pair `(X, A)` followed by the map
`Hⱼ(A) ⟶ Hⱼ(A, B)`. -/
def tripleδ (i j : ι) : outerPair ⋙ HP.Hₚ i ⟶ innerPair ⋙ HP.Hₚ j where
  app T := HP.pairδ i j (outerPair.obj T) ≫ HP.hFstToHₚ j (innerPair.obj T)
  naturality T T' φ := by
    have hn := HP.hFstToHₚ_naturality (innerPair.map φ) j
    erw [innerPair_map_fst] at hn
    dsimp only [CategoryTheory.Functor.comp_map]
    erw [map_comp_pairδ_assoc, outerPair_map_snd]
    simpa only [Category.assoc] using
      congrArg (HP.pairδ i j (outerPair.obj T) ≫ ·) hn.symm


private lemma tripleδ_app' (i j : ι) (T : TopTriple.{u}) :
    (HP.tripleδ i j).app T = HP.pairδ i j (outerPair.obj T) ≫ HP.hFstToHₚ j (innerPair.obj T) := by
  rw [tripleδ.eq_def]

/-- The connecting morphism of a triple is the boundary of the pair `(X, A)` followed by the map
`Hⱼ(A) ⟶ Hⱼ(A, B)`. -/
lemma tripleδ_app (i j : ι) (T : TopTriple.{u}) :
    (HP.tripleδ i j).app T =
      (HP.δ i j).app (outerPair.obj T) ≫ HP.hFstToHₚ j (innerPair.obj T) :=
  HP.tripleδ_app' i j T

/-- The connecting morphism of a triple vanishes unless `c.Rel i j`. -/
lemma shape_tripleδ (i j : ι) (h : ¬ c.Rel i j) : HP.tripleδ i j = 0 := by
  ext T
  have : HP.pairδ i j (outerPair.obj T) = 0 := by
    rw [pairδ, HP.shape_δ i j h]
    exact zero_app _ _ _
  rw [tripleδ_app', this, zero_comp]
  exact (zero_app (outerPair ⋙ HP.Hₚ i) (innerPair ⋙ HP.Hₚ j) T).symm

/-- A morphism of homology pretheories commutes with the connecting morphisms of triples. -/
@[reassoc]
lemma Hom.tripleδ_comm {HP' : HomologyPretheory.{u} C c} (f : HP ⟶ HP') (i j : ι)
    (T : TopTriple.{u}) :
    (HP.tripleδ i j).app T ≫ (f.homₚ j).app (innerPair.obj T) =
      (f.homₚ i).app (outerPair.obj T) ≫ (HP'.tripleδ i j).app T := by
  have h : HP.pairδ i j (outerPair.obj T) ≫ (f.hom j).app T.snd =
      (f.homₚ i).app (outerPair.obj T) ≫ HP'.pairδ i j (outerPair.obj T) :=
    Hom.w_app f i j (outerPair.obj T)
  rw [tripleδ_app', tripleδ_app', Category.assoc, Hom.hFstToHₚ_comm, reassoc_of% h]

/-! The commutative squares of the braid formed by the sequences of the three pairs. -/

private lemma hFstToHₚ_comp_map_innerToTotal (i : ι) (T : TopTriple.{u}) :
    HP.hFstToHₚ i (innerPair.obj T) ≫ (HP.Hₚ i).map (innerToTotal.app T) =
      (HP.H i).map T.outerMap ≫ HP.hFstToHₚ i (totalPair.obj T) := by
  rw [hFstToHₚ_naturality, innerToTotal_app_fst]

private lemma hFstToHₚ_comp_map_totalToOuter (i : ι) (T : TopTriple.{u}) :
    HP.hFstToHₚ i (totalPair.obj T) ≫ (HP.Hₚ i).map (totalToOuter.app T) =
      HP.hFstToHₚ i (outerPair.obj T) := by
  have h := HP.hFstToHₚ_naturality (totalToOuter.app T) i
  rwa [totalToOuter_app_fst, CategoryTheory.Functor.map_id, Category.id_comp] at h

private lemma map_innerToTotal_comp_pairδ (i j : ι) (T : TopTriple.{u}) :
    (HP.Hₚ i).map (innerToTotal.app T) ≫ HP.pairδ i j (totalPair.obj T) =
      HP.pairδ i j (innerPair.obj T) := by
  have h := HP.map_comp_pairδ i j (innerToTotal.app T)
  rwa [innerToTotal_app_snd, CategoryTheory.Functor.map_id, Category.comp_id] at h

private lemma map_totalToOuter_comp_pairδ (i j : ι) (T : TopTriple.{u}) :
    (HP.Hₚ i).map (totalToOuter.app T) ≫ HP.pairδ i j (outerPair.obj T) =
      HP.pairδ i j (totalPair.obj T) ≫ (HP.H j).map T.innerMap := by
  rw [map_comp_pairδ, totalToOuter_app_snd]

private lemma map_innerMap_comp_map_outerMap (i : ι) (T : TopTriple.{u}) :
    (HP.H i).map T.innerMap ≫ (HP.H i).map T.outerMap = (HP.H i).map T.totalMap := by
  rw [← CategoryTheory.Functor.map_comp, T.innerMap_comp_outerMap]

variable [HP.HasPairSequence]

/-- The maps `Hᵢ(X, B) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A, B)` of a triple compose to zero. -/
@[reassoc (attr := simp)]
lemma map_totalToOuter_comp_tripleδ (i j : ι) (T : TopTriple.{u}) :
    (HP.Hₚ i).map (totalToOuter.app T) ≫ (HP.tripleδ i j).app T = 0 := by
  have h : (HP.H j).map T.innerMap ≫ HP.hFstToHₚ j (innerPair.obj T) = 0 :=
    (HP.exact_fst (innerPair.obj T) j).toIsComplex.zero 0
  rw [tripleδ_app', ← Category.assoc, map_totalToOuter_comp_pairδ, Category.assoc, h, comp_zero]

/-- The maps `Hᵢ(X, A) ⟶ Hⱼ(A, B) ⟶ Hⱼ(X, B)` of a triple compose to zero. -/
@[reassoc (attr := simp)]
lemma tripleδ_comp_map_innerToTotal (i j : ι) (T : TopTriple.{u}) :
    (HP.tripleδ i j).app T ≫ (HP.Hₚ j).map (innerToTotal.app T) = 0 := by
  by_cases hij : c.Rel i j
  · have h : HP.pairδ i j (outerPair.obj T) ≫ (HP.H j).map T.outerMap = 0 :=
      (HP.exact_snd (outerPair.obj T) i j hij).toIsComplex.zero 0
    rw [tripleδ_app', Category.assoc, hFstToHₚ_comp_map_innerToTotal, ← Category.assoc, h,
      zero_comp]
  · simp [HP.shape_tripleδ i j hij]

/-- When `i` has no successor in the complex shape, the sequence of a triple ends with the
epimorphism `Hᵢ(X, B) ⟶ Hᵢ(X, A)`. -/
theorem epi_map_totalToOuter_of_not_rel (i : ι) (hi : ∀ j, ¬ c.Rel i j) (T : TopTriple.{u}) :
    Epi ((HP.Hₚ i).map (totalToOuter.app T)) := by
  have := HP.epi_hFstToHₚ_of_not_rel i hi (outerPair.obj T)
  exact epi_of_epi_fac (HP.hFstToHₚ_comp_map_totalToOuter i T)

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] (HP : HomologyPretheory.{u} C c) [HP.HasPairSequence]

/-- The maps `Hᵢ(A, B) ⟶ Hᵢ(X, B) ⟶ Hᵢ(X, A)` of a triple compose to zero: their composite
factors through the relative group `Hᵢ(A, A)`, which vanishes. -/
@[reassoc (attr := simp)]
lemma map_innerToTotal_comp_map_totalToOuter (i : ι) (T : TopTriple.{u}) :
    (HP.Hₚ i).map (innerToTotal.app T) ≫ (HP.Hₚ i).map (totalToOuter.app T) = 0 := by
  have h : innerToTotal.app T ≫ totalToOuter.app T =
      (TopPair.ofHom (𝟙 T.snd) T.innerMap : innerPair.obj T ⟶ diag.obj T.snd) ≫
        (TopPair.ofHom T.outerMap (𝟙 T.snd) : diag.obj T.snd ⟶ outerPair.obj T) :=
    MorphismProperty.Arrow.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso (diag.obj T.snd).map := inferInstanceAs (IsIso (𝟙 T.snd))
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp,
    (HP.isZero_Hₚ_of_isIso_map i (diag.obj T.snd)).eq_of_tgt
    ((HP.Hₚ i).map _) 0, zero_comp]

end Preadditive

section Abelian

open ZeroObject

variable [Abelian C] (HP : HomologyPretheory.{u} C c) [HP.HasPairSequence]

/-- Exactness of the sequence of a triple at `Hᵢ(X, B)`:
`Hᵢ(A, B) ⟶ Hᵢ(X, B) ⟶ Hᵢ(X, A)` is exact. -/
theorem exact_triple_total (i : ι) (T : TopTriple.{u}) :
    (mk₂ ((HP.Hₚ i).map (innerToTotal.app T)) ((HP.Hₚ i).map (totalToOuter.app T))).Exact := by
  obtain ⟨j, hij⟩ | hi := em (∃ j, c.Rel i j)
  · exact Abelian.exact_of_braid (HP.map_innerToTotal_comp_map_totalToOuter i T)
      (HP.hFstToHₚ_comp_map_innerToTotal i T) (HP.hFstToHₚ_comp_map_totalToOuter i T)
      (HP.map_innerToTotal_comp_pairδ i j T) (HP.map_totalToOuter_comp_pairδ i j T)
      (HP.exact_snd (innerPair.obj T) i j hij) (HP.exact_pair (totalPair.obj T) i j hij)
      (HP.exact_fst (outerPair.obj T) i)
  · -- The terms `Hⱼ` of the braid are replaced by zero.
    push Not at hi
    have := HP.epi_hFstToHₚ_of_not_rel i hi (totalPair.obj T)
    exact Abelian.exact_of_braid (a := 0) (b := 0) (c := (0 : (0 : C) ⟶ 0)) (d := 0)
      (HP.map_innerToTotal_comp_map_totalToOuter i T)
      (HP.hFstToHₚ_comp_map_innerToTotal i T) (HP.hFstToHₚ_comp_map_totalToOuter i T)
      comp_zero (comp_zero.trans comp_zero.symm)
      (exact₂_mk _ comp_zero (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)))
      (exact₂_mk _ comp_zero ((ShortComplex.exact_iff_epi _ rfl).2 this))
      (HP.exact_fst (outerPair.obj T) i)

/-- Exactness of the sequence of a triple at `Hᵢ(X, A)`:
`Hᵢ(X, B) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A, B)` is exact for `c.Rel i j`. -/
theorem exact_triple_outer (i j : ι) (hij : c.Rel i j) (T : TopTriple.{u}) :
    (mk₂ ((HP.Hₚ i).map (totalToOuter.app T)) ((HP.tripleδ i j).app T)).Exact := by
  rw [tripleδ_app']
  exact Abelian.exact_comp_right_of_braid (HP.hFstToHₚ_comp_map_totalToOuter i T)
    (HP.map_totalToOuter_comp_pairδ i j T) (HP.map_innerMap_comp_map_outerMap j T)
    ((HP.exact_snd (outerPair.obj T) i j hij).toIsComplex.zero 0)
    (HP.exact_fst (innerPair.obj T) j) (HP.exact_snd (totalPair.obj T) i j hij)
    (HP.exact_pair (outerPair.obj T) i j hij)

/-- Exactness of the sequence of a triple at `Hⱼ(A, B)`:
`Hᵢ(X, A) ⟶ Hⱼ(A, B) ⟶ Hⱼ(X, B)` is exact for `c.Rel i j`. -/
theorem exact_triple_inner (i j : ι) (hij : c.Rel i j) (T : TopTriple.{u}) :
    (mk₂ ((HP.tripleδ i j).app T) ((HP.Hₚ j).map (innerToTotal.app T))).Exact := by
  rw [tripleδ_app']
  obtain ⟨k, hjk⟩ | hj := em (∃ k, c.Rel j k)
  · exact Abelian.exact_comp_left_of_braid (HP.map_innerToTotal_comp_pairδ j k T)
      (HP.hFstToHₚ_comp_map_innerToTotal j T) (HP.map_innerMap_comp_map_outerMap j T)
      ((HP.exact_fst (innerPair.obj T) j).toIsComplex.zero 0)
      (HP.exact_snd (outerPair.obj T) i j hij) (HP.exact_fst (totalPair.obj T) j)
      (HP.exact_pair (innerPair.obj T) j k hjk)
  · -- The next term of the braid is replaced by zero.
    push Not at hj
    have := HP.epi_hFstToHₚ_of_not_rel j hj (innerPair.obj T)
    exact Abelian.exact_comp_left_of_braid (a := 0) (b := (0 : _ ⟶ (0 : C))) comp_zero
      (HP.hFstToHₚ_comp_map_innerToTotal j T) (HP.map_innerMap_comp_map_outerMap j T)
      ((HP.exact_fst (innerPair.obj T) j).toIsComplex.zero 0)
      (HP.exact_snd (outerPair.obj T) i j hij) (HP.exact_fst (totalPair.obj T) j)
      (exact₂_mk _ comp_zero ((ShortComplex.exact_iff_epi _ rfl).2 this))

end Abelian

end TopPair.HomologyPretheory
