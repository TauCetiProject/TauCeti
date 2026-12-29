/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# The product Thom pair in a normal chart

A chart flattening a support onto the zero-normal plane identifies its chart ball,
relative to the complement of the support, with the product Thom pair when the
coordinate ball has positive radius, lies in the chart target, and is centred on the
zero-normal plane. The identification uses radial compression into the coordinate ball
and the inverse chart. Relative singular homology of the chart ball is then identified
with that of the normal fibre by contracting the tangential vector-space factor. The two
comparison maps are characterized by the radial chart and the fibre projection/inclusion;
this does not yet compare orientation generators or prove ambient purity. Normal projection
also factors through a common transverse slice in overlapping charts, and commutes
with restriction to smaller subsets.

## References

* Adapted from [HodgeConjecture, NormalProjectionOverlap](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalProjectionOverlap.lean).
* Adapted from [HodgeConjecture, FlattenedSupport](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean).
-/

public section

noncomputable section

open CategoryTheory Set Metric

universe u

namespace OpenPartialHomeomorph

variable {M E F : Type u} [TopologicalSpace M]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  (e : OpenPartialHomeomorph M (E × F)) {b : M} {r : ℝ}
  (hr : 0 < r) (hball : ball (e b) r ⊆ e.target)

/-- If a chart sends the support within the chart ball to the zero-normal plane and its centre
lies in that plane, radial compression followed by the inverse chart identifies the product
Thom pair with the chart ball relative to the complement of the support. -/
def chartBallProdThomPairIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) :
    TauCeti.prodThomPair E F ≅ TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ :=
  TopPair.ofSubsetIso (chartBallRadialHomeomorph e hr hball) fun v ↦ by
    have hcoord := hS _ (chartBallRadialHomeomorph e hr hball v).property
    rw [chartBallRadialHomeomorph_coordinates, univBall_apply hr, vadd_eq_add] at hcoord
    have hscalar : r / Real.sqrt (1 + ‖v‖ ^ 2) ≠ 0 := by positivity
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, hcoord, Prod.snd_add, hzero,
      add_zero]
    -- Scalar multiplication on the product acts coordinatewise.
    change v.2 ≠ 0 ↔ (r / Real.sqrt (1 + ‖v‖ ^ 2)) • v.2 ≠ 0
    simp [hscalar]

/-- On the ambient space the Thom pair isomorphism is radial compression followed by the
inverse chart. -/
@[simp] lemma chartBallProdThomPairIso_hom_fst_apply {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (v : E × F) :
    (show e.chartBall b r from
      TopPair.Hom.fst (chartBallProdThomPairIso e hr hball hzero hS).hom v).val =
      e.symm (univBall (e b) r v) := by
  unfold chartBallProdThomPairIso
  rw [TopPair.ofSubsetIso_hom]
  -- The domain and codomain are bundled topological spaces; `erw` sees through these wrappers.
  erw [TopPair.ofSubsetMap_fst_apply]
  exact coe_chartBallRadialHomeomorph_apply e hr hball v

section Homology

universe v w

variable {C : Type v} [CategoryTheory.Category.{w} C]
  [CategoryTheory.Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C]
  (R : C)

/-- The relative homology of a flattened chart ball is the local homology of its normal
fibre. This contracts the tangential vector space after applying the inverse radial chart;
it does not identify a chosen generator with the complex orientation. -/
def chartBallNormalSingularHomologyIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ).singularHomology R n ≅
      (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomology R n :=
  TopPair.singularHomologyMapIso R (chartBallProdThomPairIso e hr hball hzero hS).symm n ≪≫
    TauCeti.prodThomPairSndSingularHomologyIso F R (0 : E) n

/-- The forward comparison is induced by inverse radial chart coordinates followed by
normal projection. -/
@[simp] lemma chartBallNormalSingularHomologyIso_hom {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularHomologyIso e hr hball R hzero hS n).hom =
      TopPair.singularHomologyMap
        ((chartBallProdThomPairIso e hr hball hzero hS).inv ≫
          TauCeti.prodThomPairSnd E F) R n := by
  simp only [chartBallNormalSingularHomologyIso, Iso.trans_hom,
    TopPair.singularHomologyMapIso_hom, Iso.symm_hom,
    TauCeti.prodThomPairSndSingularHomologyIso_hom, TopPair.singularHomologyMap_comp]

/-- The inverse comparison is induced by inclusion of the normal fibre over zero followed
by the radial chart. -/
@[simp] lemma chartBallNormalSingularHomologyIso_inv {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularHomologyIso e hr hball R hzero hS n).inv =
      TopPair.singularHomologyMap
        (TauCeti.prodThomPairFiberMap F (0 : E) ≫
          (chartBallProdThomPairIso e hr hball hzero hS).hom) R n := by
  simp only [chartBallNormalSingularHomologyIso, Iso.trans_inv,
    TopPair.singularHomologyMapIso_inv, Iso.symm_inv,
    TauCeti.prodThomPairSndSingularHomologyIso_inv, TopPair.singularHomologyMap_comp]

end Homology

section Overlap

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [Zero B]
  (e₀ : OpenPartialHomeomorph M (A × B)) (S : Set M) (W : Set M) (hW : W ⊆ e₀.source)
  (hS : ∀ x ∈ W, x ∈ S ↔ (e₀ x).2 = 0)

/-- Normal projection on a subset of the chart source, as a map of pairs. -/
def chartNormalProjectionPair (hS₀ : ∀ x ∈ W, (e₀ x).2 = 0 → x ∈ S) :
    TopPair.ofSubset (X := TopCat.of W) {x | x.val ∉ S} ⟶
      TopPair.ofSubset (X := TopCat.of B) ({0}ᶜ : Set B) := by
  have hc : Continuous (fun x : W ↦ (e₀ x.val).2) :=
    (e₀.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ hW x.property)).snd
  exact TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hc⟩) fun x hx hz ↦
    hx (hS₀ x.val x.property hz)

/-- The inclusion of a normal slice into the chart subset, provided the slice lies in it. -/
def chartNormalFiberPair (hS₁ : ∀ x ∈ W, x ∈ S → (e₀ x).2 = 0) (a : A) (V : Set B)
    (hV : ∀ v ∈ V, (a, v) ∈ e₀.target ∧ e₀.symm (a, v) ∈ W) :
    TopPair.ofSubset (X := TopCat.of V) {v | v.val ≠ 0} ⟶
      TopPair.ofSubset (X := TopCat.of W) {x | x.val ∉ S} := by
  have hc : Continuous (fun v : V ↦ e₀.symm (a, v.val)) :=
    e₀.symm.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtypeVal) (fun v ↦ (hV v.val v.property).1)
  refine TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun v : V ↦ ⟨e₀.symm (a, v.val), (hV v.val v.property).2⟩, hc.subtype_mk _⟩) ?_
  intro v hv hs
  have hz := hS₁ _ (hV v.val v.property).2 hs
  rw [e₀.right_inv (hV v.val v.property).1] at hz
  exact hv hz

/-- Inclusion of a punctured normal neighborhood into the full normal pair. -/
def normalNeighborhoodPairMap (V : Set B) :
    TopPair.ofSubset (X := TopCat.of V) {v | v.val ≠ 0} ⟶
      TopPair.ofSubset (X := TopCat.of B) ({0}ᶜ : Set B) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (fun _ hv ↦ hv)

/-- Projecting a slice through its own chart gives the inclusion of the normal neighborhood. -/
theorem chartNormalFiberPair_comp_projection (a : A) (V : Set B)
    (hV : ∀ v ∈ V, (a, v) ∈ e₀.target ∧ e₀.symm (a, v) ∈ W) :
    chartNormalFiberPair e₀ S W (fun x hx ↦ (hS x hx).1) a V hV ≫
      chartNormalProjectionPair e₀ S W hW (fun x hx ↦ (hS x hx).2) =
      normalNeighborhoodPairMap V := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp]
  dsimp only [chartNormalFiberPair, chartNormalProjectionPair, normalNeighborhoodPairMap]
  erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro v
  erw [TopCat.comp_app]
  exact congrArg Prod.snd (e₀.right_inv (hV v.val v.property).1)

/-- In another chart the same slice projects by the transverse coordinate transition. -/
theorem chartNormalFiberPair_comp_otherProjection
    (hS₁ : ∀ x ∈ W, x ∈ S → (e₀ x).2 = 0)
    {A' : Type u} [TopologicalSpace A'] (e₀' : OpenPartialHomeomorph M (A' × B))
    (hW' : W ⊆ e₀'.source)
    (hS' : ∀ x ∈ W, (e₀' x).2 = 0 → x ∈ S)
    (a : A) (V : Set B) (hV : ∀ v ∈ V, (a, v) ∈ e₀.target ∧ e₀.symm (a, v) ∈ W) :
    TopPair.Hom.fst
      (chartNormalFiberPair e₀ S W hS₁ a V hV ≫
        chartNormalProjectionPair e₀' S W hW' hS') =
      TopCat.ofHom ⟨fun v : V ↦ (e₀' (e₀.symm (a, v.val))).2,
        (e₀'.continuousOn.comp_continuous
          (e₀.symm.continuousOn.comp_continuous
            (continuous_const.prodMk continuous_subtypeVal) (fun v ↦ (hV v.val v.property).1))
          (fun v ↦ hW' (hV v.val v.property).2)).snd⟩ := by
  rw [TopPair.Hom.fst_comp]
  unfold chartNormalFiberPair chartNormalProjectionPair
  erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro v
  erw [TopCat.comp_app]

/-- Normal projections commute with restriction to a smaller chart subset. -/
theorem chartNormalProjectionPair_restrict (hS₀ : ∀ x ∈ W, (e₀ x).2 = 0 → x ∈ S)
    (W' : Set M) (hWW' : W' ⊆ W) :
    TopPair.ofSubsetMap
        (TopCat.ofHom ⟨Set.inclusion hWW', continuous_inclusion hWW'⟩)
        (fun _ hx ↦ hx) ≫ chartNormalProjectionPair e₀ S W hW hS₀ =
      chartNormalProjectionPair e₀ S W' (hWW'.trans hW)
        (fun x hx hz ↦ hS₀ x (hWW' hx) hz) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp]
  unfold chartNormalProjectionPair
  erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro v
  erw [TopCat.comp_app]

end Overlap

end OpenPartialHomeomorph
