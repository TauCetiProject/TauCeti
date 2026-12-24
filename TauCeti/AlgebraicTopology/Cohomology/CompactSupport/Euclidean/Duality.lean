/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Euclidean
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.Analysis.Convex.Topology

/-!
# Poincaré duality for a vector space and its star-convex open subsets

Let `F` be a finite-dimensional real normed space of dimension `d`, let `G` be a module free of rank
one over a commutative ring `Λ`, and let `L` be a `Λ`-module. Let `j : U → F` be an open embedding
whose image is star-convex, and let `μ` be a compatible family of classes `μ_K ∈ H_d(U, U ∖ K; G)`,
for `K ⊆ U` compact, whose classes at the points of `U` generate the local homology
(`TauCeti.RelativeClassFamily.IsGenerating`). Then the duality map
`D_U : Hᵖ_c(U; G, L) ⟶ H_q(U; L)`, `p + q = d` (`TauCeti.RelativeClassFamily.dualityMap`), is
bijective (`TauCeti.RelativeClassFamily.bijective_dualityMap_of_starConvex`). In particular the
duality map of `F` itself is bijective, and so is the duality map of every open subset of `F`
embedded with convex image (`TauCeti.RelativeClassFamily.bijective_dualityMap_of_convex`). These are
the case `M = ℝⁿ` of Hatcher's proof of Poincaré duality for noncompact manifolds (Theorem 3.35) and
the convex step of its induction (Lemma 3.36), from which Poincaré duality for every manifold with a
generating family follows (`TauCeti.RelativeClassFamily.IsGenerating.bijective_dualityMap`).

For empty `U` both groups vanish. Otherwise the image of `j` is star-convex about one of its points
`y`, so `U` and `F` are contractible and `j_* : H_q(U; L) ⟶ H_q(F; L)` is bijective
(`TauCeti.isIso_singularHomologyFunctor_map_of_contractibleSpace`). The star hulls about `y` of the
images of compact subsets of `U` stay in the image of `j`, so their preimages are cofinal among the
compact subsets of `U`. Along such a preimage `K`, naturality of the cap product compares capping
with `μ_K` to capping with its image `j_* μ_K ∈ H_d(F, F ∖ j(K); G)`. This class restricts to a
generator of the local homology at `y`, since `μ` is generating, and `j(K)` is a nonempty compact
set star-convex about `y`, so capping with it is bijective
(`TauCeti.bijective_singularCapWith_of_starConvex`). The cofinality criterion
`TauCeti.RelativeClassFamily.bijective_dualityMap_of_cofinal` concludes.

## Main results

* `TauCeti.RelativeClassFamily.bijective_dualityMap_of_starConvex`: Poincaré duality for an
  open subset of a finite-dimensional real normed space, embedded with star-convex image.
* `TauCeti.RelativeClassFamily.bijective_dualityMap_of_convex`: Poincaré duality for an open
  subset embedded with convex image.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, the proof of Theorem 3.35: the case `M = ℝⁿ` and the convex open sets of
  Lemma 3.36.
-/

public section

noncomputable section

open CategoryTheory Module TopologicalSpace Topology Set

namespace TauCeti

universe w

namespace RelativeClassFamily

/-- An open embedding `j` carries the class of a generating family along `K` to a class that
restricts to a generator of the local homology at `j u`, for `u ∈ K`. -/
private theorem IsGenerating.span_localHomologyRestriction_localHomologyMap {Λ : Type w} [Ring Λ]
    {G : ModuleCat.{w} Λ} {F U : Type w} [TopologicalSpace F] [T1Space F] [TopologicalSpace U]
    {d : ℕ} {μ : RelativeClassFamily G U d} (hμ : μ.IsGenerating) {j : C(U, F)}
    (hj : IsOpenEmbedding j) {K : Compacts U} {T : Set F} {u : U} (hu : u ∈ K) (hT : j ⁻¹' T ⊆ K)
    (huT : j u ∈ T) :
    Submodule.span Λ {(localHomologyRestriction G (singleton_subset_iff.2 huT) d
      (localHomologyMap G j hT d (μ K)))} = ⊤ := by
  have hx : j ⁻¹' {j u} ⊆ {u} := fun v hv ↦ hj.injective hv
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding G j hj (a := u) rfl hx d
  let E := (asIso (localHomologyMap (A := ModuleCat.{w} Λ) G j hx d)).toLinearEquiv
  -- The restriction to `j u` is the image of the class of `μ` at `u`.
  have hc := ConcreteCategory.congr_hom
    ((localHomologyMap_comp_localHomologyRestriction G j (singleton_subset_iff.2 huT)
      hT d).trans (localHomologyRestriction_comp_localHomologyMap G j
        (singleton_subset_iff.2 hu) hx d).symm) (μ K)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    μ.localHomologyRestriction_apply (K := {u}) (singleton_subset_iff.2 hu)] at hc
  rw [hc]
  exact E.span_singleton_apply_eq_top_iff.2 (isGenerating_iff.1 hμ u)

variable {Λ : Type w} [CommRing Λ] [Linear Λ (ModuleCat.{w} Λ)]
  [ModuleCat.IsStandardLinear.{w} Λ] [MonoidalLinear Λ (ModuleCat.{w} Λ)] {G : ModuleCat.{w} Λ}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}
  {U : Type w} [TopologicalSpace U] {μ : RelativeClassFamily G U d} (hμ : μ.IsGenerating)
  (e : G ≃ₗ[Λ] Λ) (hd : finrank ℝ F = d) (L : ModuleCat.{w} Λ) {p q : ℕ} (h : p + q = d)

include hμ e hd

/-- Capping along a compact subset `K` of a contractible space `U` embedded as an open subset of
`F`, with the image of `K` star-convex about one of its points, is bijective for a generating
family on `U`. -/
private theorem bijective_capOn_of_starConvex [ContractibleSpace U] {j : C(U, F)}
    (hj : IsOpenEmbedding j) (K : Compacts U) {y : F} (hKy : StarConvex ℝ y (j '' K))
    (hy : y ∈ j '' (K : Set U)) :
    Function.Bijective (μ.capOn L K p q h) := by
  obtain ⟨u, hu, rfl⟩ := hy
  have hjK : j ⁻¹' (K.map j j.continuous : Set F) ⊆ K := (hj.injective.preimage_image K).subset
  have huK : j u ∈ (K.map j j.continuous : Set F) := ⟨u, hu, rfl⟩
  have hF := bijective_singularCapWith_of_starConvex e hd L
    (K.map j j.continuous).isCompact.isBounded hKy huK
      (hμ.span_localHomologyRestriction_localHomologyMap hj hu hjK huK) p q h
  -- By naturality, capping with `j_* μ_K` is, up to the excision isomorphism and the isomorphism
  -- `j_*` of the homology of contractible spaces, capping with `μ K`.
  let f := TopPair.ofSubsetMap (TopCat.ofHom j) (TopCat.mapsTo_compl_compacts_map hj.injective K)
  have hcap := TopPair.singularCohomologyMap_comp_singularCapWith f L (μ K) p q h
  have hb : Function.Bijective (TopPair.singularCohomologyMap f p ≫
      (TopPair.ofSubset ((K : Set (TopCat.of U))ᶜ)).singularCapWith L (μ K) p q h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) q).obj L).map
          (TopPair.Hom.fst f)) := by
    rw [hcap]
    simp only [localHomologyMap_def] at hF
    exact hF
  have hf : Function.Bijective
      (TopPair.singularCohomologyMap (R := G) (k := Λ) (M := L) f p) := by
    have := ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyComplCompactsMapIso G Λ L
      (f := TopCat.ofHom j) hj K p).hom
    rwa [TopCat.singularCohomologyComplCompactsMapIso_hom] at this
  have hj' : Function.Bijective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ)
      q).obj L).map (TopPair.Hom.fst f)) := by
    rw [TopPair.ofSubsetMap_fst]
    exact ConcreteCategory.bijective_of_isIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} Λ) q).obj L).map (TopCat.ofHom j))
  rw [ConcreteCategory.coe_comp, Function.Bijective.of_comp_iff _ hf, ConcreteCategory.coe_comp,
    Function.Bijective.of_comp_iff' hj'] at hb
  exact (congrArg Function.Bijective (funext fun α ↦ (μ.capOn_apply L K p q h α).trans
    (TopPair.singularCapWith_apply _ L (μ K) p q h α).symm)).mpr hb

/-- **Poincaré duality for a star-convex open subset**: for an open embedding `j : U → F` whose
image is star-convex, the duality map `Hᵖ_c(U; G, L) ⟶ H_q(U; L)` of any generating family of
relative classes on `U` is bijective, for coefficients `G` free of rank one. -/
theorem bijective_dualityMap_of_starConvex {j : U → F} (hj : IsOpenEmbedding j) {y : F}
    (hU : StarConvex ℝ y (range j)) : Function.Bijective (μ.dualityMap L p q h) := by
  rcases isEmpty_or_nonempty U with hU₀ | ⟨⟨u₀⟩⟩
  · exact μ.bijective_dualityMap_of_isEmpty L h
  have hy : y ∈ range j := hU.mem ⟨j u₀, u₀, rfl⟩
  have : ContractibleSpace (range j) := hU.contractibleSpace ⟨y, hy⟩
  have : ContractibleSpace U := hj.isEmbedding.toHomeomorph.contractibleSpace
  refine μ.bijective_dualityMap_of_cofinal L h fun K₀ ↦ ?_
  -- `K₀` lies in a compact subset of `U` whose image is star-convex about `y`.
  obtain ⟨K, hK₀K, hKy, hyK⟩ := hj.isInducing.exists_compacts_le_starConvex_image hU hy K₀
  exact ⟨K, hK₀K, bijective_capOn_of_starConvex hμ e hd L h (j := ⟨j, hj.continuous⟩) hj K hKy hyK⟩

/-- **Poincaré duality for a convex open subset**: for an open embedding `j : U → F` whose image
is convex, the duality map `Hᵖ_c(U; G, L) ⟶ H_q(U; L)` of any generating family of relative classes
on `U` is bijective, for coefficients `G` free of rank one. -/
theorem bijective_dualityMap_of_convex {j : U → F} (hj : IsOpenEmbedding j)
    (hU : Convex ℝ (range j)) : Function.Bijective (μ.dualityMap L p q h) := by
  rcases (range j).eq_empty_or_nonempty with hU₀ | ⟨y, hy⟩
  · exact bijective_dualityMap_of_starConvex hμ e hd L h hj (y := 0)
      (hU₀ ▸ starConvex_empty 0)
  · exact bijective_dualityMap_of_starConvex hμ e hd L h hj (hU.starConvex hy)

end RelativeClassFamily

end TauCeti
