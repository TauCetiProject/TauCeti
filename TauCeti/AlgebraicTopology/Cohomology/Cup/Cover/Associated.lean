/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Cover
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Products of base classes vanishing over a finite equivariant open cover of the fibre

Let `P → B` be a principal `G`-bundle and `F` a space with a continuous action of `G`, with
associated bundle `π : P ×_G F → B`. Let `fᵢ : Fᵢ → F` be finitely many equivariant open embeddings
whose images cover `F`, for instance the inclusions of the members of a finite invariant open cover
of `F`, or of tubes `G ×_H V` around orbits. Each `fᵢ` induces an open embedding
`P ×_G Fᵢ → P ×_G F` over `B` (`TauCeti.AssociatedBundle.isOpenEmbedding_totalSpaceMap`), and
these cover `P ×_G F`. So if classes `cᵢ ∈ H*(B; k)` satisfy `πᵢ^* cᵢ = 0` on `P ×_G Fᵢ`, then
`π^* (c₁ ⋯ c_r) = 0` on `P ×_G F`
(`TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`); this is the
vanishing of products over a finite open cover,
`TopCat.singularCohomology_list_prod_eq_zero_of_biUnion_eq_univ`, applied to the cover of
`P ×_G F` by these images. Since `H*(B; k)` acts on `H*(P ×_G F; k)` by `c • z = π^* c ⌣ z`, the
product `c₁ ⋯ c_r` then annihilates `H*(P ×_G F; k)`.

For the finite Borel constructions `ETₙ ×_T M → (CPⁿ)^ι` of a space `M` with an action of a torus
`T = (S¹)^ι` (`TauCeti.ComplexProjectiveSpace.TorusBorel`), which are associated bundles, this is
the step of the localization theorem that passes from the pieces of a finite invariant open cover
of `M` to `M` itself: if the cohomology of the Borel construction of each piece is annihilated by
a class of `H*((CPⁿ)^ι; k)`, such as the first Chern class of a weight that is trivial on the
stabilizers of the piece, then that of `M` is annihilated by the product of these classes.

## Main results

* `TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`: classes of the
  base whose pullbacks vanish on the associated bundles of the members of a finite equivariant open
  cover of the fibre have a product with zero pullback to the associated bundle.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  1–28, §3 (the localization theorem).
* D. Quillen, *The spectrum of an equivariant cohomology ring. I*, Ann. of Math. (2) 94 (1971),
  549–572, §2 (finite covers by tubes and the annihilation of equivariant cohomology).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Set Bundle Topology

namespace TauCeti.AssociatedBundle

variable {G : Type*} {B : Type w} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type w} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {k : Type w} [CommRing k]

/-- **Classes vanishing over the members of a finite equivariant open cover of the fibre.** Let
`fᵢ : Fᵢ → F`, `i ∈ l`, be equivariant open embeddings whose images cover `F`, and let
`cᵢ ∈ H*(B; k)` be classes of the base whose pullbacks to the associated bundles `P ×_G Fᵢ` vanish.
Then the product `∏_{i ∈ l} cᵢ`, taken in the order of `l`, has zero pullback to `P ×_G F`. So the
product annihilates `H*(P ×_G F; k)` as a module over `H*(B; k)`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_eq_zero {ι : Type*} {F' : ι → Type w}
    [∀ i, TopologicalSpace (F' i)] [∀ i, MulAction G (F' i)] [∀ i, ContinuousSMul G (F' i)]
    (f : ∀ i, F' i →[G] F) {l : List ι} (hf : ∀ i ∈ l, IsOpenEmbedding (f i))
    (hcover : ∀ v, ∃ i ∈ l, v ∈ range (f i))
    {c : ι → ⨁ n,
      ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hc : ∀ i ∈ l, TopCat.singularCohomologyAlgHom (projHom G P (F' i)) (c i) = 0) :
    TopCat.singularCohomologyAlgHom (projHom G P F) (l.map c).prod = 0 := by
  rw [map_list_prod, List.map_map]
  refine TopCat.singularCohomology_list_prod_eq_zero_of_biUnion_eq_univ
    (U := fun i ↦ range (totalSpaceMap (P := P) (f i)))
    (fun i hi ↦ isOpen_range_totalSpaceMap (f i) (hf i hi).isOpen_range) (fun i hi ↦ ?_) ?_
  · -- The map `gᵢ : P ×_G Fᵢ → P ×_G F` induced by `fᵢ` is an embedding over `B`, so the pullback
    -- along it of `π^* cᵢ` is `πᵢ^* cᵢ`.
    let g : TopCat.of (TotalSpace (F' i) (AssociatedBundle G P (F' i))) ⟶
        TopCat.of (TotalSpace F (AssociatedBundle G P F)) :=
      TopCat.ofHom ⟨totalSpaceMap (f i), continuous_totalSpaceMap (f i) (hf i hi).continuous⟩
    have hg : g ≫ projHom G P F = projHom G P (F' i) :=
      TopCat.ext fun z ↦ totalSpaceMap_proj (f i) z
    refine (TopCat.singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff g
      (isEmbedding_totalSpaceMap (f i) (hf i hi).isEmbedding)).2 ?_
    rw [Function.comp_apply, ← AlgHom.comp_apply, ← TopCat.singularCohomologyAlgHom_comp, hg]
    exact hc i hi
  · -- Every class `[p, v]` lies over some `v ∈ range (f i)`.
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨b, w⟩ := z
    obtain ⟨p, v, rfl⟩ := exists_mk w
    obtain ⟨i, hi, hv⟩ := hcover v
    exact mem_iUnion₂.2 ⟨i, hi, (mk_mem_range_totalSpaceMap_iff (f i) p v).2 hv⟩

end TauCeti.AssociatedBundle
