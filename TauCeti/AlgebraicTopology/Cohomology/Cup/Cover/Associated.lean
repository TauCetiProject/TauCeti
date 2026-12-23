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

More generally, if the `fᵢ` only cover `F` together with one more equivariant open embedding
`g : F'' → F`, the product `c = c₁ ⋯ c_r` annihilates the kernel and the cokernel of the
restriction `H*(P ×_G F; k) → H*(P ×_G F''; k)`: `π^* c * y = 0` for every class `y` vanishing on
`P ×_G F''` (`TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero`), and
`π''^* c * z` extends to `P ×_G F` for every class `z` of `P ×_G F''`
(`TauCeti.AssociatedBundle.exists_singularCohomologyAlgHom_totalSpaceMap_eq_mul`). For a torus
action, with `F''` an invariant neighbourhood of the fixed points, this is the comparison of the
equivariant cohomology of `F` with that of `F''` in the localization theorem.

## Main results

* `TauCeti.AssociatedBundle.singularCohomologyAlgHom_subtypeVal_projHom_list_prod_eq_zero`: the
  product of classes of the base vanishing on the associated bundles of finitely many equivariant
  open pieces of the fibre vanishes over the union of the pieces.
* `TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`: classes of the
  base whose pullbacks vanish on the associated bundles of the members of a finite equivariant open
  cover of the fibre have a product with zero pullback to the associated bundle.
* `TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero`,
  `TauCeti.AssociatedBundle.exists_singularCohomologyAlgHom_totalSpaceMap_eq_mul`: when the pieces
  cover the fibre together with one more open piece `F''`, the product kills the kernel and the
  cokernel of the restriction to `P ×_G F''`.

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

/-- **Classes vanishing over the members of a finite equivariant family of open pieces.** Let
`fᵢ : Fᵢ → F`, `i ∈ l`, be equivariant open embeddings, and let `cᵢ ∈ H*(B; k)` be classes of the
base whose pullbacks to the associated bundles `P ×_G Fᵢ` vanish. Then the pullback of the product
`∏_{i ∈ l} cᵢ`, taken in the order of `l`, to `P ×_G F` vanishes on every subset `S` of the union of
the images of the `P ×_G Fᵢ`. -/
theorem singularCohomologyAlgHom_subtypeVal_projHom_list_prod_eq_zero {ι : Type*}
    {F' : ι → Type w} [∀ i, TopologicalSpace (F' i)] [∀ i, MulAction G (F' i)]
    [∀ i, ContinuousSMul G (F' i)] (f : ∀ i, F' i →[G] F) {l : List ι}
    (hf : ∀ i ∈ l, IsOpenEmbedding (f i))
    {c : ι → ⨁ n,
      ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hc : ∀ i ∈ l, TopCat.singularCohomologyAlgHom (projHom G P (F' i)) (c i) = 0)
    {S : Set (TotalSpace F (AssociatedBundle G P F))}
    (hS : S ⊆ ⋃ i ∈ l, range (totalSpaceMap (P := P) (f i))) :
    TopCat.singularCohomologyAlgHom
      (TopCat.ofHom ⟨((↑) : S → TotalSpace F (AssociatedBundle G P F)), continuous_subtypeVal⟩)
      (TopCat.singularCohomologyAlgHom (projHom G P F) (l.map c).prod) = 0 := by
  rw [map_list_prod, List.map_map]
  refine TopCat.singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero
    (X := TopCat.of (TotalSpace F (AssociatedBundle G P F)))
    (U := fun i ↦ range (totalSpaceMap (P := P) (f i)))
    (fun i hi ↦ isOpen_range_totalSpaceMap (f i) (hf i hi).isOpen_range) (fun i hi ↦ ?_) hS
  -- The map `gᵢ : P ×_G Fᵢ → P ×_G F` induced by `fᵢ` is an embedding over `B`, so the pullback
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
  -- Every class `[p, v]` lies over some `v ∈ range (f i)`.
  have hS : (univ : Set (TotalSpace F (AssociatedBundle G P F))) ⊆
      ⋃ i ∈ l, range (totalSpaceMap (P := P) (f i)) := by
    rintro ⟨b, w⟩ -
    obtain ⟨p, v, rfl⟩ := exists_mk w
    obtain ⟨i, hi, hv⟩ := hcover v
    exact mem_iUnion₂.2 ⟨i, hi, (mk_mem_range_totalSpaceMap_iff (f i) p v).2 hv⟩
  have h := TopCat.singularCohomologyAlgHom_eq_zero_of_range_subset
    (𝟙 (TopCat.of (TotalSpace F (AssociatedBundle G P F)))) (subset_univ _)
    (singularCohomologyAlgHom_subtypeVal_projHom_list_prod_eq_zero f hf hc hS)
  rwa [TopCat.singularCohomologyAlgHom_id, AlgHom.id_apply] at h

/-! ### Pieces covering the fibre off an open piece -/

section Relative

variable {F'' : Type w} [TopologicalSpace F''] [MulAction G F''] [ContinuousSMul G F'']

/-- The image of `P ×_G F''` and those of the `P ×_G Fᵢ` cover `P ×_G F` when the images of `g` and
of the `fᵢ` cover `F`. -/
private theorem range_totalSpaceMap_union_biUnion_eq_univ {ι : Type*} {F' : ι → Type w}
    [∀ i, TopologicalSpace (F' i)] [∀ i, MulAction G (F' i)] [∀ i, ContinuousSMul G (F' i)]
    (f : ∀ i, F' i →[G] F) {l : List ι} (g : F'' →[G] F)
    (hcover : ∀ v ∉ range g, ∃ i ∈ l, v ∈ range (f i)) :
    range (totalSpaceMap (P := P) g) ∪ ⋃ i ∈ l, range (totalSpaceMap (P := P) (f i)) = univ := by
  refine eq_univ_of_forall fun ⟨b, w⟩ ↦ ?_
  obtain ⟨p, v, rfl⟩ := exists_mk w
  by_cases hv : v ∈ range g
  · exact Or.inl ((mk_mem_range_totalSpaceMap_iff g p v).2 hv)
  · obtain ⟨i, hi, hvi⟩ := hcover v hv
    exact Or.inr (mem_iUnion₂.2 ⟨i, hi, (mk_mem_range_totalSpaceMap_iff (f i) p v).2 hvi⟩)

/-- **Classes vanishing over pieces kill the classes vanishing on an open piece.** Let
`g : F'' → F` and `fᵢ : Fᵢ → F`, `i ∈ l`, be equivariant open embeddings whose images cover `F`,
and let `cᵢ ∈ H*(B; k)` be classes of the base whose pullbacks to `P ×_G Fᵢ` vanish. If a class `y`
of `P ×_G F` has zero pullback to `P ×_G F''`, then `π^* (∏_{i ∈ l} cᵢ) * y = 0`. So the product
annihilates the kernel of the restriction `H*(P ×_G F; k) → H*(P ×_G F''; k)`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_mul_eq_zero {ι : Type*} {F' : ι → Type w}
    [∀ i, TopologicalSpace (F' i)] [∀ i, MulAction G (F' i)] [∀ i, ContinuousSMul G (F' i)]
    (f : ∀ i, F' i →[G] F) {l : List ι} (hf : ∀ i ∈ l, IsOpenEmbedding (f i))
    (g : F'' →[G] F) (hg : IsOpenEmbedding g) (hcover : ∀ v ∉ range g, ∃ i ∈ l, v ∈ range (f i))
    {c : ι → ⨁ n,
      ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hc : ∀ i ∈ l, TopCat.singularCohomologyAlgHom (projHom G P (F' i)) (c i) = 0)
    {y : ⨁ n, ((TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hy : TopCat.singularCohomologyAlgHom
      (TopCat.ofHom ⟨totalSpaceMap (P := P) g, continuous_totalSpaceMap g hg.continuous⟩) y = 0) :
    TopCat.singularCohomologyAlgHom (projHom G P F) (l.map c).prod * y = 0 :=
  TopCat.mul_eq_zero_of_singularCohomologyAlgHom_eq_zero _ (isOpenEmbedding_totalSpaceMap g hg)
    (isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦
      isOpen_range_totalSpaceMap (f i) (hf i hi).isOpen_range)
    (range_totalSpaceMap_union_biUnion_eq_univ f g hcover)
    (singularCohomologyAlgHom_subtypeVal_projHom_list_prod_eq_zero f hf hc subset_rfl) hy

/-- **Classes of an open piece extend after multiplication by classes vanishing over the other
pieces.** Let `g : F'' → F` and `fᵢ : Fᵢ → F`, `i ∈ l`, be equivariant open embeddings whose images
cover `F`, and let `cᵢ ∈ H*(B; k)` be classes of the base whose pullbacks to `P ×_G Fᵢ` vanish.
Then for every class `z` of `P ×_G F''` the product `π''^* (∏_{i ∈ l} cᵢ) * z` is the pullback of a
class of `P ×_G F`. So the product annihilates the cokernel of the restriction
`H*(P ×_G F; k) → H*(P ×_G F''; k)`. -/
theorem exists_singularCohomologyAlgHom_totalSpaceMap_eq_mul {ι : Type*} {F' : ι → Type w}
    [∀ i, TopologicalSpace (F' i)] [∀ i, MulAction G (F' i)] [∀ i, ContinuousSMul G (F' i)]
    (f : ∀ i, F' i →[G] F) {l : List ι} (hf : ∀ i ∈ l, IsOpenEmbedding (f i))
    (g : F'' →[G] F) (hg : IsOpenEmbedding g) (hcover : ∀ v ∉ range g, ∃ i ∈ l, v ∈ range (f i))
    {c : ι → ⨁ n,
      ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hc : ∀ i ∈ l, TopCat.singularCohomologyAlgHom (projHom G P (F' i)) (c i) = 0)
    (z : ⨁ n, ((TopCat.of (TotalSpace F'' (AssociatedBundle G P F''))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    ∃ y : ⨁ n, ((TopCat.of (TotalSpace F (AssociatedBundle G P F))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w),
      TopCat.singularCohomologyAlgHom
        (TopCat.ofHom ⟨totalSpaceMap (P := P) g, continuous_totalSpaceMap g hg.continuous⟩) y =
        TopCat.singularCohomologyAlgHom (projHom G P F'') (l.map c).prod * z := by
  obtain ⟨y, hy⟩ := TopCat.exists_singularCohomologyAlgHom_eq_mul
    (TopCat.ofHom ⟨totalSpaceMap (P := P) g, continuous_totalSpaceMap g hg.continuous⟩)
    (isOpenEmbedding_totalSpaceMap g hg)
    (isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦
      isOpen_range_totalSpaceMap (f i) (hf i hi).isOpen_range)
    (range_totalSpaceMap_union_biUnion_eq_univ f g hcover)
    (singularCohomologyAlgHom_subtypeVal_projHom_list_prod_eq_zero f hf hc subset_rfl) z
  refine ⟨y, hy.trans ?_⟩
  -- The map induced by `g` lies over `B`.
  have hproj : TopCat.ofHom ⟨totalSpaceMap (P := P) g, continuous_totalSpaceMap g hg.continuous⟩ ≫
      projHom G P F = projHom G P F'' :=
    TopCat.ext fun z ↦ totalSpaceMap_proj g z
  rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyAlgHom_comp, hproj]

end Relative

end TauCeti.AssociatedBundle
