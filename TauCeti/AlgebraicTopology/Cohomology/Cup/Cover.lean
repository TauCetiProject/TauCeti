/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Products of cohomology classes over finite open covers

Let `k` be a commutative ring and `X` a space, with cohomology ring `H*(X; k) = ⨁ n, Hⁿ(X; k)`.
Say that a class `x` *vanishes on* a subset `U ⊆ X` when its pullback to `U` is zero. This file
proves that products of classes vanish on unions of open sets on which their factors vanish:

* if `x₁, …, x_r` vanish on open sets `U₁, …, U_r`, then the product `x₁ ⋯ x_r` vanishes on
  `U₁ ∪ ⋯ ∪ U_r` (`TopCat.singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero`);
* in particular, when the `Uᵢ` cover `X`, the product `x₁ ⋯ x_r` is zero
  (`TopCat.singularCohomology_list_prod_eq_zero_of_iUnion_eq_univ`).

The case of two factors is the relative cup product `Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)`
(`TopCat.singularCohomology_mul_eq_zero_of_union_eq_univ`); the general case follows by
induction on the number of factors, restricting to the union of the last `r - 1` open sets at each
step. A class vanishes on the image of an embedding `f` exactly when its pullback along `f`
vanishes (`TopCat.singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff`), so the open sets may as
well be given as the images of open embeddings.

**Associated bundles.** Let `P → B` be a principal `G`-bundle and `F` a space with a continuous
action of `G`, with associated bundle `π : P ×_G F → B`. Let `fᵢ : Fᵢ → F` be finitely many
equivariant open embeddings whose images cover `F`, for instance the inclusions of the members of
a finite invariant open cover of `F`, or of tubes `G ×_H V` around orbits. Each `fᵢ` induces an
open embedding `P ×_G Fᵢ → P ×_G F` over `B`
(`TauCeti.AssociatedBundle.isOpenEmbedding_totalSpaceMap`), and these cover `P ×_G F`. So if classes
`cᵢ ∈ H*(B; k)` satisfy `πᵢ^* cᵢ = 0` on `P ×_G Fᵢ`, then `π^* (c₁ ⋯ c_r) = 0` on `P ×_G F`
(`TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`). Since `H*(B; k)`
acts on `H*(P ×_G F; k)` by `c • z = π^* c ⌣ z`, the product `c₁ ⋯ c_r` then annihilates
`H*(P ×_G F; k)`.

For the finite Borel constructions `ETₙ ×_T M → (CPⁿ)^ι` of a space `M` with an action of a torus
`T = (S¹)^ι` (`TauCeti.ComplexProjectiveSpace.TorusBorel`), which are associated bundles, this is
the step of the localization theorem that passes from the pieces of a finite invariant open cover
of `M` to `M` itself: if the cohomology of the Borel construction of each piece is annihilated by
a class of `H*((CPⁿ)^ι; k)`, such as the first Chern class of a weight that is trivial on the
stabilizers of the piece, then that of `M` is annihilated by the product of these classes.

## Main results

* `TopCat.singularCohomologyAlgHom_eq_zero_of_range_subset`: a class vanishing on `U` has zero
  pullback along every map with image in `U`.
* `TopCat.singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff`: a class vanishes on the image of
  an embedding exactly when its pullback along the embedding vanishes.
* `TopCat.singularCohomologyAlgHom_subtypeVal_mul_eq_zero`: classes vanishing on open sets `U` and
  `V` have a product vanishing on `U ∪ V`.
* `TopCat.singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero`: classes vanishing on open sets
  `Uᵢ` have a product vanishing on `⋃ᵢ Uᵢ`.
* `TopCat.singularCohomology_list_prod_eq_zero_of_iUnion_eq_univ`: classes vanishing on the
  members of a finite open cover have zero product.
* `TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`: classes of the
  base whose pullbacks vanish on the associated bundles of the members of a finite equivariant open
  cover of the fibre have a product with zero pullback to the associated bundle.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup product `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for open `A` and `B`.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  1–28, §3 (the localization theorem).
* D. Quillen, *The spectrum of an equivariant cohomology ring. I*, Ann. of Math. (2) 94 (1971),
  549–572, §2 (finite covers by tubes and the annihilation of equivariant cohomology).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Set Bundle Topology

namespace TopCat

variable {k : Type w} [CommRing k] {X Y : TopCat.{w}}

/-! ### Classes vanishing on subsets -/

/-- A class vanishing on `U` has zero pullback along every map `f : Y ⟶ X` with image in `U`,
since `f` factors through the inclusion of `U`. -/
theorem singularCohomologyAlgHom_eq_zero_of_range_subset (f : Y ⟶ X) {U : Set X}
    (hf : range f ⊆ U)
    {x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hx : singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) x = 0) :
    singularCohomologyAlgHom f x = 0 := by
  have hfac : f = ofHom ⟨codRestrict f U fun y ↦ hf ⟨y, rfl⟩,
      f.hom.continuous.codRestrict _⟩ ≫ ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩ :=
    TopCat.ext fun _ ↦ rfl
  rw [hfac, singularCohomologyAlgHom_comp, AlgHom.comp_apply, hx, map_zero]

/-- **Vanishing on the image of an embedding.** For an embedding `f : Y ⟶ X`, a class of `X`
vanishes on the image of `f` exactly when its pullback along `f` vanishes. -/
theorem singularCohomologyAlgHom_subtypeVal_range_eq_zero_iff (f : Y ⟶ X) (hf : IsEmbedding f)
    {x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)} :
    singularCohomologyAlgHom (ofHom ⟨((↑) : range f → X), continuous_subtypeVal⟩) x = 0 ↔
      singularCohomologyAlgHom f x = 0 := by
  refine ⟨singularCohomologyAlgHom_eq_zero_of_range_subset f subset_rfl, fun h ↦ ?_⟩
  -- The inclusion of the image is the inverse of the homeomorphism `Y ≃ₜ range f`, followed by `f`.
  have hfac : ofHom ⟨((↑) : range f → X), continuous_subtypeVal⟩ =
      ofHom hf.toHomeomorph.symm.toContinuousMap ≫ f :=
    TopCat.ext fun y ↦
      (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)).symm.trans
        (hf.toHomeomorph_apply_coe _)
  rw [hfac, singularCohomologyAlgHom_comp, AlgHom.comp_apply, h, map_zero]

/-! ### Products over open covers -/

/-- **Products vanish on unions.** If `x` vanishes on an open set `U` and `y` on an open set `V`,
then `x * y` vanishes on every subset `S` of `U ∪ V`. -/
theorem singularCohomologyAlgHom_subtypeVal_mul_eq_zero {U V S : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hS : S ⊆ U ∪ V)
    {x y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    (hx : singularCohomologyAlgHom (ofHom ⟨((↑) : U → X), continuous_subtypeVal⟩) x = 0)
    (hy : singularCohomologyAlgHom (ofHom ⟨((↑) : V → X), continuous_subtypeVal⟩) y = 0) :
    singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) (x * y) = 0 := by
  -- On `S`, the preimages of `U` and `V` are open and cover `S`, and the pullbacks of `x` and `y`
  -- vanish on them in every degree.
  have hvan : ∀ {W : Set X} {z : ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)},
      singularCohomologyAlgHom (ofHom ⟨((↑) : W → X), continuous_subtypeVal⟩) z = 0 → ∀ n,
        TopCat.singularCohomologyMap
          (ofHom ⟨((↑) : ((↑) ⁻¹' W : Set S) → S), continuous_subtypeVal⟩) n
          (singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) z n) = 0 := by
    intro W z hz n
    rw [← singularCohomologyAlgHom_apply, ← AlgHom.comp_apply, ← singularCohomologyAlgHom_comp,
      singularCohomologyAlgHom_eq_zero_of_range_subset _ ?_ hz, DirectSum.zero_apply]
    rintro _ ⟨y, rfl⟩
    exact y.property
  rw [map_mul]
  exact singularCohomology_mul_eq_zero_of_union_eq_univ (hU.preimage continuous_subtypeVal)
    (hV.preimage continuous_subtypeVal) (eq_univ_of_forall fun y : S ↦ hS y.property) (hvan hx)
    (hvan hy)

/-- **Products of classes vanishing on open sets.** If each factor `xᵢ`, `i ∈ l`, vanishes on an
open set `Uᵢ`, then the product `∏_{i ∈ l} xᵢ`, taken in the order of the list `l`, vanishes on
every subset `S` of `⋃_{i ∈ l} Uᵢ`. -/
theorem singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero {ι : Type*} {U : ι → Set X}
    {x : ι → ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    {l : List ι} (hU : ∀ i ∈ l, IsOpen (U i))
    (hx : ∀ i ∈ l,
      singularCohomologyAlgHom (ofHom ⟨((↑) : U i → X), continuous_subtypeVal⟩) (x i) = 0)
    {S : Set X} (hS : S ⊆ ⋃ i ∈ l, U i) :
    singularCohomologyAlgHom (ofHom ⟨((↑) : S → X), continuous_subtypeVal⟩) (l.map x).prod = 0 := by
  induction l generalizing S with
  | nil =>
    -- The empty union is empty, and so is `S`, whose cohomology ring is trivial.
    have : IsEmpty (of S) := ⟨fun y ↦ by simpa using hS y.property⟩
    exact Subsingleton.elim _ _
  | cons i l ih =>
    have hU' : ∀ j ∈ l, IsOpen (U j) := fun j hj ↦ hU j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, List.prod_cons]
    refine singularCohomologyAlgHom_subtypeVal_mul_eq_zero (hU i List.mem_cons_self)
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun hj ↦ hU' j hj) (hS.trans ?_)
      (hx i List.mem_cons_self) (ih hU' (fun j hj ↦ hx j (List.mem_cons_of_mem i hj)) subset_rfl)
    simp only [List.mem_cons, iUnion_or, iUnion_iUnion_eq_left, iUnion_union_distrib]
    exact subset_rfl

/-- **Classes vanishing on the members of a finite open cover have zero product.** If the open
sets `Uᵢ`, `i ∈ l`, cover `X` and each `xᵢ` vanishes on `Uᵢ`, then `∏_{i ∈ l} xᵢ = 0`. -/
theorem singularCohomology_list_prod_eq_zero_of_iUnion_eq_univ {ι : Type*} {U : ι → Set X}
    {x : ι → ⨁ n,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)}
    {l : List ι} (hU : ∀ i ∈ l, IsOpen (U i))
    (hx : ∀ i ∈ l,
      singularCohomologyAlgHom (ofHom ⟨((↑) : U i → X), continuous_subtypeVal⟩) (x i) = 0)
    (hcover : ⋃ i ∈ l, U i = univ) :
    (l.map x).prod = 0 := by
  have h := singularCohomologyAlgHom_eq_zero_of_range_subset (𝟙 X) (subset_univ _)
    (singularCohomologyAlgHom_subtypeVal_list_prod_eq_zero hU hx hcover.ge)
  rwa [singularCohomologyAlgHom_id, AlgHom.id_apply] at h

end TopCat

/-! ### Associated bundles -/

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
  refine TopCat.singularCohomology_list_prod_eq_zero_of_iUnion_eq_univ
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
