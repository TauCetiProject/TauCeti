/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Local homology along open embeddings

A continuous map `j : M → N` with `j ⁻¹' T ⊆ S` induces a map
`Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` of local homology groups (`TauCeti.localHomologyMap`). When `j` is
an open embedding, `T` is closed and contained in the image of `j`, and `S = j ⁻¹' T`, this map is
an isomorphism (`TauCeti.isIso_localHomologyMap`): by excision, local
homology along `T` may be computed in the open neighbourhood `j(M)` of `T`, which `j` identifies
with `M`. In particular an open embedding into a `T₁` space identifies the local homology of `M`
at `x` with that of `N` at `j x` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`).

For Hausdorff spaces `M` and `N` modelled on the same finite-dimensional real normed space,
these isomorphisms intertwine the transport of local homology along paths
(`TauCeti.localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom`): the local
homology system of `M` is the pullback along `j` of the local homology system of `N`. This holds
because a chart of `M`, read on the open subset `j(M)` of `N`, is a chart of `N`, and transport is
determined by its behaviour along paths inside compact convex sets of charts
(`TauCeti.eq_localHomologyTransport`). In top degree with integral coefficients it is the
naturality of the orientation local system under open embeddings, through which orientations
restrict to open subsets and are compared along homeomorphisms.

## Main definitions

* `TauCeti.localHomologyIsoOfIsOpenEmbedding`: for an open embedding `j` into a `T₁` space, the
  isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {j x})`.
* `TauCeti.localHomologyAlong`: for an open neighbourhood `U` of `x` in a `T₁` space `M` meeting a
  set `Z` at most in `x`, the local homology at `x`, read in `U` by excision and pushed into
  `Hₖ(M, M ∖ Z)`.

## Main results

* `TauCeti.isIso_localHomologyMap`: excision along an open embedding `j`, for a subset closed in
  the target and contained in the image of `j`.
* `TauCeti.isIso_localHomologyPointClass_of_isClopen`: at an isolated point `x` with `{x}` closed,
  the point class identifies the coefficients with `H₀(M, M ∖ {x})`.
* `TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding`: excision at a point along an
  open embedding into a `T₁` space.
* `TauCeti.isZero_localHomology_iff_of_isOpenEmbedding`: excision along an open embedding, for a
  subset closed in the target and contained in the image of the embedding, preserves and reflects
  vanishing of local homology.
* `TauCeti.isZero_localHomology_of_isOpenEmbedding_of_isCompact`: vanishing of local homology
  along compact sets above a degree passes from a Hausdorff space to its open subspaces.
* `TauCeti.localHomology_hom_ext_of_isOpen`: morphisms out of the local homology at a point of a
  `T₁` space agree when they agree on an open neighbourhood of the point.
* `TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`: let `g` be a map between
  `T₁` spaces and `j` an open embedding into its domain such that `g ∘ j` is an open embedding. If
  `j x` is the only point that `g` sends to `g (j x)`, then `g` induces an isomorphism of local
  homology at `j x`.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap`: the map induced by an
  open embedding undoes the inverse of this isomorphism.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_comp`: the same for a map
  composed with a local section lifting an open embedding.
* `TauCeti.localHomologyMap_comp_localHomologyRestriction_singleton`: these isomorphisms are
  natural with respect to restriction to a point.
* `TauCeti.localHomologyAlong_comp_localHomologyRestriction_self`,
  `TauCeti.localHomologyAlong_comp_localHomologyRestriction_of_ne`: `localHomologyAlong` restricts
  to the identity at `x` when `x ∈ Z`, and to `0` at the other points of `Z`.
* `TauCeti.localHomologyAlong_comp_localHomologyMap`: followed by the map induced by `g`,
  `localHomologyAlong` is the map induced by the restriction of `g` to `U`, after excision.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_id`,
  `TauCeti.localHomologyIsoOfIsOpenEmbedding_trans`: these isomorphisms are functorial.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap`: these isomorphisms
  intertwine the maps induced by maps `f : M → M'` and `F : N → N'` with `F ∘ j = j' ∘ f`, when
  `f` and `F` send no other point to the images of `x` and `j x`.
* `TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding`: let `j` be an open embedding
  into a `T₁` space, and `f` and `F` self-maps with `F ∘ j = j ∘ f`, such that `f` sends no point
  other than `x` to `x` and `F` no point other than `j x` to `j x`. Then `F` acts on the local
  homology at `j x` by an integer exactly when `f` acts by the same integer at `x`.
* `TauCeti.localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom`: open embeddings of
  Hausdorff spaces modelled on the same finite-dimensional real normed space intertwine the
  transport of local homology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3: local homology, computed by excision in a neighbourhood, and its transport along
  paths through balls in charts.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section OpenEmbedding

variable {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  (j : C(M, N))

/-- **Excision along an open embedding.** If `j` is an open embedding whose image contains the
closure of `T`, and `S = j ⁻¹' T`, then `j` induces an isomorphism
`Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)`. -/
theorem isIso_localHomologyMap_of_closure_subset (hj : IsOpenEmbedding j) {S : Set M} {T : Set N}
    (h : j ⁻¹' T = S) (hTj : closure T ⊆ range j) (k : ℕ) :
    IsIso (localHomologyMap R j h.subset k) := by
  rw [localHomologyMap_def]
  -- The image of `j` and the complement of the closure of `T` are an open cover of `N`.
  refine TopPair.isIso_singularHomologyMap_of_open_cover R
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
      (TopCat.ofHom j) _)
    (by rw [TopPair.ofSubsetMap_fst]; exact hj.isEmbedding) (fun x hx ↦ ?_)
    (fun b : Bool ↦ cond b (range j) (closure T)ᶜ)
    (Bool.forall_bool.2 ⟨isClosed_closure.isOpen_compl, hj.isOpen_range⟩) ?_
    (Bool.forall_bool.2 ⟨.inl ?_, .inr ?_⟩) k
  · rw [TopPair.ofSubsetMap_fst_apply, TopPair.range_ofSubset_map] at hx
    rw [TopPair.range_ofSubset_map]
    exact fun hxS ↦ hx (h.symm.subset hxS)
  · rw [← union_eq_iUnion, union_comm, ← compl_subset_iff_union, compl_compl]
    exact hTj
  · rw [TopPair.range_ofSubset_map]
    exact compl_subset_compl.2 subset_closure
  · rw [TopPair.ofSubsetMap_fst]
    exact subset_rfl

/-- **Excision along an open embedding.** If `j` is an open embedding, `T` is closed and lies in
the image of `j`, and `S = j ⁻¹' T`, then `j` induces an isomorphism
`Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)`. -/
theorem isIso_localHomologyMap (hj : IsOpenEmbedding j) {S : Set M} {T : Set N}
    (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    IsIso (localHomologyMap R j h.subset k) :=
  isIso_localHomologyMap_of_closure_subset R j hj h (hT.closure_eq.subset.trans hTj) k

/-- **Local homology at an isolated point**: if `{x}` is open and closed in `M`, the point class is
an isomorphism from the coefficients onto `H₀(M, M ∖ {x})`. Both conditions are needed: the local
homology in degree zero vanishes at the open point of the Sierpiński space, and at every point of
`ℝ`, where the singletons are closed. -/
theorem isIso_localHomologyPointClass_of_isClopen {x : M} (hx : IsClopen ({x} : Set M)) :
    IsIso (localHomologyPointClass R {x} x) := by
  -- By excision along the inclusion of the open point, this is the point class of the one-point
  -- space `{x}` along all of `{x}`, the class of the point in `H₀({x}) ≅ R`.
  let ι : C(({x} : Set M), M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let p : ({x} : Set M) := ⟨x, rfl⟩
  have hpre : ι ⁻¹' {x} = univ := eq_univ_of_forall fun y ↦ y.property
  have := isIso_localHomologyMap R ι hx.isOpen.isOpenEmbedding_subtypeVal hpre hx.isClosed
    (by simp [ι]) 0
  have : PathConnectedSpace ({x} : Set M) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_singleton x)
  have hs : IsIso (singularHomology₀Section R (X := TopCat.of ({x} : Set M)) p) :=
    have h := singularHomology₀Section_singularHomology₀ε R (X := TopCat.of ({x} : Set M)) p
    have : IsIso (singularHomology₀Section R (X := TopCat.of ({x} : Set M)) p ≫
      (TopCat.of ({x} : Set M)).singularHomology₀ε R) := h ▸ inferInstance
    IsIso.of_isIso_comp_right _ ((TopCat.of ({x} : Set M)).singularHomology₀ε R)
  have hπ : IsIso ((TopPair.ofSubset ((univ : Set (TopCat.of ({x} : Set M)))ᶜ)).singularHomologyπ
      R 0) := inferInstance
  have : IsIso (localHomologyPointClass R (univ : Set ({x} : Set M)) p) := by
    rw [localHomologyPointClass_def]
    exact IsIso.comp_isIso' hs hπ
  have h : localHomologyPointClass R (univ : Set ({x} : Set M)) p ≫
      localHomologyMap R ι hpre.subset 0 = localHomologyPointClass R {x} x :=
    localHomologyPointClass_map R ι hpre.subset p
  rw [← h]
  infer_instance

/-- **Vanishing of local homology is invariant under excision along an open embedding.** Under
the hypotheses of `TauCeti.isIso_localHomologyMap`, `Hₖ(M, M ∖ S)` vanishes if and only if
`Hₖ(N, N ∖ T)` does. -/
theorem isZero_localHomology_iff_of_isOpenEmbedding (hj : IsOpenEmbedding j) {S : Set M}
    {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    IsZero (localHomology R S k) ↔ IsZero (localHomology R T k) :=
  have := isIso_localHomologyMap R j hj h hT hTj k
  (asIso (localHomologyMap R j h.subset k)).isZero_iff

/-- **Vanishing of local homology along compact sets passes along open embeddings.** If local
homology along compact subsets of a Hausdorff space `N` vanishes above degree `n`, and `j : M → N`
is an open embedding, then local homology along compact subsets of `M` vanishes above degree `n`:
by excision it is the local homology of `N` along the compact image. -/
theorem isZero_localHomology_of_isOpenEmbedding_of_isCompact [T2Space N] (hj : IsOpenEmbedding j)
    {n : ℕ} (h : ∀ K : Set N, IsCompact K → ∀ k, n < k → IsZero (localHomology R K k))
    {K : Set M} (hK : IsCompact K) {k : ℕ} (hk : n < k) : IsZero (localHomology R K k) :=
  (isZero_localHomology_iff_of_isOpenEmbedding R j hj (hj.injective.preimage_image K)
    (hK.image j.continuous).isClosed (image_subset_range j K) k).2
    (h _ (hK.image j.continuous) k hk)

/-- **Excision at a point along an open embedding.** An open embedding `j` into a `T₁` space
with `j a = b` induces an isomorphism `Hₖ(M, M ∖ {a}) ≅ Hₖ(N, N ∖ {b})`. -/
theorem isIso_localHomologyMap_singleton_of_isOpenEmbedding [T1Space N] (hj : IsOpenEmbedding j)
    {a : M} {b : N} (hab : j a = b) (h : j ⁻¹' {b} ⊆ {a}) (k : ℕ) :
    IsIso (localHomologyMap R j h k) := by
  subst hab
  exact isIso_localHomologyMap R j hj (by rw [← image_singleton, hj.injective.preimage_image])
    isClosed_singleton (singleton_subset_iff.2 (mem_range_self a)) k

/-- **Morphisms out of local homology at a point are determined near the point.** By excision, two
morphisms out of `Hₖ(N, N ∖ {z})`, for a `T₁` space `N`, agree once they agree after the map induced
by the inclusion of an open neighbourhood `U` of `z`. -/
theorem localHomology_hom_ext_of_isOpen [T1Space N] {U : Set N} (hU : IsOpen U) {z : N}
    (hz : z ∈ U) {k : ℕ} {B : A} {f g : localHomology R ({z} : Set N) k ⟶ B}
    (h : ∀ hι : ContinuousMap.subtypeVal U ⁻¹' {z} ⊆ {⟨z, hz⟩},
      localHomologyMap R (ContinuousMap.subtypeVal U) hι k ≫ f =
        localHomologyMap R (ContinuousMap.subtypeVal U) hι k ≫ g) : f = g := by
  have hι : ContinuousMap.subtypeVal U ⁻¹' {z} ⊆ {⟨z, hz⟩} := fun _ hw ↦ Subtype.ext hw
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding R (ContinuousMap.subtypeVal U)
    hU.isOpenEmbedding_subtypeVal (a := (⟨z, hz⟩ : U)) (b := z) rfl hι k
  exact (cancel_epi _).1 (h hι)

/-- An open embedding `j : M → N` into a `T₁` space identifies the local homology of `M` at `x`
with the local homology of `N` at `j x`. -/
def localHomologyIsoOfIsOpenEmbedding [T1Space N] {j : M → N} (hj : IsOpenEmbedding j) (x : M)
    (k : ℕ) : localHomology R {x} k ≅ localHomology R {j x} k :=
  have h : j ⁻¹' {j x} = {x} := by rw [← image_singleton, hj.injective.preimage_image]
  have := isIso_localHomologyMap R ⟨j, hj.continuous⟩ hj h isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self x)) k
  asIso (localHomologyMap R ⟨j, hj.continuous⟩ h.subset k)

@[simp]
lemma localHomologyIsoOfIsOpenEmbedding_hom [T1Space N] {j : M → N} (hj : IsOpenEmbedding j)
    (x : M) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hj x k).hom =
      localHomologyMap R ⟨j, hj.continuous⟩
        (by rw [ContinuousMap.coe_mk, ← image_singleton, hj.injective.preimage_image]) k :=
  (rfl)

/-- The map of local homology induced by an open embedding undoes the inverse of
`localHomologyIsoOfIsOpenEmbedding`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap [T1Space N] {j : M → N}
    (hj : IsOpenEmbedding j) (x : M) (h : j ⁻¹' {j x} ⊆ {x}) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hj x k).inv ≫ localHomologyMap R ⟨j, hj.continuous⟩ h k =
      𝟙 _ := by
  rw [Iso.inv_comp_eq, Category.comp_id, localHomologyIsoOfIsOpenEmbedding_hom]

/-- If `j : M → N` is an open embedding into a `T₁` space and `s : M → P` lifts `j` through
`π : P → N`, that is `π (s z) = j z` for all `z`, then `s_* ≫ π_*` undoes the inverse of
`localHomologyIsoOfIsOpenEmbedding`. -/
@[reassoc, elementwise]
lemma localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_comp [T1Space N] {j : M → N}
    (hj : IsOpenEmbedding j) (x : M) (π : C(P, N)) (s : C(M, P)) (hπs : ∀ z, π (s z) = j z)
    {T : Set P} (hs : s ⁻¹' T ⊆ {x}) (hπ : π ⁻¹' {j x} ⊆ T) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hj x k).inv ≫ localHomologyMap R s hs k ≫
        localHomologyMap R π hπ k =
      𝟙 _ := by
  rw [localHomologyMap_comp,
    localHomologyMap_congr R (j₂ := ⟨j, hj.continuous⟩) (ContinuousMap.ext hπs) _ k,
    localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap]

/-- **Naturality of the local isomorphisms of an open embedding.** For `j ⁻¹' T ⊆ S` and a point
`x` with `j x ∈ T`, the map `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` induced by `j` followed by restriction
to `j x` is restriction to `x` followed by `localHomologyIsoOfIsOpenEmbedding`. -/
@[reassoc, elementwise nosimp]
lemma localHomologyMap_comp_localHomologyRestriction_singleton [T1Space N] {j : M → N}
    (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) {x : M} (hxT : j x ∈ T)
    (k : ℕ) :
    localHomologyMap R ⟨j, hj.continuous⟩ h k ≫
        localHomologyRestriction R (singleton_subset_iff.2 hxT) k =
      localHomologyRestriction R (singleton_subset_iff.2 (h (mem_preimage.2 hxT))) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom := by
  rw [localHomologyMap_comp_localHomologyRestriction, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyRestriction_comp_localHomologyMap]

/-- The isomorphism of local homology induced by the identity is the identity. -/
@[simp]
lemma localHomologyIsoOfIsOpenEmbedding_id [T1Space M] (x : M) (k : ℕ) :
    localHomologyIsoOfIsOpenEmbedding R IsOpenEmbedding.id x k = Iso.refl _ := by
  ext : 1
  rw [localHomologyIsoOfIsOpenEmbedding_hom, Iso.refl_hom]
  exact (localHomologyMap_id R (S := {x}) (T := {x}) subset_rfl k).trans
    (localHomologyRestriction_refl R {x} k)

/-- The isomorphisms of local homology induced by open embeddings are functorial. -/
@[simp]
lemma localHomologyIsoOfIsOpenEmbedding_trans [T1Space N] [T1Space P] {j : M → N} {j' : N → P}
    (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (x : M) (k : ℕ) :
    localHomologyIsoOfIsOpenEmbedding R hj x k ≪≫ localHomologyIsoOfIsOpenEmbedding R hj' (j x) k =
      localHomologyIsoOfIsOpenEmbedding R (hj'.comp hj) x k := by
  ext : 1
  simp only [Iso.trans_hom, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
  rfl

/-- **Naturality of the local isomorphisms of open embeddings.** If open embeddings
`j : M → N` and `j' : M' → N'` intertwine maps `f : M → M'` and `F : N → N'`, `F ∘ j = j' ∘ f`,
and if `f` sends no point other than `x` to `x'` and `F` no point other than `j x` to `j' x'`, then
the isomorphisms `Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {j x})` and
`Hₖ(M', M' ∖ {x'}) ≅ Hₖ(N', N' ∖ {j' x'})` intertwine the maps they induce on the local homology
at `x` and `j x`. The spaces `N` and `N'` are `T₁`. -/
@[reassoc]
lemma localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap {M' N' : Type w}
    [TopologicalSpace M'] [TopologicalSpace N'] [T1Space N] [T1Space N'] {j : M → N}
    {j' : M' → N'} (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (x : M) (x' : M')
    {f : C(M, M')} {F : C(N, N')} (hfF : ∀ z, F (j z) = j' (f z)) (hf : f ⁻¹' {x'} ⊆ {x})
    (hF : F ⁻¹' {j' x'} ⊆ {j x}) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hj x k).hom ≫ localHomologyMap R F hF k =
      localHomologyMap R f hf k ≫ (localHomologyIsoOfIsOpenEmbedding R hj' x' k).hom := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_comp, localHomologyMap_comp]
  exact localHomologyMap_congr R (ContinuousMap.ext hfF) _ k

/-- **Multiplication by an integer on the local homology at a point of an open subset.** If an
open embedding `j : M → N` into a `T₁` space intertwines self-maps `f` of `M` and `F` of `N`,
`F ∘ j = j ∘ f`, and if `f` sends no point other than `x` to `x` and `F` no point other than `j x`
to `j x`, then `F` acts on the local homology of `N` at `j x` as multiplication by an integer `c`
exactly when `f` acts on the local homology of `M` at `x` as multiplication by `c`. -/
lemma localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding [T1Space N] {j : M → N}
    (hj : IsOpenEmbedding j) (x : M) {f : C(M, M)} {F : C(N, N)} (hfF : ∀ z, F (j z) = j (f z))
    (hf : f ⁻¹' {x} ⊆ {x}) (hF : F ⁻¹' {j x} ⊆ {j x}) (k : ℕ) (c : ℤ) :
    localHomologyMap R F hF k = c • 𝟙 _ ↔ localHomologyMap R f hf k = c • 𝟙 _ :=
  ((localHomologyIsoOfIsOpenEmbedding R hj x k).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap R hj hj x x hfF hf hF k).symm
    c).symm

/-- **A map that is an open embedding near a point induces an isomorphism of local homology.**
Let `N` and `P` be `T₁` spaces, `j : M → N` an open embedding and `g : N → P` a map such that
`g ∘ j` is an open embedding and `j x` is the only point of `N` sent to `g (j x)`. Then `g` induces
an isomorphism
`Hₖ(N, N ∖ {j x}) ≅ Hₖ(P, P ∖ {g (j x)})`. Outside the image of `j`, `g` is only required to
miss `g (j x)`; for the face map of a manifold with corners, `j` is the inclusion of the interior
of the product of the two factors. -/
theorem isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp [T1Space N] [T1Space P]
    (hj : IsOpenEmbedding j) (g : C(N, P)) (hgj : IsOpenEmbedding (g ∘ j)) (x : M)
    (h : g ⁻¹' {g (j x)} ⊆ {j x}) (k : ℕ) : IsIso (localHomologyMap R g h k) := by
  have h₁ : j ⁻¹' {j x} = {x} := by rw [← image_singleton, hj.injective.preimage_image]
  have h₂ : (g.comp j) ⁻¹' {g (j x)} = {x} := by
    rw [ContinuousMap.coe_comp, ← Function.comp_apply (f := g) (g := j) (x := x),
      ← image_singleton, hgj.injective.preimage_image]
  have := isIso_localHomologyMap R j hj h₁ isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self x)) k
  -- The composite with the isomorphism induced by `j` is the isomorphism induced by `g ∘ j`.
  have : IsIso (localHomologyMap R j h₁.subset k ≫ localHomologyMap R g h k) := by
    rw [localHomologyMap_comp]
    exact isIso_localHomologyMap R (g.comp j) hgj h₂ isClosed_singleton
      (singleton_subset_iff.2 (mem_range_self x)) k
  exact IsIso.of_isIso_comp_left (localHomologyMap R j h₁.subset k) _

section Along

variable [T1Space M] {Z U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
  (hUZ : ∀ z ∈ U, z ∈ Z → z = x)

omit [T1Space M] in
include hUZ in
/-- The inclusion of `U` sends at most the point `x` of `U` into `Z`. -/
private lemma preimage_subtypeVal_subset_singleton :
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) ⁻¹' Z ⊆ {(⟨x, hx⟩ : U)} :=
  fun z hz ↦ Subtype.ext (hUZ z.val z.property hz)

/-- For a `T₁` space `M`, the local homology of `M` at `x`, read in `Hₖ(U, U ∖ {x})` through
excision for an open neighbourhood `U` of `x`, and pushed into `Hₖ(M, M ∖ Z)` along the inclusion of
`U`, for a set `Z` meeting `U` at most in `x`. -/
def localHomologyAlong (k : ℕ) : localHomology R ({x} : Set M) k ⟶ localHomology R Z k :=
  (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).inv ≫
    localHomologyMap R ⟨Subtype.val, continuous_subtypeVal⟩
      (preimage_subtypeVal_subset_singleton hx hUZ) k

/-- `localHomologyAlong` is the inverse of the excision isomorphism of `U` followed by the map
induced by the inclusion of `U`. -/
lemma localHomologyAlong_def
    (h : (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) ⁻¹' Z ⊆ {(⟨x, hx⟩ : U)}) (k : ℕ) :
    localHomologyAlong R hU hx hUZ k =
      (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).inv ≫
        localHomologyMap R ⟨Subtype.val, continuous_subtypeVal⟩ h k :=
  (rfl)

/-- Followed by the map induced by `g : M → P`, `localHomologyAlong` is the inverse of the excision
isomorphism of `U` followed by the map induced by the restriction of `g` to `U`. -/
@[reassoc, elementwise]
lemma localHomologyAlong_comp_localHomologyMap (g : C(M, P)) {W : Set P} (hW : g ⁻¹' W ⊆ Z)
    (h : (g.comp ⟨Subtype.val, continuous_subtypeVal⟩) ⁻¹' W ⊆ {(⟨x, hx⟩ : U)}) (k : ℕ) :
    localHomologyAlong R hU hx hUZ k ≫ localHomologyMap R g hW k =
      (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).inv ≫
        localHomologyMap R (g.comp ⟨Subtype.val, continuous_subtypeVal⟩) h k := by
  rw [localHomologyAlong, Category.assoc, localHomologyMap_comp]

/-- Restricting `localHomologyAlong` to `x ∈ Z` gives back the local homology at `x`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma localHomologyAlong_comp_localHomologyRestriction_self (hxZ : x ∈ Z) (k : ℕ) :
    localHomologyAlong R hU hx hUZ k ≫
      localHomologyRestriction R (singleton_subset_iff.2 hxZ) k = 𝟙 _ := by
  rw [localHomologyAlong, Category.assoc, localHomologyMap_comp_localHomologyRestriction,
    localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap]

/-- `localHomologyAlong` restricts to `0` at every point of `Z` other than `x`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma localHomologyAlong_comp_localHomologyRestriction_of_ne {z : M} (hz : z ∈ Z) (hzx : z ≠ x)
    (k : ℕ) :
    localHomologyAlong R hU hx hUZ k ≫ localHomologyRestriction R (singleton_subset_iff.2 hz) k =
      0 := by
  -- No point of `U` lies over `z ≠ x`.
  rw [localHomologyAlong, Category.assoc,
    localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range R _ _ hz
      (by rintro ⟨w, rfl⟩; exact hzx (hUZ w.val w.property hz)), comp_zero]

end Along

end OpenEmbedding

section Transport

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E N] {j : M → N}

/-- Along a path in a compact convex set of a chart of `M`, the transport of local homology of `N`
along the image path, read through the isomorphisms induced by `j`, is the comparison through
that set. This is the defining property of the transport of `M`. -/
private lemma localHomologyRestriction_comp_conj (hj : IsOpenEmbedding j) (k : ℕ)
    (φ : OpenPartialHomeomorph M E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K) :
    localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom ≫
          localHomologyTransport R N E k (Path.Homotopic.Quotient.mk (γ.map hj.continuous) :
            FundamentalGroupoid.mk (j x) ⟶ FundamentalGroupoid.mk (j y)) ≫
            (localHomologyIsoOfIsOpenEmbedding R hj y k).inv =
      localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k := by
  have : Nonempty M := ⟨x⟩
  -- The chart `φ`, read on the open subset `j(M)` of `N`.
  let ψ : OpenPartialHomeomorph N E := (hj.toOpenPartialHomeomorph j).symm.trans φ
  have hψ (z : E) : ψ.symm z = j (φ.symm z) := (rfl)
  have hKψ : K ⊆ ψ.target := fun z hz ↦ ⟨hKφ hz, mem_univ _⟩
  -- `j` carries the compact set `φ.symm '' K` onto `ψ.symm '' K`.
  have hpre : j ⁻¹' (ψ.symm '' K) ⊆ φ.symm '' K := by
    rintro w ⟨z, hz, hzw⟩
    exact ⟨z, hz, hj.injective ((hψ z).symm.trans hzw)⟩
  have hγ' (s : unitInterval) : γ.map hj.continuous s ∈ ψ.symm '' K := by
    obtain ⟨z, hz, hzs⟩ := hγ s
    exact ⟨z, hz, by rw [hψ, hzs, Path.map_coe, Function.comp_apply]⟩
  have hjx : j x ∈ ψ.symm '' K := (γ.map hj.continuous).source ▸ hγ' 0
  have hjy : j y ∈ ψ.symm '' K := (γ.map hj.continuous).target ▸ hγ' 1
  have hN := localHomologyRestriction_comp_localHomologyTransport R ψ hK hKc hKψ
    (γ.map hj.continuous) hγ' k
  -- Restricting to an endpoint commutes with the maps induced by `j`.
  have hx : localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
      (localHomologyIsoOfIsOpenEmbedding R hj x k).hom =
        localHomologyMap R ⟨j, hj.continuous⟩ hpre k ≫
          localHomologyRestriction R (singleton_subset_iff.2 hjx) k := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_comp_localHomologyRestriction]
  have hy : localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k ≫
      (localHomologyIsoOfIsOpenEmbedding R hj y k).hom =
        localHomologyMap R ⟨j, hj.continuous⟩ hpre k ≫
          localHomologyRestriction R (singleton_subset_iff.2 hjy) k := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_comp_localHomologyRestriction]
  rw [← Iso.eq_comp_inv] at hy
  rw [hy, reassoc_of% hx, reassoc_of% hN, Category.assoc]

/-- **Open embeddings intertwine the transport of local homology.** For an open embedding
`j : M → N` of Hausdorff spaces modelled on the same finite-dimensional real normed space, the
isomorphisms `Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {j x})` induced by `j` carry the transport of local
homology of `M` along a path class to the transport of local homology of `N` along its image. -/
@[reassoc]
theorem localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom [T2Space M]
    [ChartedSpace E M] (hj : IsOpenEmbedding j) (k : ℕ) {x y : FundamentalGroupoid M}
    (f : x ⟶ y) :
    localHomologyTransport R M E k f ≫ (localHomologyIsoOfIsOpenEmbedding R hj y.as k).hom =
      (localHomologyIsoOfIsOpenEmbedding R hj x.as k).hom ≫
        localHomologyTransport R N E k (x := (FundamentalGroupoid.map ⟨j, hj.continuous⟩).obj x)
          (y := (FundamentalGroupoid.map ⟨j, hj.continuous⟩).obj y)
          ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f) := by
  set F := FundamentalGroupoid.map ⟨j, hj.continuous⟩
  -- The isomorphisms induced by `j`, with targets indexed by the image objects of the
  -- fundamental groupoid, so that composites with the transport of `N` typecheck syntactically.
  let I (z : FundamentalGroupoid M) : localHomology R {z.as} k ≅
      localHomology R {(F.obj z).as} k :=
    localHomologyIsoOfIsOpenEmbedding R hj z.as k
  have key := eq_localHomologyTransport R k
    (fun {x y} f ↦ (I x).hom ≫ localHomologyTransport R N E k (F.map f) ≫ (I y).inv)
    (fun f g ↦ by
      rw [Functor.map_comp, localHomologyTransport_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
    (@fun φ _ hK hKc hKφ _ _ γ hγ ↦ localHomologyRestriction_comp_conj R hj k φ hK hKc hKφ γ hγ) f
  have h : localHomologyTransport R M E k f ≫ (I y).hom =
      (I x).hom ≫ localHomologyTransport R N E k (F.map f) := by
    rw [← key]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h

end Transport

end TauCeti
