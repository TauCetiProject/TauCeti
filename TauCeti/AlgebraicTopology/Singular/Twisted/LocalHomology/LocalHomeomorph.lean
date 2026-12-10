/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Restriction

/-!
# Local homology with local coefficients along local homeomorphisms

Let `L` be a local coefficient system on a space `N`. A continuous map `j : M ⟶ N` with
`j ⁻¹' T ⊆ S` induces a map `Hₖ(M, M ∖ S; j*L) ⟶ Hₖ(N, N ∖ T; L)` of local homology with local
coefficients, with the coefficients on the source pulled back along `j`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`). These maps compose, once the iterated
pullback of `L` is identified with its pullback along the composite
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_comp`), are natural in the coefficients
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_naturality`), and the identity induces the
restriction maps of local homology
(`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_twistedLocalHomologyMap_id`).

If `j` is an open embedding, `T` is closed and lies in the image of `j`, and `S = j ⁻¹' T`, this map
is an isomorphism (`TauCeti.LocalCoefficientSystem.isIso_twistedLocalHomologyMap`): by excision with
local coefficients, local homology along `T` only sees the open neighbourhood `j(M)` of `T`, which
`j` identifies with `M`. In particular an open embedding into a `T₁` space identifies
`Hₖ(M, M ∖ {x}; j*L)` with `Hₖ(N, N ∖ {j x}; L)`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsOpenEmbedding`).

A local homeomorphism `π : M ⟶ N` between `T₁` spaces, such as a covering map, is an open embedding
near each point, so it identifies `Hₖ(M, M ∖ {x}; π*L)` with `Hₖ(N, N ∖ {π x}; L)`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`). The identification
is read through any open embedding `j : W ⟶ M` along which `j ≫ π` is again an open embedding, so it
does not depend on the neighbourhood of `x` used to define it, and it is the excision isomorphism
when `π` itself is an open embedding. Maps intertwining two local homeomorphisms commute with these
isomorphisms, and so do maps over the base, such as deck transformations of a covering.

This is the counterpart with local coefficients of `TauCeti.localHomologyIsoOfIsLocalHomeomorph`.
Over a covering space `E → B` with coefficients pulled back from a local system `L` on `B`, it reads
the local homology of `E` at each point of a fibre as the local homology of `B` at the base point
with coefficients in `L`. For the orientation double cover of a manifold and `L` the orientation
local system, it compares the local homology of the cover at each of the two points over `b` with
the twisted local homology of the manifold at `b`; by the naturality over the base, the deck
transformation exchanging the two points intertwines the two comparisons.

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`: the map
  `Hₖ(M, M ∖ S; j*L) ⟶ Hₖ(N, N ∖ T; L)` induced by `j : M ⟶ N` with `j ⁻¹' T ⊆ S`.
* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsOpenEmbedding`: for an open embedding
  `j`, the isomorphism `Hₖ(M, M ∖ {x}; j*L) ≅ Hₖ(N, N ∖ {j x}; L)`.
* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`: for a local
  homeomorphism `π`, the isomorphism `Hₖ(M, M ∖ {x}; π*L) ≅ Hₖ(N, N ∖ {π x}; L)`.

## Main results

All in the namespace `TauCeti.LocalCoefficientSystem`:

* `isIso_twistedLocalHomologyMap`: excision along an open embedding, with local coefficients.
* `twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_hom`: the excision isomorphisms are
  functorial.
* `twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom`
  : the isomorphism of a local homeomorphism `π`, restricted along an open embedding `j` with
  `j ≫ π` an open embedding, is the excision isomorphism of `j ≫ π`.
* `twistedLocalHomologyIsoOfIsLocalHomeomorph_eq_symm_trans`: the isomorphism read on any open set
  on which `π` is an open embedding.
* `twistedLocalHomologyIsoOfIsLocalHomeomorph_eq_twistedLocalHomologyIsoOfIsOpenEmbedding`: for an
  open embedding it is the excision isomorphism.
* `twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom`: maps intertwining
  two local homeomorphisms commute with their isomorphisms, and
  `twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_of_comp_eq` the same
  for maps over the base.

## Implementation notes

Composites of these maps carry their coefficients through iterated pullbacks, which agree with the
pullback along the composite only up to an equality of local systems
(`TauCeti.LocalCoefficientSystem.pullback_obj_comp`). The statements therefore insert the
corresponding `eqToHom` coefficient maps, and the proofs compare composites through a private map
`mapOfEq` that absorbs such an equality.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local homology and its excision into a neighbourhood) and Section 3.H (local
  coefficients).
-/

public section

noncomputable section

open CategoryTheory Set Topology

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {M N P : TopCat.{v}}

/-- An injective map sends no point other than `x` to `f x`. Stated with its own type, so that the
local homology maps below carry a proof whose type does not depend on unfolding `Injective`. -/
private lemma preimage_singleton_subset {X Y : Type*} {f : X → Y} (hf : f.Injective) (x : X) :
    f ⁻¹' {f x} ⊆ {x} :=
  fun _ hy ↦ hf hy

section Map

/-- The map of pairs `(M, M ∖ S) ⟶ (N, N ∖ T)` given by `j : M ⟶ N` with `j ⁻¹' T ⊆ S`. It is
`TopPair.ofSubsetMap j` written out, so that its ambient component is `j` by definition. -/
private abbrev complPairMap (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) :
    TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Tᶜ :=
  have hj : MapsTo j Sᶜ Tᶜ := fun _ hx hxT ↦ hx (h hxT)
  TopPair.ofHom j (TopCat.ofHom ⟨hj.restrict, j.hom.continuous.restrict hj⟩)

variable (L : LocalCoefficientSystem.{u, v, max v w} R N)

/-- **The map of local homology with local coefficients** induced by a continuous map
`j : M ⟶ N` with `j ⁻¹' T ⊆ S`: the map `Hₖ(M, M ∖ S; j*L) ⟶ Hₖ(N, N ∖ T; L)` of the map of pairs
`j : (M, M ∖ S) ⟶ (N, N ∖ T)`, with the pulled-back coefficients on its source. This is the
twisted counterpart of `TauCeti.localHomologyMap`. -/
def twistedLocalHomologyMap (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    ((pullback j.hom).obj L).twistedLocalHomology S k ⟶ L.twistedLocalHomology T k :=
  TopPair.twistedHomologyMap (complPairMap j h) L k

/-- `TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap` is the map of relative twisted homology
induced by the map of pairs `(M, M ∖ S) ⟶ (N, N ∖ T)` with ambient component `j`. -/
theorem twistedLocalHomologyMap_def (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S)
    (k : ℕ) :
    L.twistedLocalHomologyMap j h k =
      TopPair.twistedHomologyMap
        (TopPair.ofHom j (TopCat.ofHom
          ⟨MapsTo.restrict j Sᶜ Tᶜ ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)),
            j.hom.continuous.restrict ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))⟩) :
          TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Tᶜ) L k :=
  (rfl)

/-- **Naturality of the passage to twisted local homology.** The image in `Hₖ(N, N ∖ T; L)` of the
pushforward `j_* α` of a class of `Hₖ(M; j*L)` is the image under the map of twisted local homology
of the image of `α` in `Hₖ(M, M ∖ S; j*L)`. -/
@[reassoc]
theorem twistedHomologyMap_comp_twistedHomologyπ (j : M ⟶ N) {S : Set M} {T : Set N}
    (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    twistedHomologyMap j L k ≫ (TopPair.ofSubset Tᶜ).twistedHomologyπ L k =
      (TopPair.ofSubset Sᶜ).twistedHomologyπ ((pullback j.hom).obj L) k ≫
        L.twistedLocalHomologyMap j h k :=
  TopPair.twistedHomologyπ_naturality (complPairMap j h) L k

/-- **Functoriality of the maps of twisted local homology.** The maps induced by `j` and `j'`
compose to the map induced by `j ≫ j'`, once the iterated pullback of the coefficients is
identified with the pullback along the composite. -/
@[reassoc]
theorem twistedLocalHomologyMap_comp (K : LocalCoefficientSystem.{u, v, max v w} R P)
    (j : M ⟶ N) (j' : N ⟶ P) {S : Set M} {T : Set N} {W : Set P} (h : j ⁻¹' T ⊆ S)
    (h' : j' ⁻¹' W ⊆ T) (k : ℕ) :
    ((pullback j'.hom).obj K).twistedLocalHomologyMap j h k ≫ K.twistedLocalHomologyMap j' h' k =
      (TopPair.ofSubset Sᶜ).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_comp j.hom j'.hom K).symm) k ≫
        K.twistedLocalHomologyMap (j ≫ j') ((preimage_mono h').trans h) k := by
  have hw : complPairMap j h ≫ complPairMap j' h' =
      complPairMap (j ≫ j') ((preimage_mono h').trans h) := by
    ext x : 3 <;> rfl
  rw [twistedLocalHomologyMap, twistedLocalHomologyMap, twistedLocalHomologyMap]
  refine (TopPair.twistedHomologyMap_comp_of_comp_eq _ _ K hw k).trans ?_
  congr 2
  ext x : 2
  -- Both coefficient maps are identities of the same fibre of `K`, written as `eqToHom`s between
  -- fibres that agree only up to unfolding the pullbacks.
  erw [TopPair.fstPullbackCompIso_inv_app, eqToHom_app]
  rfl

/-- **Naturality of the maps of twisted local homology in the coefficients.** A morphism
`η : L ⟶ L'` of local systems on `N` commutes with the maps induced by `j`, acting on the source
through its pullback along `j`. -/
@[reassoc]
theorem twistedLocalHomologyMap_naturality {L' : LocalCoefficientSystem.{u, v, max v w} R N}
    (η : L ⟶ L') (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    L.twistedLocalHomologyMap j h k ≫ (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap η k =
      (TopPair.ofSubset Sᶜ).twistedHomologyCoefficientMap ((pullback j.hom).map η) k ≫
        L'.twistedLocalHomologyMap j h k :=
  TopPair.twistedHomologyMap_naturality (complPairMap j h) L η k

/-- **The map induced by the identity is the restriction.** For `S ⊆ T`, the restriction
`Hₖ(M, M ∖ T; L) ⟶ Hₖ(M, M ∖ S; L)` is the map of twisted local homology induced by the identity
of `M`, after the identification of `L` with its pullback along the identity. -/
theorem twistedHomologyCoefficientMap_comp_twistedLocalHomologyMap_id
    (L : LocalCoefficientSystem.{u, v, max v w} R M) {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap ((pullbackIdIso M).inv.app L) k ≫
        L.twistedLocalHomologyMap (𝟙 M) h k =
      L.twistedHomologyComplRestriction h k := by
  rw [twistedHomologyComplRestriction_def]
  rfl

end Map

/-! ### Maps with identified coefficients

Composites of the maps of twisted local homology carry their coefficients through iterated
pullbacks, which agree with one another only up to equality. The helper `mapOfEq` absorbs such an
equality into the map, so that composites can be compared by comparing their underlying continuous
maps (`mapOfEq_comp`, `mapOfEq_congr`). -/

section MapOfEq

/-- The map of twisted local homology induced by `j`, with its source coefficients `K` identified
with `j*L` along the equality `e`. -/
private def mapOfEq {K : LocalCoefficientSystem.{u, v, max v w} R M}
    {L : LocalCoefficientSystem.{u, v, max v w} R N} (j : M ⟶ N) (e : K = (pullback j.hom).obj L)
    {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    K.twistedLocalHomology S k ⟶ L.twistedLocalHomology T k :=
  (TopPair.ofSubset Sᶜ).twistedHomologyCoefficientMap (eqToHom e) k ≫
    L.twistedLocalHomologyMap j h k

private lemma mapOfEq_rfl (L : LocalCoefficientSystem.{u, v, max v w} R N) (j : M ⟶ N)
    {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    mapOfEq (K := (pullback j.hom).obj L) j rfl h k = L.twistedLocalHomologyMap j h k :=
  (TopPair.twistedHomologyCoefficientMap_id _ _ k =≫ _).trans (Category.id_comp _)

private lemma mapOfEq_comp {K : LocalCoefficientSystem.{u, v, max v w} R M}
    {L : LocalCoefficientSystem.{u, v, max v w} R N}
    {Q : LocalCoefficientSystem.{u, v, max v w} R P} (j : M ⟶ N) (j' : N ⟶ P)
    (e : K = (pullback j.hom).obj L) (e' : L = (pullback j'.hom).obj Q) {S : Set M} {T : Set N}
    {W : Set P} (h : j ⁻¹' T ⊆ S) (h' : j' ⁻¹' W ⊆ T) (k : ℕ) :
    mapOfEq j e h k ≫ mapOfEq j' e' h' k =
      mapOfEq (j ≫ j')
        (e.trans ((congrArg (pullback j.hom).obj e').trans (pullback_obj_comp j.hom j'.hom Q).symm))
        ((preimage_mono h').trans h) k := by
  subst e' e
  rw [mapOfEq_rfl, mapOfEq_rfl, twistedLocalHomologyMap_comp]
  rfl

private lemma mapOfEq_congr {K : LocalCoefficientSystem.{u, v, max v w} R M}
    {L : LocalCoefficientSystem.{u, v, max v w} R N} {j j' : M ⟶ N} (hj : j = j')
    (e : K = (pullback j.hom).obj L) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    mapOfEq j e h k = mapOfEq j' (hj ▸ e) (hj ▸ h) k := by
  subst hj
  rfl

private lemma twistedHomologyCoefficientMap_eqToHom_comp_mapOfEq
    {K K' : LocalCoefficientSystem.{u, v, max v w} R M}
    {L : LocalCoefficientSystem.{u, v, max v w} R N} (e₀ : K = K') (j : M ⟶ N)
    (e : K' = (pullback j.hom).obj L) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    (TopPair.ofSubset Sᶜ).twistedHomologyCoefficientMap (eqToHom e₀) k ≫ mapOfEq j e h k =
      mapOfEq j (e₀.trans e) h k := by
  subst e₀
  exact (TopPair.twistedHomologyCoefficientMap_id _ _ k =≫ _).trans (Category.id_comp _)

@[reassoc]
private lemma mapOfEq_comp_twistedHomologyCoefficientMap_eqToHom
    {K : LocalCoefficientSystem.{u, v, max v w} R M}
    {L L' : LocalCoefficientSystem.{u, v, max v w} R N} (j : M ⟶ N)
    (e : K = (pullback j.hom).obj L) (e₁ : L = L') {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S)
    (k : ℕ) :
    mapOfEq j e h k ≫ (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap (eqToHom e₁) k =
      mapOfEq j (e.trans (congrArg (pullback j.hom).obj e₁)) h k := by
  subst e₁
  exact (_ ≫= TopPair.twistedHomologyCoefficientMap_id _ _ k).trans (Category.comp_id _)

/-- Two composites of maps with identified coefficients agree when the composites of their
underlying continuous maps do. -/
private lemma mapOfEq_comp_mapOfEq_eq {N' : TopCat.{v}}
    {K : LocalCoefficientSystem.{u, v, max v w} R M}
    {L : LocalCoefficientSystem.{u, v, max v w} R N}
    {L' : LocalCoefficientSystem.{u, v, max v w} R N'}
    {Q : LocalCoefficientSystem.{u, v, max v w} R P} {a : M ⟶ N} {b : N ⟶ P} {a' : M ⟶ N'}
    {b' : N' ⟶ P} (hw : a ≫ b = a' ≫ b') (e₁ : K = (pullback a.hom).obj L)
    (e₂ : L = (pullback b.hom).obj Q) (e₃ : K = (pullback a'.hom).obj L')
    (e₄ : L' = (pullback b'.hom).obj Q) {S : Set M} {T : Set N} {T' : Set N'} {W : Set P}
    (h₁ : a ⁻¹' T ⊆ S) (h₂ : b ⁻¹' W ⊆ T) (h₃ : a' ⁻¹' T' ⊆ S) (h₄ : b' ⁻¹' W ⊆ T') (k : ℕ) :
    mapOfEq a e₁ h₁ k ≫ mapOfEq b e₂ h₂ k = mapOfEq a' e₃ h₃ k ≫ mapOfEq b' e₄ h₄ k := by
  rw [mapOfEq_comp, mapOfEq_comp, mapOfEq_congr hw]

private lemma twistedHomologyComplRestriction_eq_mapOfEq
    (L : LocalCoefficientSystem.{u, v, max v w} R M) {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    L.twistedHomologyComplRestriction h k = mapOfEq (𝟙 M) (pullback_obj_id M L).symm h k := by
  rw [← twistedHomologyCoefficientMap_comp_twistedLocalHomologyMap_id,
    pullbackIdIso_inv_app_eq_eqToHom]
  rfl

end MapOfEq

section OpenEmbedding

variable (L : LocalCoefficientSystem.{u, v, max v w} R N)

/-- **Excision along an open embedding, with local coefficients.** If `j : M ⟶ N` is an open
embedding, `T` is closed and lies in the image of `j`, and `S = j ⁻¹' T`, then `j` induces an
isomorphism `Hₖ(M, M ∖ S; j*L) ≅ Hₖ(N, N ∖ T; L)`. -/
theorem isIso_twistedLocalHomologyMap (j : M ⟶ N) (hj : IsOpenEmbedding j) {S : Set M}
    {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    IsIso (L.twistedLocalHomologyMap j h.subset k) := by
  rw [twistedLocalHomologyMap]
  refine TopPair.isIso_twistedHomologyMap_of_open_cover (complPairMap j h.subset) L
    hj.isEmbedding ?_
    (fun b : Bool ↦ (if b then Tᶜ else range ⇑j : Set N)) (fun b ↦ ?_) ?_ (fun b ↦ ?_) k
  · intro x hx
    rw [TopPair.range_ofSubset_map] at hx ⊢
    exact fun hxS ↦ hx (h.symm.subset hxS)
  · cases b
    · exact hj.isOpen_range
    · exact hT.isOpen_compl
  · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : y ∈ T
    · exact ⟨false, hTj hy⟩
    · exact ⟨true, hy⟩
  · cases b
    · exact Or.inr subset_rfl
    · exact Or.inl (TopPair.range_ofSubset_map (B := Tᶜ)).symm.subset

variable [T1Space N]

/-- **Excision at a point along an open embedding, with local coefficients.** An open embedding
`j : M ⟶ N` into a `T₁` space identifies the local homology of `M` at `x`, with coefficients
pulled back along `j`, with the local homology of `N` at `j x`:
`Hₖ(M, M ∖ {x}; j*L) ≅ Hₖ(N, N ∖ {j x}; L)`. -/
def twistedLocalHomologyIsoOfIsOpenEmbedding {j : M ⟶ N} (hj : IsOpenEmbedding j) (x : M)
    (k : ℕ) :
    ((pullback j.hom).obj L).twistedLocalHomology {x} k ≅ L.twistedLocalHomology {j x} k :=
  have h : j ⁻¹' {j x} = {x} := by rw [← image_singleton, hj.injective.preimage_image]
  have := L.isIso_twistedLocalHomologyMap j hj h isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self x)) k
  asIso (L.twistedLocalHomologyMap j h.subset k)

/-- The forward map of the excision isomorphism of `j` at `x` is the map of twisted local homology
induced by `j`. -/
@[simp]
lemma twistedLocalHomologyIsoOfIsOpenEmbedding_hom {j : M ⟶ N} (hj : IsOpenEmbedding j) (x : M)
    (k : ℕ) :
    (L.twistedLocalHomologyIsoOfIsOpenEmbedding hj x k).hom =
      L.twistedLocalHomologyMap j (image_singleton ▸ (hj.injective.preimage_image {x}).subset) k :=
  (rfl)

/-- **Functoriality of excision along open embeddings.** For open embeddings `j : M ⟶ N` and
`j' : N ⟶ P`, the isomorphism of `j` at `x` followed by that of `j'` at `j x` is the isomorphism of
`j ≫ j'` at `x`, once the iterated pullback of the coefficients is identified with the pullback
along the composite. -/
theorem twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_hom [T1Space P]
    (K : LocalCoefficientSystem.{u, v, max v w} R P) {j : M ⟶ N} {j' : N ⟶ P}
    (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (x : M) (k : ℕ) :
    (((pullback j'.hom).obj K).twistedLocalHomologyIsoOfIsOpenEmbedding hj x k).hom ≫
        (K.twistedLocalHomologyIsoOfIsOpenEmbedding hj' (j x) k).hom =
      (TopPair.ofSubset ({x}ᶜ : Set M)).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_comp j.hom j'.hom K).symm) k ≫
        (K.twistedLocalHomologyIsoOfIsOpenEmbedding (j := j ≫ j') (hj'.comp hj) x k).hom := by
  simp only [twistedLocalHomologyIsoOfIsOpenEmbedding_hom]
  exact twistedLocalHomologyMap_comp K j j' _ _ k

end OpenEmbedding

section LocalHomeomorph

variable [T1Space M] [T1Space N] {π : M ⟶ N} (L : LocalCoefficientSystem.{u, v, max v w} R N)

/-- The inclusion of a subset `S` of `M`, as a morphism of `TopCat`. -/
private abbrev incl (S : Set M) : TopCat.of S ⟶ M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The isomorphism `Hₖ(M, M ∖ {x}; π*L) ≅ Hₖ(N, N ∖ {π x}; L)` read through an open set `S ∋ x`
on which `π` is an open embedding: excision into `S`, followed by the map induced by `π` on `S`. -/
private def isoOfOpen {S : Set M} (hS : IsOpen S) (hπS : IsOpenEmbedding (incl S ≫ π)) {x : M}
    (hx : x ∈ S) (k : ℕ) :
    ((pullback π.hom).obj L).twistedLocalHomology {x} k ≅ L.twistedLocalHomology {π x} k :=
  (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding (j := incl S)
      hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).symm ≪≫
    (TopPair.ofSubset ({⟨x, hx⟩}ᶜ : Set (TopCat.of S))).twistedHomologyCoefficientIso
      (eqToIso (pullback_obj_comp (incl S).hom π.hom L).symm) k ≪≫
    L.twistedLocalHomologyIsoOfIsOpenEmbedding hπS ⟨x, hx⟩ k

/-- Through the inclusion of `S`, the isomorphism `isoOfOpen` is the map induced by `π` on `S`. -/
private lemma twistedLocalHomologyMap_incl_comp_isoOfOpen_hom {S : Set M} (hS : IsOpen S)
    (hπS : IsOpenEmbedding (incl S ≫ π)) {x : M} (hx : x ∈ S) (k : ℕ) :
    ((pullback π.hom).obj L).twistedLocalHomologyMap (incl S)
        (preimage_singleton_subset (f := incl S) Subtype.val_injective ⟨x, hx⟩) k ≫
        (isoOfOpen L hS hπS hx k).hom =
      mapOfEq (incl S ≫ π) (pullback_obj_comp (incl S).hom π.hom L).symm
        (preimage_singleton_subset hπS.injective ⟨x, hx⟩) k := by
  -- The map induced by the inclusion is the forward map of the excision isomorphism of `incl S`,
  -- which cancels against its inverse in `isoOfOpen`.
  exact (Iso.hom_inv_id_assoc (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := incl S) hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k) _).trans
      (TopPair.twistedHomologyCoefficientIso_hom _ _ =≫ _)

/-- Read through an open set `S` on which `π` is an open embedding, the isomorphism of local
homology induced by `π` restricts along every open embedding `j` with `j ≫ π` an open embedding. -/
private lemma twistedLocalHomologyMap_comp_isoOfOpen_hom {W : TopCat.{v}} {S : Set M}
    (hS : IsOpen S) (hπS : IsOpenEmbedding (incl S ≫ π)) {j : W ⟶ M} (hj : IsOpenEmbedding j)
    (hπj : IsOpenEmbedding (j ≫ π)) {w : W} (hw : j w ∈ S) (k : ℕ) :
    ((pullback π.hom).obj L).twistedLocalHomologyMap j (preimage_singleton_subset hj.injective w)
        k ≫ (isoOfOpen L hS hπS hw k).hom =
      mapOfEq (j ≫ π) (pullback_obj_comp j.hom π.hom L).symm
        (preimage_singleton_subset hπj.injective w) k := by
  have : T1Space W := hj.isEmbedding.t1Space
  -- Compare on the open set `V = j⁻¹(S)`, which `j` maps into `S` by `j'`.
  have hV : IsOpen (j ⁻¹' S) := hS.preimage j.hom.continuous
  let j' : TopCat.of (j ⁻¹' S) ⟶ TopCat.of S :=
    TopCat.ofHom ⟨fun z ↦ ⟨j z, z.property⟩, by fun_prop⟩
  have hsq : incl (j ⁻¹' S) ≫ j = j' ≫ incl S := rfl
  -- The map induced by the inclusion of `V` is an isomorphism at `w`, so it can be cancelled.
  rw [← cancel_epi
    (((pullback j.hom).obj ((pullback π.hom).obj L)).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := incl (j ⁻¹' S)) hV.isOpenEmbedding_subtypeVal ⟨w, hw⟩ k).hom,
    twistedLocalHomologyIsoOfIsOpenEmbedding_hom, ← mapOfEq_rfl, ← mapOfEq_rfl,
    ← Category.assoc, mapOfEq_comp_mapOfEq_eq hsq rfl rfl
      (by simp only [← pullback_obj_comp]; rfl) rfl _ _
      (T' := {⟨j w, hw⟩})
      (preimage_singleton_subset (f := j') (fun _ _ h ↦ Subtype.ext (hj.injective
        (congrArg Subtype.val h))) ⟨w, hw⟩)
      (preimage_singleton_subset (f := incl S) Subtype.val_injective ⟨j w, hw⟩),
    Category.assoc, mapOfEq_rfl, twistedLocalHomologyMap_incl_comp_isoOfOpen_hom, mapOfEq_comp,
    mapOfEq_comp]
  exact mapOfEq_congr rfl _ _ k

omit [T1Space M] [T1Space N] in
/-- On the source of a chart of `π`, the inclusion followed by `π` is an open embedding. -/
private lemma isOpenEmbedding_incl_comp {e : OpenPartialHomeomorph M N} (he : ⇑π = e) :
    IsOpenEmbedding (incl e.source ≫ π) := by
  have : ⇑(incl e.source ≫ π) = e ∘ (Subtype.val : e.source → M) :=
    funext fun z ↦ congrFun he z.val
  rw [this]
  exact e.isOpenEmbedding_restrict

/-- **The local homology isomorphism of a local homeomorphism, with local coefficients.** A local
homeomorphism `π : M ⟶ N` between `T₁` spaces identifies the local homology of `M` at `x`, with
coefficients pulled back along `π`, with the local homology of `N` at `π x`:
`Hₖ(M, M ∖ {x}; π*L) ≅ Hₖ(N, N ∖ {π x}; L)`. It is excision into an open neighbourhood of `x` on
which `π` is an open embedding, followed by the map induced by `π` there, and does not depend on
that neighbourhood
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph_eq_symm_trans`). -/
def twistedLocalHomologyIsoOfIsLocalHomeomorph (hπ : IsLocalHomeomorph π) (x : M) (k : ℕ) :
    ((pullback π.hom).obj L).twistedLocalHomology {x} k ≅ L.twistedLocalHomology {π x} k :=
  let e : OpenPartialHomeomorph M N := Classical.choose (hπ x)
  have he : x ∈ e.source ∧ ⇑π = e := Classical.choose_spec (hπ x)
  isoOfOpen L e.open_source (isOpenEmbedding_incl_comp he.2) he.1 k

/-- **The local homology isomorphism of a local homeomorphism, along an open embedding.** For an
open embedding `j : W ⟶ M` such that `j ≫ π` is an open embedding, the excision isomorphism of `j`
at `w` followed by the isomorphism of `π` at `j w` is the excision isomorphism of `j ≫ π` at `w`,
once the iterated pullback of the coefficients is identified with the pullback along `j ≫ π`. -/
@[reassoc]
theorem
    twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom
    {W : TopCat.{v}} (hπ : IsLocalHomeomorph π) {j : W ⟶ M} (hj : IsOpenEmbedding j)
    (hπj : IsOpenEmbedding (j ≫ π)) (w : W) (k : ℕ) :
    (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding hj w k).hom ≫
        (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ (j w) k).hom =
      (TopPair.ofSubset ({w}ᶜ : Set W)).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_comp j.hom π.hom L).symm) k ≫
        (L.twistedLocalHomologyIsoOfIsOpenEmbedding hπj w k).hom :=
  twistedLocalHomologyMap_comp_isoOfOpen_hom L (Classical.choose (hπ (j w))).open_source _ hj hπj
    _ k

/-- The forward map of the isomorphism of `π`, after a map with identified coefficients induced by
an open embedding `j` with `j ≫ π` an open embedding. -/
@[reassoc]
private lemma mapOfEq_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom {W : TopCat.{v}}
    (hπ : IsLocalHomeomorph π) {K : LocalCoefficientSystem.{u, v, max v w} R W} {j : W ⟶ M}
    (hj : IsOpenEmbedding j) (hπj : IsOpenEmbedding (j ≫ π))
    (e : K = (pullback j.hom).obj ((pullback π.hom).obj L)) (w : W) (k : ℕ) :
    mapOfEq j e (preimage_singleton_subset hj.injective w) k ≫
        (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ (j w) k).hom =
      mapOfEq (j ≫ π) (e.trans (pullback_obj_comp j.hom π.hom L).symm)
        (preimage_singleton_subset hπj.injective w) k :=
  (Category.assoc _ _ _).trans ((_ ≫= twistedLocalHomologyMap_comp_isoOfOpen_hom L
    (Classical.choose (hπ (j w))).open_source _ hj hπj _ k).trans
      (twistedHomologyCoefficientMap_eqToHom_comp_mapOfEq _ _ _ _ k))

/-- **The local homology isomorphism of a local homeomorphism on a chosen neighbourhood.** On an
open set `S ∋ x` on which `π` is an open embedding, the isomorphism of `π` is the inverse of
excision into `S`, followed by the identification of the coefficients and the excision isomorphism
of `π` restricted to `S`. -/
theorem twistedLocalHomologyIsoOfIsLocalHomeomorph_eq_symm_trans (hπ : IsLocalHomeomorph π)
    {S : Set M} (hS : IsOpen S)
    (hπS : IsOpenEmbedding (π ∘ (Subtype.val : S → M))) {x : M} (hx : x ∈ S) (k : ℕ) :
    L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k =
      (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) hS.isOpenEmbedding_subtypeVal
          ⟨x, hx⟩ k).symm ≪≫
        (TopPair.ofSubset ({⟨x, hx⟩}ᶜ : Set (TopCat.of S))).twistedHomologyCoefficientIso
          (eqToIso (pullback_obj_comp (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩).hom
            π.hom L).symm) k ≪≫
        L.twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of S ⟶ M) ≫ π) hπS
          ⟨x, hx⟩ k := by
  ext1
  refine (cancel_epi (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := incl S) hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).hom).1 ?_
  refine Eq.trans ?_ (twistedLocalHomologyMap_incl_comp_isoOfOpen_hom L hS hπS hx k).symm
  exact
    twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom
      L hπ (j := incl S) hS.isOpenEmbedding_subtypeVal hπS ⟨x, hx⟩ k

/-- For an open embedding, the local homology isomorphism of `π` as a local homeomorphism is its
excision isomorphism as an open embedding. -/
theorem twistedLocalHomologyIsoOfIsLocalHomeomorph_eq_twistedLocalHomologyIsoOfIsOpenEmbedding
    (hπ : IsLocalHomeomorph π) (hπ' : IsOpenEmbedding π) (x : M) (k : ℕ) :
    L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k =
      L.twistedLocalHomologyIsoOfIsOpenEmbedding hπ' x k := by
  ext1
  -- Restrict along the identity of `M`, which is an open embedding with `𝟙 M ≫ π = π`.
  calc (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom
      _ = ((pullback π.hom).obj L).twistedHomologyComplRestriction (subset_refl {x}) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom :=
        ((twistedHomologyComplRestriction_refl _ _ k =≫ _).trans (Category.id_comp _)).symm
      _ = mapOfEq (𝟙 M) (pullback_obj_id M _).symm
            (preimage_singleton_subset (f := 𝟙 M) Function.injective_id x) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom :=
        twistedHomologyComplRestriction_eq_mapOfEq _ _ k =≫ _
      _ = mapOfEq (𝟙 M ≫ π) _ (preimage_singleton_subset hπ'.injective x) k :=
        mapOfEq_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom L hπ IsOpenEmbedding.id hπ' _ x
          k
      _ = mapOfEq π rfl (preimage_singleton_subset hπ'.injective x) k :=
        mapOfEq_congr (Category.id_comp π) _ _ k
      _ = (L.twistedLocalHomologyIsoOfIsOpenEmbedding hπ' x k).hom := mapOfEq_rfl L π _ k

/-- Maps over local homeomorphisms commute with their local homology isomorphisms, with the map of
the bases written as a map with identified coefficients. -/
private lemma twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_aux
    {M' N' : TopCat.{v}} [T1Space M'] [T1Space N'] {π' : M' ⟶ N'}
    (L' : LocalCoefficientSystem.{u, v, max v w} R N')
    {K : LocalCoefficientSystem.{u, v, max v w} R N} (hπ : IsLocalHomeomorph π)
    (hπ' : IsLocalHomeomorph π') {a : M ⟶ M'} {F : N ⟶ N'} (hπa : a ≫ π' = π ≫ F)
    (eF : K = (pullback F.hom).obj L')
    (e : (pullback a.hom).obj ((pullback π'.hom).obj L') = (pullback π.hom).obj K) (x : M)
    (h₁ : a ⁻¹' {a x} ⊆ {x}) (h₂ : F ⁻¹' {π' (a x)} ⊆ {π x}) (k : ℕ) :
    ((pullback π'.hom).obj L').twistedLocalHomologyMap a h₁ k ≫
        (L'.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ' (a x) k).hom =
      (TopPair.ofSubset ({x}ᶜ : Set M)).twistedHomologyCoefficientMap (eqToHom e) k ≫
        (K.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom ≫ mapOfEq F eF h₂ k := by
  obtain ⟨e₁, hx₁, he₁⟩ := hπ x
  obtain ⟨e₂, hx₂, he₂⟩ := hπ' (a x)
  -- Read both isomorphisms on charts: the source `V` of the chart `e₁` of `π` at `x`, shrunk so
  -- that `a` maps it by `b` into the source of the chart `e₂` of `π'` at `a x`.
  let e₀ := e₁.restrOpen (a ⁻¹' e₂.source) (e₂.open_source.preimage a.hom.continuous)
  have hx₀ : x ∈ e₀.source := ⟨hx₁, hx₂⟩
  have hι : IsOpenEmbedding (incl e₀.source) := e₀.open_source.isOpenEmbedding_subtypeVal
  have hπι : IsOpenEmbedding (incl e₀.source ≫ π) := isOpenEmbedding_incl_comp (e := e₀) he₁
  have hι' : IsOpenEmbedding (incl e₂.source) := e₂.open_source.isOpenEmbedding_subtypeVal
  have hπι' : IsOpenEmbedding (incl e₂.source ≫ π') := isOpenEmbedding_incl_comp he₂
  let b : TopCat.of e₀.source ⟶ TopCat.of e₂.source :=
    TopCat.ofHom ⟨fun z ↦ ⟨a z, z.property.2⟩, by fun_prop⟩
  have hsq : incl e₀.source ≫ a = b ≫ incl e₂.source := rfl
  have hb : b ⁻¹' {⟨a x, hx₂⟩} ⊆ {⟨x, hx₀⟩} :=
    fun z hz ↦ Subtype.ext (h₁ (congrArg Subtype.val hz))
  have hw : b ≫ incl e₂.source ≫ π' = incl e₀.source ≫ π ≫ F := by
    rw [← Category.assoc, ← hsq, Category.assoc, hπa]
  -- The excision isomorphism of `V` at `x` can be cancelled.
  refine (cancel_epi
    (((pullback a.hom).obj ((pullback π'.hom).obj L')).twistedLocalHomologyIsoOfIsOpenEmbedding
      hι ⟨x, hx₀⟩ k).hom).1 ?_
  rw [twistedLocalHomologyIsoOfIsOpenEmbedding_hom, ← mapOfEq_rfl, ← mapOfEq_rfl,
    ← Category.assoc, mapOfEq_comp_mapOfEq_eq hsq rfl rfl
      (by simp only [← pullback_obj_comp]; rfl) rfl _ _ (T' := {⟨a x, hx₂⟩})
      hb (preimage_singleton_subset (f := incl e₂.source) Subtype.val_injective ⟨a x, hx₂⟩),
    Category.assoc]
  -- The isomorphisms are taken at `a x` and `x`, which are the images of the points of the charts
  -- only up to unfolding the inclusions, so these two rewrites are `erw`.
  erw [mapOfEq_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom L' hπ' hι' hπι' _ ⟨a x, hx₂⟩]
  rw [mapOfEq_comp, mapOfEq_comp_twistedHomologyCoefficientMap_eqToHom_assoc]
  erw [mapOfEq_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_assoc K hπ hι hπι _ ⟨x, hx₀⟩]
  rw [mapOfEq_comp]
  exact mapOfEq_congr hw _ _ k

/-- **Naturality of the local homology isomorphisms of local homeomorphisms, with local
coefficients.** Let `π : M ⟶ N` and `π' : M' ⟶ N'` be local homeomorphisms and let `a : M ⟶ M'`
and `F : N ⟶ N'` intertwine them, `a ≫ π' = π ≫ F`, with `x` the only point that `a` sends to
`a x` and `π x` the only point that `F` sends to `π' (a x)`. For a local system `L'` on `N'`, the
map induced by `a` at `x` followed by the isomorphism of `π'` at `a x` is the isomorphism of `π` at
`x`, with coefficients `F*L'`, followed by the map induced by `F`, once the two pullbacks of `L'` to
`M` are identified. -/
@[reassoc]
theorem twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom
    {M' N' : TopCat.{v}} [T1Space M'] [T1Space N'] {π' : M' ⟶ N'}
    (L' : LocalCoefficientSystem.{u, v, max v w} R N') (hπ : IsLocalHomeomorph π)
    (hπ' : IsLocalHomeomorph π') {a : M ⟶ M'} {F : N ⟶ N'} (hπa : a ≫ π' = π ≫ F) (x : M)
    (h₁ : a ⁻¹' {a x} ⊆ {x}) (h₂ : F ⁻¹' {π' (a x)} ⊆ {π x}) (k : ℕ) :
    ((pullback π'.hom).obj L').twistedLocalHomologyMap a h₁ k ≫
        (L'.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ' (a x) k).hom =
      (TopPair.ofSubset ({x}ᶜ : Set M)).twistedHomologyCoefficientMap
          (eqToHom ((pullback_obj_comp a.hom π'.hom L').symm.trans
            ((congrArg (fun φ : M ⟶ N' ↦ (pullback φ.hom).obj L') hπa).trans
              (pullback_obj_comp π.hom F.hom L')))) k ≫
        (((pullback F.hom).obj L').twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom ≫
          L'.twistedLocalHomologyMap F h₂ k :=
  (twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_aux L' hπ hπ' hπa
    rfl _ x h₁ h₂ k).trans (_ ≫= _ ≫= mapOfEq_rfl L' F h₂ k)

/-- **Maps over the base commute with the local homology isomorphisms of local homeomorphisms,
with local coefficients.** Let `π : M ⟶ N` and `π' : M' ⟶ N` be local homeomorphisms and
`a : M ⟶ M'` a map over `N`, `a ≫ π' = π`, such as a deck transformation of a covering, with `x`
the only point of `M` that `a` sends to `a x`. For a local system `L` on `N`, the map induced by `a`
at `x` followed by the isomorphism of `π'` at `a x` is the isomorphism of `π` at `x`, once the two
pullbacks of `L` to `M` are identified, with its target `Hₖ(N, N ∖ {π x}; L)` read as
`Hₖ(N, N ∖ {π' (a x)}; L)` since the two points agree. -/
@[reassoc]
theorem twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_of_comp_eq
    {M' : TopCat.{v}} [T1Space M'] {π' : M' ⟶ N} (hπ : IsLocalHomeomorph π)
    (hπ' : IsLocalHomeomorph π') {a : M ⟶ M'} (hπa : a ≫ π' = π) (x : M)
    (ha : a ⁻¹' {a x} ⊆ {x}) (k : ℕ) :
    ((pullback π'.hom).obj L).twistedLocalHomologyMap a ha k ≫
        (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ' (a x) k).hom =
      (TopPair.ofSubset ({x}ᶜ : Set M)).twistedHomologyCoefficientMap
          (eqToHom ((pullback_obj_comp a.hom π'.hom L).symm.trans
            (congrArg (fun φ : M ⟶ N ↦ (pullback φ.hom).obj L) hπa))) k ≫
        (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom ≫
          L.twistedHomologyComplRestriction
            (singleton_subset_iff.2 (mem_singleton_iff.2 (ConcreteCategory.congr_hom hπa x))) k :=
  (twistedLocalHomologyMap_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom_aux L hπ hπ'
    (hπa.trans (Category.comp_id π).symm) (pullback_obj_id N L).symm _ x ha
    (singleton_subset_iff.2 (mem_singleton_iff.2 (ConcreteCategory.congr_hom hπa x))) k).trans
      (_ ≫= _ ≫= (twistedHomologyComplRestriction_eq_mapOfEq L _ k).symm)

end LocalHomeomorph

end TauCeti.LocalCoefficientSystem
