/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Restriction
public import TauCeti.Data.Set.Image

/-!
# Local homology with local coefficients along open embeddings

Let `L` be a local coefficient system on a space `N`. A continuous map `j : M ⟶ N` with
`j ⁻¹' T ⊆ S` induces a map `Hₖ(M, M ∖ S; j*L) ⟶ Hₖ(N, N ∖ T; L)` of local homology with local
coefficients, with the coefficients on the source pulled back along `j`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`). These maps compose, once the iterated
pullback of `L` is identified with its pullback along the composite
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_comp`), are natural in the coefficients
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_naturality`), and the identity induces the
restriction maps of local homology
(`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_twistedLocalHomologyMap_id`),
which commute with them on either side
(`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction_comp_twistedLocalHomologyMap`,
`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_comp_twistedHomologyComplRestriction`).

If `j` is an open embedding, the closure of `T` lies in the image of `j`, and `S = j ⁻¹' T`, this
map is an isomorphism (`TauCeti.LocalCoefficientSystem.isIso_twistedLocalHomologyMap`): by excision
with local coefficients, local homology along `T` only sees the open neighbourhood `j(M)` of the
closure of `T`, which `j` identifies with `M`. In particular an open embedding into a `T₁` space
identifies `Hₖ(M, M ∖ {x}; j*L)` with `Hₖ(N, N ∖ {j x}; L)`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsOpenEmbedding`), and for an open set
`U` containing the closure of `K` the inclusion of `U` identifies `Hₖ(U, U ∖ K; L|U)` with
`Hₖ(N, N ∖ K; L)` (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso`), compatibly
with the restriction maps.

This is the counterpart with local coefficients of `TauCeti.localHomologyMap` and
`TauCeti.localHomologyIsoOfIsOpenEmbedding`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`: the map
  `Hₖ(M, M ∖ S; j*L) ⟶ Hₖ(N, N ∖ T; L)` induced by `j : M ⟶ N` with `j ⁻¹' T ⊆ S`.
* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsOpenEmbedding`: for an open embedding
  `j`, the isomorphism `Hₖ(M, M ∖ {x}; j*L) ≅ Hₖ(N, N ∖ {j x}; L)`.
* `TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso`: for an open set `U` containing
  the closure of `K`, the isomorphism `Hₖ(U, U ∖ K; L|U) ≅ Hₖ(N, N ∖ K; L)`.

## Main results

All in the namespace `TauCeti.LocalCoefficientSystem`:

* `isIso_twistedLocalHomologyMap`: excision along an open embedding, with local coefficients.
* `twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_hom`: the excision isomorphisms are
  functorial.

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

section Map

/-- The map of pairs `(M, M ∖ S) ⟶ (N, N ∖ T)` given by `j : M ⟶ N` with `j ⁻¹' T ⊆ S`. It is
`TopPair.ofSubsetMap j` written out, so that its ambient component is `j` by definition. -/
private abbrev complPairMap (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) :
    TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Tᶜ :=
  have hj : MapsTo j Sᶜ Tᶜ := fun _ hx hxT ↦ hx (h hxT)
  TopPair.ofHom j (TopCat.ofHom ⟨hj.restrict, j.hom.continuous.restrict hj⟩)

/-- The coefficient map that `TopPair.twistedHomologyMap_comp_of_comp_eq` produces for a composite
of the maps of pairs `complPairMap` is the `eqToHom` of any identification of the iterated pullback
with the pullback along the composite. -/
private lemma fstPullbackCompIso_inv_comp_eqToHom {j : M ⟶ N} {j' : N ⟶ P} {j'' : M ⟶ P}
    {S : Set M} {T : Set N} {W : Set P} (h : j ⁻¹' T ⊆ S) (h' : j' ⁻¹' W ⊆ T)
    (h'' : j'' ⁻¹' W ⊆ S) (hw : complPairMap j h ≫ complPairMap j' h' = complPairMap j'' h'')
    (K : LocalCoefficientSystem.{u, v, max v w} R P)
    (e : (pullback j.hom).obj ((pullback j'.hom).obj K) = (pullback j''.hom).obj K) :
    (TopPair.fstPullbackCompIso (complPairMap j h) (complPairMap j' h') K).inv ≫
        eqToHom (congrArg (fun φ : TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Wᶜ ↦
          (pullback (TopPair.Hom.fst φ).hom).obj K) hw) =
      eqToHom e := by
  ext x : 2
  -- The ambient space of the pair is `M` only up to unfolding, so the components are identified by
  -- unification rather than by rewriting.
  refine (NatTrans.comp_app _ _ x).trans ?_
  refine ((TopPair.fstPullbackCompIso_inv_app (complPairMap j h) (complPairMap j' h') K x =≫
    _).trans (Category.id_comp _)).trans ?_
  exact (eqToHom_app _ x).trans (eqToHom_app e x).symm

/-- Two `eqToHom` coefficient maps whose composite returns to the starting local system cancel in
front of any further map of relative twisted homology. -/
private lemma twistedHomologyCoefficientMap_eqToHom_comp_eqToHom_assoc (Q : TopPair.{v})
    {K K' : LocalCoefficientSystem.{u, v, max v w} R Q.fst} (p : K = K') (q : K' = K) (k : ℕ)
    {Z : ModuleCat.{max v w} R} (f : Q.twistedHomology K k ⟶ Z) :
    Q.twistedHomologyCoefficientMap (eqToHom p) k ≫
        Q.twistedHomologyCoefficientMap (eqToHom q) k ≫ f = f := by
  rw [← TopPair.twistedHomologyCoefficientMap_comp_assoc, eqToHom_trans, eqToHom_refl,
    TopPair.twistedHomologyCoefficientMap_id, Category.id_comp]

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
theorem twistedHomologyMap_comp_twistedHomologyπ_eq_twistedHomologyπ_comp_twistedLocalHomologyMap
    (j : M ⟶ N) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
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
  exact fstPullbackCompIso_inv_comp_eqToHom _ _ _ hw K _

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
  -- After the same coefficient map, both sides are the map of the pair map
  -- `(M, M ∖ T) ⟶ (M, M ∖ S)` with ambient component `𝟙 M`. They differ only in their proofs of
  -- `MapsTo`, so they agree by definition (`twistedLocalHomologyMap_def`) but not syntactically.
  rfl

/-- **Restricting before the map of twisted local homology.** For `S ⊆ S'`, the restriction
`Hₖ(M, M ∖ S'; j*L) ⟶ Hₖ(M, M ∖ S; j*L)` followed by the map induced by `j` is the map induced by
`j` from the larger set. This is the twisted counterpart of
`TauCeti.localHomologyRestriction_comp_localHomologyMap`. -/
@[reassoc]
theorem twistedHomologyComplRestriction_comp_twistedLocalHomologyMap (j : M ⟶ N) {S S' : Set M}
    {T : Set N} (hS : S ⊆ S') (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    ((pullback j.hom).obj L).twistedHomologyComplRestriction hS k ≫
        L.twistedLocalHomologyMap j h k =
      L.twistedLocalHomologyMap j (h.trans hS) k := by
  have hw : complPairMap (𝟙 M) hS ≫ complPairMap j h = complPairMap j (h.trans hS) := by
    ext x : 3 <;> rfl
  rw [twistedHomologyComplRestriction_def, twistedLocalHomologyMap, twistedLocalHomologyMap]
  refine (Category.assoc _ _ _).trans
    ((_ ≫= TopPair.twistedHomologyMap_comp_of_comp_eq _ _ L hw k).trans ?_)
  rw [fstPullbackCompIso_inv_comp_eqToHom _ _ _ hw L (pullback_obj_id M _),
    pullbackIdIso_inv_app_eq_eqToHom]
  -- What is left is a composite of two `eqToHom` coefficient maps, which is the identity.
  exact twistedHomologyCoefficientMap_eqToHom_comp_eqToHom_assoc _ _ _ k _

/-- **Restricting after the map of twisted local homology.** For `T ⊆ T'`, the map induced by `j`
into `Hₖ(N, N ∖ T'; L)` followed by the restriction to `Hₖ(N, N ∖ T; L)` is the map induced by `j`
into the smaller set. This is the twisted counterpart of
`TauCeti.localHomologyMap_comp_localHomologyRestriction`. -/
@[reassoc]
theorem twistedLocalHomologyMap_comp_twistedHomologyComplRestriction (j : M ⟶ N) {S : Set M}
    {T T' : Set N} (hT : T ⊆ T') (h : j ⁻¹' T' ⊆ S) (k : ℕ) :
    L.twistedLocalHomologyMap j h k ≫ L.twistedHomologyComplRestriction hT k =
      L.twistedLocalHomologyMap j ((preimage_mono hT).trans h) k := by
  have hw : complPairMap j h ≫ complPairMap (𝟙 N) hT =
      complPairMap j ((preimage_mono hT).trans h) := by
    ext x : 3 <;> rfl
  rw [twistedHomologyComplRestriction_def, twistedLocalHomologyMap, twistedLocalHomologyMap,
    pullbackIdIso_inv_app_eq_eqToHom]
  -- Move the coefficient map past the map induced by `j`. The pairs `TopPair.ofSubset _` agree with
  -- the sources of the maps of pairs only up to unfolding, so the equalities are composed as terms.
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (TopPair.twistedHomologyMap_naturality (complPairMap j h) L _ k)).trans <|
      (Category.assoc _ _ _).trans <|
        (_ ≫= TopPair.twistedHomologyMap_comp_of_comp_eq _ _ L hw k).trans ?_
  rw [fstPullbackCompIso_inv_comp_eqToHom _ _ _ hw L
    (congrArg (pullback j.hom).obj (pullback_obj_id N L)), eqToHom_map]
  -- What is left is a composite of two `eqToHom` coefficient maps, which is the identity.
  exact twistedHomologyCoefficientMap_eqToHom_comp_eqToHom_assoc _ _ _ k _

end Map

section OpenEmbedding

variable (L : LocalCoefficientSystem.{u, v, max v w} R N)

/-- **Excision along an open embedding, with local coefficients.** If `j : M ⟶ N` is an open
embedding, the closure of `T` lies in the image of `j`, and `S = j ⁻¹' T`, then `j` induces an
isomorphism `Hₖ(M, M ∖ S; j*L) ≅ Hₖ(N, N ∖ T; L)`. -/
theorem isIso_twistedLocalHomologyMap (j : M ⟶ N) (hj : IsOpenEmbedding j) {S : Set M}
    {T : Set N} (h : j ⁻¹' T = S) (hT : closure T ⊆ range j) (k : ℕ) :
    IsIso (L.twistedLocalHomologyMap j h.subset k) := by
  rw [twistedLocalHomologyMap]
  refine TopPair.isIso_twistedHomologyMap_of_open_cover (complPairMap j h.subset) L
    hj.isEmbedding ?_
    (fun b : Bool ↦ (if b then (closure T)ᶜ else range ⇑j : Set N)) (fun b ↦ ?_) ?_ (fun b ↦ ?_) k
  · intro x hx
    rw [TopPair.range_ofSubset_map] at hx ⊢
    exact fun hxS ↦ hx (h.symm.subset hxS)
  · cases b
    · exact hj.isOpen_range
    · exact isClosed_closure.isOpen_compl
  · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : y ∈ closure T
    · exact ⟨false, hT hy⟩
    · exact ⟨true, hy⟩
  · cases b
    · exact Or.inr subset_rfl
    · exact Or.inl ((compl_subset_compl.2 subset_closure).trans
        (TopPair.range_ofSubset_map (B := Tᶜ)).symm.subset)

/-- **Excision onto an open neighbourhood of the closure, for local homology.** For an open set
`U` containing the closure of `K`, the isomorphism `Hₖ(U, U ∖ K; L|U) ≅ Hₖ(N, N ∖ K; L)` from the
local homology of `U` along the trace of `K`, with coefficients in the restriction of `L` to `U`, to
the local homology of `N` along `K`: the map of twisted local homology induced by the inclusion of
`U` (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso_hom`). -/
def twistedLocalHomologyExcisionIso {U K : Set N} (hU : IsOpen U) (hK : closure K ⊆ U) (k : ℕ) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, N))).obj
        L).twistedLocalHomology (Subtype.val ⁻¹' K) k ≅
      L.twistedLocalHomology K k :=
  have := L.isIso_twistedLocalHomologyMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    hU.isOpenEmbedding_subtypeVal rfl (fun x hx ↦ ⟨⟨x, hK hx⟩, rfl⟩) k
  asIso (L.twistedLocalHomologyMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) subset_rfl k)

/-- The excision isomorphism onto an open neighbourhood of the closure is the map of twisted local
homology induced by the inclusion. -/
@[simp]
lemma twistedLocalHomologyExcisionIso_hom {U K : Set N} (hU : IsOpen U) (hK : closure K ⊆ U)
    (k : ℕ) :
    (L.twistedLocalHomologyExcisionIso hU hK k).hom =
      L.twistedLocalHomologyMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) subset_rfl k :=
  (rfl)

/-- The excision isomorphisms onto an open neighbourhood commute with the restriction maps. -/
lemma twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_hom_apply {U S T : Set N}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T) (k : ℕ)
    (a : ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, N))).obj
      L).twistedLocalHomology (Subtype.val ⁻¹' T) k) :
    L.twistedHomologyComplRestriction h k ((L.twistedLocalHomologyExcisionIso hU hT k).hom a) =
      (L.twistedLocalHomologyExcisionIso hU ((closure_mono h).trans hT) k).hom
        (((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, N))).obj
          L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k a) := by
  rw [twistedLocalHomologyExcisionIso_hom, twistedLocalHomologyExcisionIso_hom]
  -- Both sides are the map induced by the inclusion from the trace of `T` to `S`.
  exact ConcreteCategory.congr_hom
    ((L.twistedLocalHomologyMap_comp_twistedHomologyComplRestriction _ h subset_rfl k).trans
      (L.twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ (preimage_mono h)
        subset_rfl k).symm) a

/-- The inverse excision isomorphisms onto an open neighbourhood commute with the restriction
maps. -/
lemma twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_inv_apply {U S T : Set N}
    (hU : IsOpen U) (hT : closure T ⊆ U) (h : S ⊆ T) (k : ℕ) (a : L.twistedLocalHomology T k) :
    ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, N))).obj
        L).twistedHomologyComplRestriction (preimage_mono (f := Subtype.val) h) k
        ((L.twistedLocalHomologyExcisionIso hU hT k).inv a) =
      (L.twistedLocalHomologyExcisionIso hU ((closure_mono h).trans hT) k).inv
        (L.twistedHomologyComplRestriction h k a) := by
  conv_rhs => rw [← (L.twistedLocalHomologyExcisionIso hU hT k).inv_hom_id_apply a,
    twistedHomologyComplRestriction_twistedLocalHomologyExcisionIso_hom_apply, Iso.hom_inv_id_apply]

variable [T1Space N]

/-- **Excision at a point along an open embedding, with local coefficients.** An open embedding
`j : M ⟶ N` into a `T₁` space identifies the local homology of `M` at `x`, with coefficients
pulled back along `j`, with the local homology of `N` at `j x`:
`Hₖ(M, M ∖ {x}; j*L) ≅ Hₖ(N, N ∖ {j x}; L)`. -/
def twistedLocalHomologyIsoOfIsOpenEmbedding {j : M ⟶ N} (hj : IsOpenEmbedding j) (x : M)
    (k : ℕ) :
    ((pullback j.hom).obj L).twistedLocalHomology {x} k ≅ L.twistedLocalHomology {j x} k :=
  have h : j ⁻¹' {j x} = {x} := Function.Injective.preimage_singleton hj.injective x
  have := L.isIso_twistedLocalHomologyMap j hj h
    (by rw [closure_singleton, singleton_subset_iff]; exact mem_range_self x) k
  asIso (L.twistedLocalHomologyMap j h.subset k)

/-- The forward map of the excision isomorphism of `j` at `x` is the map of twisted local homology
induced by `j`. -/
@[simp]
lemma twistedLocalHomologyIsoOfIsOpenEmbedding_hom {j : M ⟶ N} (hj : IsOpenEmbedding j) (x : M)
    (k : ℕ) :
    (L.twistedLocalHomologyIsoOfIsOpenEmbedding hj x k).hom =
      L.twistedLocalHomologyMap j (Function.Injective.preimage_singleton hj.injective x).subset k :=
  (rfl)

/-- **Functoriality of excision along open embeddings.** For open embeddings `j : M ⟶ N` and
`j' : N ⟶ P`, the isomorphism of `j` at `x` followed by that of `j'` at `j x` is the isomorphism of
`j ≫ j'` at `x`, once the iterated pullback of the coefficients is identified with the pullback
along the composite. -/
@[reassoc]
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

end TauCeti.LocalCoefficientSystem
