/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.MayerVietoris.Pair
public import TauCeti.Topology.MayerVietoris

/-!
# Mayer–Vietoris for local homology with local coefficients

Let `L` be a local coefficient system on a space `X`. For a subset `S ⊆ X`, the *local homology
of `X` along `S` with coefficients in `L`* is the relative twisted homology `Hₖ(X, X ∖ S; L)` of
the pair `(X, X ∖ S)` (`TopPair.ofSubset Sᶜ`). For closed sets `S` and `T` the open sets `X ∖ S`
and `X ∖ T` give the relative Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and `(X, X ∖ T)`
(`TauCeti.LocalCoefficientSystem.pairTwistedMayerVietoris_exact₁`), which contains the segment
`Hₖ₊₁(X, X ∖ (S ∩ T); L) ⟶ Hₖ(X, X ∖ (S ∪ T); L) ⟶ Hₖ(X, X ∖ S; L) ⊞ Hₖ(X, X ∖ T; L)`.
This file draws from it the vanishing, detection and gluing statements along which local homology
of compact subsets of a manifold is computed, by induction on the number of pieces: this is the
induction of Hatcher's Lemma 3.27, now with coefficients in a local system that need not be
constant. For constant coefficients these are `TauCeti.isZero_localHomology_union`,
`TauCeti.isZero_localHomology_biUnion`,
`TauCeti.isZero_localHomology_of_isCompact_of_forall_mem_nhds`,
`TauCeti.localHomology_hom_ext_of_union` and `TauCeti.exists_localHomologyRestriction_union_eq`.

The Mayer–Vietoris sequence of two pairs is stated for pairs of subsets of `X`, with `L`
restricted to the ambient subset; here both ambient subsets are all of `X`. The restriction to
`Set.univ` is compared with `(X, X ∖ S)` itself by excision
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_iff_of_eq_univ`), and under
this comparison the maps of the sequence induced by inclusions of pairs of subsets become the
restrictions `TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`.

## Main results

* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_iff_of_eq_univ`: relative
  twisted homology of the pair of subsets `(Set.univ, C)` vanishes exactly when that of `(X, C)`
  does.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_of_isEmpty`: relative twisted
  homology of a pair of subsets with empty ambient subset vanishes.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_union`: for closed `S`
  and `T`, if `Hₖ(X, X ∖ S; L)`, `Hₖ(X, X ∖ T; L)` and `Hₖ₊₁(X, X ∖ (S ∩ T); L)` vanish, then so
  does `Hₖ(X, X ∖ (S ∪ T); L)`.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_biUnion`: local homology
  with coefficients in `L` vanishes above a degree along finite unions of members of a family of
  closed sets that is closed under intersections and along which it vanishes above that degree.
* `LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds`:
  in a Hausdorff space, vanishing above a degree of local homology with coefficients in `L` along
  compact sets is a local property.
* `TauCeti.LocalCoefficientSystem.twistedLocalHomology_hom_ext_of_union`: for closed `S` and `T`
  with `Hₖ₊₁(X, X ∖ (S ∩ T); L) = 0`, maps into `Hₖ(X, X ∖ (S ∪ T); L)` are determined by their
  restrictions to `S` and to `T`.
* `TauCeti.LocalCoefficientSystem.exists_twistedHomologyComplRestriction_union_eq`: classes along
  closed sets `S` and `T` with the same restriction to `S ∩ T` are the restrictions of a single
  class along `S ∪ T`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and its proof, and Section 3.H
  (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The map of pairs `(A, C) ⟶ (X, C)` induced by the inclusion of a subset `A` of `X`
containing `C`. For `A = Set.univ` it induces isomorphisms on relative twisted homology
(`isIso_twistedHomologyMap_ofInclusionToOfSubset`). -/
private abbrev ofInclusionToOfSubset {A C : Set X} (h : C ⊆ A) :
    TopPair.ofInclusion h ⟶ TopPair.ofSubset C :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.subtypeVal A)) (𝟙 _) rfl

/-- The inclusion of pairs `(Set.univ, C) ⟶ (X, C)`, whose subspaces are both `C`, is an
isomorphism on relative twisted homology by excision. -/
private lemma isIso_twistedHomologyMap_ofInclusionToOfSubset (C : Set X) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap.{u, v, w} (ofInclusionToOfSubset (subset_univ C)) L k) :=
  TopPair.isIso_twistedHomologyMap_of_open_cover (ofInclusionToOfSubset (subset_univ C)) L
    IsEmbedding.subtypeVal
    (fun x hx ↦ by
      rw [TopPair.range_ofSubset_map] at hx
      rw [TopPair.range_ofInclusion_map]
      exact hx)
    (fun _ : Unit ↦ univ) (fun _ ↦ isOpen_univ) (iUnion_const univ)
    (fun _ ↦ Or.inr fun x _ ↦ ⟨⟨x, mem_univ x⟩, rfl⟩) k

/-- The excision isomorphism `Hₖ(Set.univ, C; L) ≅ Hₖ(X, C; L)` induced by the inclusion of
pairs `(Set.univ, C) ⟶ (X, C)`. -/
private noncomputable def univIso (C : Set X) (k : ℕ) :
    (TopPair.ofInclusion (subset_univ C)).twistedHomology
        ((pullback (X := TopCat.of ↥(univ : Set X)) (ContinuousMap.subtypeVal univ)).obj L) k ≅
      (TopPair.ofSubset C).twistedHomology L k :=
  @asIso _ _ _ _ (TopPair.twistedHomologyMap.{u, v, w} (ofInclusionToOfSubset (subset_univ C)) L k)
    (isIso_twistedHomologyMap_ofInclusionToOfSubset L C k)

/-- **The pair `(Set.univ, C)` of subsets is the pair `(X, C)`.** Relative twisted homology of the
pair of subsets `(A, C)` with `L` restricted to `A`, for `A` all of `X`, vanishes exactly when
relative twisted homology of `(X, C')` with coefficients in `L` does, for `C'` equal to `C`. The
equalities `A = Set.univ` and `C = C'` are hypotheses because the pairs of subsets produced by the
Mayer–Vietoris sequence, such as `(Set.univ ∩ Set.univ, Cᶜ ∩ Dᶜ)`, agree with these only up to
propositional equality of sets. -/
theorem isZero_twistedHomology_ofInclusion_iff_of_eq_univ {A C C' : Set X} (hCA : C ⊆ A)
    (hA : A = univ) (hC : C = C') (k : ℕ) :
    IsZero ((TopPair.ofInclusion hCA).twistedHomology
        ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) k) ↔
      IsZero ((TopPair.ofSubset C').twistedHomology L k) := by
  subst hA hC
  exact ⟨fun h ↦ h.of_iso (univIso L C k).symm, fun h ↦ h.of_iso (univIso L C k)⟩

/-- **Relative twisted homology of a pair of subsets with empty ambient subset vanishes.** If `A`
is empty, so is `C ⊆ A`, and `Hₖ(A, C; L) = 0`. -/
theorem isZero_twistedHomology_ofInclusion_of_isEmpty {A C : Set X} (hCA : C ⊆ A) [IsEmpty A]
    (k : ℕ) :
    IsZero ((TopPair.ofInclusion hCA).twistedHomology
      ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) k) := by
  have : IsEmpty C := ⟨fun x ↦ isEmptyElim (⟨x.val, hCA x.property⟩ : A)⟩
  refine TopPair.isZero_twistedHomology_of_isIso _ _ (fun j ↦ ?_) k
  exact isIso_of_source_target_iso_zero _
    (isZero_twistedHomology_of_isEmpty.{u, v, w} (X := TopCat.of C) _ j).isoZero
    (isZero_twistedHomology_of_isEmpty.{u, v, w} (X := TopCat.of A) _ j).isoZero

/-- **Vanishing of local homology along a union, with local coefficients.** For closed sets `S`
and `T`, if `Hₖ(X, X ∖ S; L)`, `Hₖ(X, X ∖ T; L)` and `Hₖ₊₁(X, X ∖ (S ∩ T); L)` vanish, then so
does `Hₖ(X, X ∖ (S ∪ T); L)`, by the Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and
`(X, X ∖ T)`. -/
theorem isZero_twistedHomology_ofSubset_compl_union {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) {k : ℕ} (hSk : IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (hTk : IsZero ((TopPair.ofSubset Tᶜ).twistedHomology L k))
    (h : IsZero ((TopPair.ofSubset (S ∩ T)ᶜ).twistedHomology L (k + 1))) :
    IsZero ((TopPair.ofSubset (S ∪ T)ᶜ).twistedHomology L k) := by
  have hCA : Sᶜ ⊆ (univ : Set X) := subset_univ _
  have hDB : Tᶜ ⊆ (univ : Set X) := subset_univ _
  have := mono_pairTwistedMayerVietorisToBiprod L hCA hDB
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ hS.isOpen_compl)
    (continuous_subtypeVal.isOpen_preimage _ hT.isOpen_compl)
    ((isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ (union_self _)
      (compl_inter S T).symm (k + 1)).2 h)
  refine (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ (inter_self _)
    (compl_union S T).symm k).1 (IsZero.of_mono (pairTwistedMayerVietorisToBiprod L hCA hDB k)
      ((biprod_isZero_iff _ _).2 ⟨?_, ?_⟩))
  · exact (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ rfl rfl k).2 hSk
  · exact (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ rfl rfl k).2 hTk

/-- The identification of `L` restricted to `A₁` with its restriction to `A₂ ⊇ A₁`, further
restricted to `A₁`, is the identification along the equality of the two pullbacks. -/
private lemma pullbackCompIso_hom_app_subtypeVal_eq_eqToHom {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂) :
    (pullbackCompIso (R := R) (TopCat.ofHom (ContinuousMap.inclusion hA)).hom
      (TopCat.ofHom (ContinuousMap.subtypeVal A₂)).hom).hom.app L =
        eqToHom (pullback_obj_comp _ _ L) := by
  ext x : 2
  rw [pullbackCompIso_hom_app_app, eqToHom_app]
  -- The two ends of `eqToHom` are fibres of `L` at the same point only up to unfolding the
  -- pullbacks, so `eqToHom_refl` applies by unification rather than by rewriting.
  exact (eqToHom_refl _ rfl).symm

/-- **Restriction of local homology read on pairs of subsets.** For `S ⊆ T` and subsets
`A₁ ⊆ A₂` of `X` containing `X ∖ T` and `X ∖ S`, the map `Hₖ(A₁, A₁ ∖ T; L) ⟶ Hₖ(A₂, A₂ ∖ S; L)`
of the inclusion of pairs of subsets, followed by the map to `Hₖ(X, X ∖ S; L)`, is the map to
`Hₖ(X, X ∖ T; L)` followed by the restriction from `T` to `S`: both are induced by the inclusion
of `A₁` into `X`. -/
private lemma subsetPairTwistedHomologyMap_comp_twistedHomologyMap {A₁ A₂ S T : Set X}
    (h : S ⊆ T) (h₁ : Tᶜ ⊆ A₁) (h₂ : Sᶜ ⊆ A₂) (hA : A₁ ⊆ A₂) (k : ℕ) :
    subsetPairTwistedHomologyMap L h₁ h₂ hA (compl_subset_compl.2 h) k ≫
        TopPair.twistedHomologyMap (ofInclusionToOfSubset h₂) L k =
      TopPair.twistedHomologyMap (ofInclusionToOfSubset h₁) L k ≫
        L.twistedHomologyComplRestriction h k := by
  have hσ : MapsTo (𝟙 X : X ⟶ X) Tᶜ Sᶜ := compl_subset_compl.2 h
  have key := TopPair.twistedHomologyMap_comp_twistedHomologyMap_eq_of_fst_comp_eq
    (TopPair.ofHom (X := TopPair.ofInclusion h₁) (Y := TopPair.ofInclusion h₂)
      (TopCat.ofHom (ContinuousMap.inclusion hA))
      (TopCat.ofHom (ContinuousMap.inclusion (compl_subset_compl.2 h))) rfl)
    (ofInclusionToOfSubset h₂) (ofInclusionToOfSubset h₁)
    (TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨hσ.restrict, (𝟙 X : X ⟶ X).hom.continuous.restrict hσ⟩)
      : TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) rfl
    (N := (pullback (TopPair.Hom.fst (ofInclusionToOfSubset h₁)).hom).obj L)
    (M₁ := (pullback (TopPair.Hom.fst (ofInclusionToOfSubset h₂)).hom).obj L) (M₂ := L) (S := L)
    (pullback_obj_comp (TopCat.ofHom (ContinuousMap.inclusion hA)).hom
      (TopCat.ofHom (ContinuousMap.subtypeVal A₂)).hom L) rfl rfl
    -- Elaborated after the maps of pairs, whose ambient component `𝟙 X` it mentions.
    (by exact (pullback_obj_id X L).symm) k
  simp only [eqToHom_refl, TopPair.twistedHomologyCoefficientMap_id, Category.id_comp] at key
  rw [twistedHomologyComplRestriction_def, pullbackIdIso_inv_app_eq_eqToHom,
    subsetPairTwistedHomologyMap, subsetPairTwistedChainComplexMap_def]
  refine (congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  rw [pullbackCompIso_hom_app_subtypeVal_eq_eqToHom]
  exact key

/-- `subsetPairTwistedHomologyMap_comp_twistedHomologyMap` for the excision isomorphisms of
`(Set.univ, X ∖ T)` and `(Set.univ, X ∖ S)`. -/
@[reassoc]
private lemma subsetPairTwistedHomologyMap_comp_univIso_hom {S T : Set X} (h : S ⊆ T) (k : ℕ) :
    subsetPairTwistedHomologyMap.{u, v, w} L (subset_univ Tᶜ) (subset_univ Sᶜ) subset_rfl
        (compl_subset_compl.2 h) k ≫ (univIso L Sᶜ k).hom =
      (univIso L Tᶜ k).hom ≫ L.twistedHomologyComplRestriction h k :=
  subsetPairTwistedHomologyMap_comp_twistedHomologyMap L h _ _ subset_rfl k

/-- `subsetPairTwistedHomologyMap_comp_univIso_hom` for a target pair of subsets that is
`(Set.univ, X ∖ S)` only up to equality, such as `(Set.univ ∪ Set.univ, X ∖ S ∪ X ∖ T')` in the
Mayer–Vietoris sequence. -/
@[reassoc]
private lemma subsetPairTwistedHomologyMap_comp_isoOfEq_hom_comp_univIso_hom {A C S T : Set X}
    (h : S ⊆ T) (hCA : C ⊆ A) (hA : univ ⊆ A) (hTC : Tᶜ ⊆ C) (hA' : A = univ) (hC : C = Sᶜ)
    (k : ℕ) :
    subsetPairTwistedHomologyMap.{u, v, w} L (subset_univ Tᶜ) hCA hA hTC k ≫
        (subsetPairTwistedHomologyIsoOfEq.{u, v, w} L hCA (subset_univ Sᶜ) hA' hC k).hom ≫
          (univIso L Sᶜ k).hom =
      (univIso L Tᶜ k).hom ≫ L.twistedHomologyComplRestriction h k := by
  rw [subsetPairTwistedHomologyIsoOfEq_hom, subsetPairTwistedHomologyMap_comp_assoc,
    subsetPairTwistedHomologyMap_comp_univIso_hom]

/-- `subsetPairTwistedHomologyMap_comp_univIso_hom` for a source pair of subsets that is
`(Set.univ, X ∖ T)` only up to equality, such as `(Set.univ ∩ Set.univ, X ∖ S' ∩ X ∖ T')` in the
Mayer–Vietoris sequence. -/
private lemma subsetPairTwistedHomologyIsoOfEq_hom_comp_univIso_hom_comp {A C S T : Set X}
    (h : S ⊆ T) (hCA : C ⊆ A) (hA' : A = univ) (hC : C = Tᶜ) (hA : A ⊆ univ) (hCS : C ⊆ Sᶜ)
    (k : ℕ) :
    (subsetPairTwistedHomologyIsoOfEq.{u, v, w} L hCA (subset_univ Tᶜ) hA' hC k).hom ≫
        (univIso L Tᶜ k).hom ≫ L.twistedHomologyComplRestriction h k =
      subsetPairTwistedHomologyMap.{u, v, w} L hCA (subset_univ Sᶜ) hA hCS k ≫
        (univIso L Sᶜ k).hom := by
  rw [← subsetPairTwistedHomologyMap_comp_univIso_hom, subsetPairTwistedHomologyIsoOfEq_hom,
    subsetPairTwistedHomologyMap_comp_assoc]

/-- **Maps into local homology of a union are detected on the pieces, with local coefficients.**
Let `S` and `T` be closed and let `Hₖ₊₁(X, X ∖ (S ∩ T); L)` vanish. Two maps into
`Hₖ(X, X ∖ (S ∪ T); L)` that agree after restriction to `S` and to `T` are equal, by the
Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and `(X, X ∖ T)`. -/
theorem twistedLocalHomology_hom_ext_of_union {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    {k : ℕ} (h : IsZero ((TopPair.ofSubset (S ∩ T)ᶜ).twistedHomology L (k + 1)))
    {Z : ModuleCat.{max v w} R} {f g : Z ⟶ (TopPair.ofSubset (S ∪ T)ᶜ).twistedHomology L k}
    (hS' : f ≫ L.twistedHomologyComplRestriction subset_union_left k =
      g ≫ L.twistedHomologyComplRestriction subset_union_left k)
    (hT' : f ≫ L.twistedHomologyComplRestriction subset_union_right k =
      g ≫ L.twistedHomologyComplRestriction subset_union_right k) :
    f = g := by
  have hCA : Sᶜ ⊆ (univ : Set X) := subset_univ _
  have hDB : Tᶜ ⊆ (univ : Set X) := subset_univ _
  have := mono_pairTwistedMayerVietorisToBiprod.{u, v, w} L hCA hDB
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ hS.isOpen_compl)
    (continuous_subtypeVal.isOpen_preimage _ hT.isOpen_compl)
    ((isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ (union_self _)
      (compl_inter S T).symm (k + 1)).2 h)
  -- Move `f` and `g` to the pair of subsets `(Set.univ ∩ Set.univ, X ∖ S ∩ X ∖ T)`, where the
  -- Mayer–Vietoris map is a monomorphism, and compare its components with the restrictions.
  let ι := (univIso L (S ∪ T)ᶜ k).inv ≫
    (subsetPairTwistedHomologyIsoOfEq.{u, v, w} L (inter_subset_inter hCA hDB)
      (subset_univ (S ∪ T)ᶜ) (inter_self univ) (compl_union S T).symm k).inv
  have : Mono ι := mono_comp _ _
  have hι {C : Set X} (hSC : C ⊆ S ∪ T) (h' : Sᶜ ∩ Tᶜ ⊆ Cᶜ) :
      ι ≫ subsetPairTwistedHomologyMap.{u, v, w} L (inter_subset_inter hCA hDB) (subset_univ Cᶜ)
          inter_subset_left h' k =
        L.twistedHomologyComplRestriction hSC k ≫ (univIso L Cᶜ k).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, subsetPairTwistedHomologyIsoOfEq_inv,
      subsetPairTwistedHomologyMap_comp_assoc, subsetPairTwistedHomologyMap_comp_univIso_hom,
      Iso.inv_hom_id_assoc]
  rw [← cancel_mono (ι ≫ pairTwistedMayerVietorisToBiprod.{u, v, w} L hCA hDB k)]
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, pairTwistedMayerVietorisToBiprod_fst]
    rw [hι subset_union_left, reassoc_of% hS']
  · simp only [Category.assoc, pairTwistedMayerVietorisToBiprod_snd, Preadditive.comp_neg]
    rw [hι subset_union_right, reassoc_of% hT']

/-- Exactness of the Mayer–Vietoris sequence of the pairs `(Set.univ, X ∖ S)` and
`(Set.univ, X ∖ T)` at the middle term, read through the excision isomorphisms: classes `a` and
`b` whose images in `Hₖ(X, X ∖ S; L)` and `Hₖ(X, X ∖ T; L)` have the same restriction to `S ∩ T`
give `(a, -b)` in the image of the first Mayer–Vietoris map. -/
private lemma exists_pairTwistedMayerVietorisToBiprod_eq {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) {k : ℕ}
    (a : (TopPair.ofInclusion (subset_univ Sᶜ)).twistedHomology
      ((pullback (X := TopCat.of ↥(univ : Set X)) (ContinuousMap.subtypeVal univ)).obj L) k)
    (b : (TopPair.ofInclusion (subset_univ Tᶜ)).twistedHomology
      ((pullback (X := TopCat.of ↥(univ : Set X)) (ContinuousMap.subtypeVal univ)).obj L) k)
    (h : L.twistedHomologyComplRestriction inter_subset_left k ((univIso L Sᶜ k).hom a) =
      L.twistedHomologyComplRestriction inter_subset_right k ((univIso L Tᶜ k).hom b)) :
    ∃ δ, subsetPairTwistedHomologyMap.{u, v, w} L _ (subset_univ Sᶜ) inter_subset_left
        inter_subset_left k δ = a ∧
      subsetPairTwistedHomologyMap.{u, v, w} L (inter_subset_inter (subset_univ Sᶜ)
        (subset_univ Tᶜ)) (subset_univ Tᶜ) inter_subset_right inter_subset_right k δ = b := by
  have hCA : Sᶜ ⊆ (univ : Set X) := subset_univ _
  have hDB : Tᶜ ⊆ (univ : Set X) := subset_univ _
  have hex := pairTwistedMayerVietoris_exact₂.{u, v, w} L hCA hDB
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ hS.isOpen_compl)
    (continuous_subtypeVal.isOpen_preimage _ hT.isOpen_compl) k
  rw [ShortComplex.moduleCat_exact_iff] at hex
  -- The last term `Hₖ(Set.univ ∪ Set.univ, X ∖ S ∪ X ∖ T; L)` is `Hₖ(X, X ∖ (S ∩ T); L)`, where
  -- the two components of the second Mayer–Vietoris map become the restrictions to `S ∩ T`.
  let iI := subsetPairTwistedHomologyIsoOfEq.{u, v, w} L (union_subset_union hCA hDB)
    (subset_univ (S ∩ T)ᶜ) (union_self univ) (compl_inter S T).symm k
  let HS := (TopPair.ofInclusion hCA).twistedHomology
    ((pullback (X := TopCat.of ↥(univ : Set X)) (ContinuousMap.subtypeVal univ)).obj L) k
  let HT := (TopPair.ofInclusion hDB).twistedHomology
    ((pullback (X := TopCat.of ↥(univ : Set X)) (ContinuousMap.subtypeVal univ)).obj L) k
  obtain ⟨δ, hδ⟩ := hex ((biprod.inl : HS ⟶ HS ⊞ HT) a - (biprod.inr : HT ⟶ HS ⊞ HT) b) <|
    (ModuleCat.mono_iff_injective (iI.hom ≫ (univIso L (S ∩ T)ᶜ k).hom)).1 inferInstance <| by
      have h₁ := congrArg (fun φ ↦ φ a) (inl_pairTwistedMayerVietorisFromBiprod_assoc.{u, v, w} L
        hCA hDB k (iI.hom ≫ (univIso L (S ∩ T)ᶜ k).hom))
      have h₂ := congrArg (fun φ ↦ φ b) (inr_pairTwistedMayerVietorisFromBiprod_assoc.{u, v, w} L
        hCA hDB k (iI.hom ≫ (univIso L (S ∩ T)ᶜ k).hom))
      rw [subsetPairTwistedHomologyMap_comp_isoOfEq_hom_comp_univIso_hom L inter_subset_left] at h₁
      rw [subsetPairTwistedHomologyMap_comp_isoOfEq_hom_comp_univIso_hom L inter_subset_right] at h₂
      simp only [ConcreteCategory.comp_apply] at h₁ h₂
      simp only [ConcreteCategory.comp_apply, map_sub, map_zero]
      exact sub_eq_zero.2 (h₁.trans (h.trans h₂.symm))
  have hδ' : pairTwistedMayerVietorisToBiprod.{u, v, w} L hCA hDB k δ =
      (biprod.inl : HS ⟶ HS ⊞ HT) a - (biprod.inr : HT ⟶ HS ⊞ HT) b := hδ
  -- Read off the two components of the first Mayer–Vietoris map, the second with a sign.
  refine ⟨δ, ?_, neg_injective ?_⟩
  · rw [← pairTwistedMayerVietorisToBiprod_fst.{u, v, w} L hCA hDB, ConcreteCategory.comp_apply,
      hδ', map_sub, ← ConcreteCategory.comp_apply biprod.inl,
      ← ConcreteCategory.comp_apply biprod.inr, biprod.inl_fst, biprod.inr_fst]
    simp
  · rw [← LinearMap.neg_apply, ← ModuleCat.hom_neg, ← pairTwistedMayerVietorisToBiprod_snd.{u, v, w}
      L hCA hDB, ConcreteCategory.comp_apply, hδ', map_sub,
      ← ConcreteCategory.comp_apply biprod.inl, ← ConcreteCategory.comp_apply biprod.inr,
      biprod.inl_snd, biprod.inr_snd]
    simp

/-- **Local homology classes on two closed sets glue, with local coefficients.** Let `S` and `T`
be closed. Classes of `Hₖ(X, X ∖ S; L)` and `Hₖ(X, X ∖ T; L)` with the same restriction to
`S ∩ T` are the restrictions of a single class of `Hₖ(X, X ∖ (S ∪ T); L)`. This is exactness of
the Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and `(X, X ∖ T)` at the middle term. -/
theorem exists_twistedHomologyComplRestriction_union_eq {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) {k : ℕ} (α : (TopPair.ofSubset Sᶜ).twistedHomology L k)
    (β : (TopPair.ofSubset Tᶜ).twistedHomology L k)
    (h : L.twistedHomologyComplRestriction inter_subset_left k α =
      L.twistedHomologyComplRestriction inter_subset_right k β) :
    ∃ γ : (TopPair.ofSubset (S ∪ T)ᶜ).twistedHomology L k,
      L.twistedHomologyComplRestriction subset_union_left k γ = α ∧
        L.twistedHomologyComplRestriction subset_union_right k γ = β := by
  have hCA : Sᶜ ⊆ (univ : Set X) := subset_univ _
  have hDB : Tᶜ ⊆ (univ : Set X) := subset_univ _
  obtain ⟨δ, hδS, hδT⟩ := exists_pairTwistedMayerVietorisToBiprod_eq L hS hT
    ((univIso L Sᶜ k).inv α) ((univIso L Tᶜ k).inv β)
    (by simpa only [Iso.inv_hom_id_apply] using h)
  -- The class `δ` lives on `(Set.univ ∩ Set.univ, X ∖ S ∩ X ∖ T)`, which is `(X, X ∖ (S ∪ T))`
  -- after the identification of equal pairs of subsets and excision.
  let iU := subsetPairTwistedHomologyIsoOfEq.{u, v, w} L (inter_subset_inter hCA hDB)
    (subset_univ (S ∪ T)ᶜ) (inter_self univ) (compl_union S T).symm k
  refine ⟨(univIso L (S ∪ T)ᶜ k).hom (iU.hom δ), ?_, ?_⟩
  · have h₁ := congrArg (fun φ ↦ φ δ)
      (subsetPairTwistedHomologyIsoOfEq_hom_comp_univIso_hom_comp L subset_union_left
        (inter_subset_inter hCA hDB) (inter_self univ) (compl_union S T).symm inter_subset_left
        inter_subset_left k)
    simp only [ConcreteCategory.comp_apply] at h₁
    rw [h₁, hδS, Iso.inv_hom_id_apply]
  · have h₂ := congrArg (fun φ ↦ φ δ)
      (subsetPairTwistedHomologyIsoOfEq_hom_comp_univIso_hom_comp L subset_union_right
        (inter_subset_inter hCA hDB) (inter_self univ) (compl_union S T).symm inter_subset_right
        inter_subset_right k)
    simp only [ConcreteCategory.comp_apply] at h₂
    rw [h₂, hδT, Iso.inv_hom_id_apply]

/-- Local homology along the empty set is the relative homology of `(X, X)`, which vanishes. -/
theorem isZero_twistedHomology_ofSubset_compl_empty (k : ℕ) :
    IsZero ((TopPair.ofSubset (∅ : Set X)ᶜ).twistedHomology L k) :=
  TopPair.isZero_twistedHomology_ofSubset_of_homotopy (ρ := 𝟙 X)
    (ContinuousMap.Homotopy.refl _) (fun _ _ hx ↦ hx) (fun _ ↦ notMem_empty _) L k

/-- **Vanishing of local homology along finite unions, with local coefficients.** Let `𝒢` be a
family of closed sets which is closed under binary intersections and along each of which local
homology with coefficients in `L` vanishes above degree `n`. Then local homology with coefficients
in `L` vanishes above degree `n` along every finite union of members of `𝒢`, by induction along
the Mayer–Vietoris sequence (`TauCeti.mayerVietoris_induction_biUnion`). -/
theorem isZero_twistedHomology_ofSubset_compl_biUnion {n : ℕ} {𝒢 : Set (Set X)}
    (hc : ∀ G ∈ 𝒢, IsClosed G) (hi : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢)
    (hz : ∀ G ∈ 𝒢, ∀ k, n < k → IsZero ((TopPair.ofSubset Gᶜ).twistedHomology L k))
    {ι : Type*} (s : Finset ι) {G : ι → Set X} (hG : ∀ i ∈ s, G i ∈ 𝒢) {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset (⋃ i ∈ s, G i)ᶜ).twistedHomology L k) :=
  mayerVietoris_induction_biUnion
    (P := fun S k ↦ IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (fun k _ ↦ isZero_twistedHomology_ofSubset_compl_empty L k)
    (fun _ _ hS hT _ _ ↦ isZero_twistedHomology_ofSubset_compl_union L hS hT) hc hi hz s hG hk

/-- **Vanishing of local homology along compact sets is local, with local coefficients.** In a
Hausdorff space, suppose every point has a neighbourhood `U` such that local homology with
coefficients in `L` along every compact subset of `U` vanishes above degree `n`. Then local
homology with coefficients in `L` along every compact set vanishes above degree `n`: a compact set
is a finite union of compact pieces, each in such a neighbourhood, and the intersection of two
pieces again lies in one (`TauCeti.mayerVietoris_induction_isCompact`). -/
theorem isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds [T2Space X]
    {n : ℕ} (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ B ⊆ U, IsCompact B → ∀ k, n < k →
      IsZero ((TopPair.ofSubset Bᶜ).twistedHomology L k))
    {A : Set X} (hA : IsCompact A) {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset Aᶜ).twistedHomology L k) :=
  mayerVietoris_induction_isCompact
    (P := fun S k ↦ IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (fun k _ ↦ isZero_twistedHomology_ofSubset_compl_empty L k)
    (fun _ _ hS hT _ _ ↦ isZero_twistedHomology_ofSubset_compl_union L hS hT) h hA hk

end TauCeti.LocalCoefficientSystem
