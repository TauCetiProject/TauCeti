/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Tower.Excision
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Open restriction in Borel–Moore homology

Borel–Moore homology is contravariant for open embeddings `j : V ⟶ X`. Locally finite chains
cannot be restricted directly to an open subset at the chain level, because simplices in `X` may
cross the boundary of `V`. Instead, given a compact exhaustion `K` of
`V` whose images in `X` have closure inside `Set.range j` (automatic when `X` is Hausdorff), the
restriction on homology is defined by the excision zigzag

`C^lf(X; L) ⟶ limₙ C(X, X \ j '' Kₙ; L) ⟵ limₙ C(V, V \ Kₙ; j⁎L) ≅ C^lf(V; j⁎L)`.

The left chain map sends a locally finite chain on `X` to the compatible family of its relative
classes modulo `X \ j '' Kₙ`
(`TauCeti.LocalCoefficientSystem.locallyFiniteChainComplexToLimComplex` applied to the monotone
sequence `fun n ↦ j.hom '' K n`). The right chain map
(`TauCeti.LocalCoefficientSystem.locallyFiniteChainComplexToLimComplexOfInjective`) composes the
limit identification on `V` with the inverse-limit map induced by the levelwise excision maps of
pairs `(V, V \ Kₙ) ⟶ (X, X \ j '' Kₙ)`
(`TauCeti.LocalCoefficientSystem.excisionRelativeChainComplexTowerMap`).
Because `Set.range j` is open and contains the closure of `j '' Kₙ`,
`TauCeti.LocalCoefficientSystem.quasiIso_limComplexMap_excisionRelativeChainComplexTowerMap`
upgrades this to a quasi-isomorphism of limit complexes. Inverting the resulting isomorphism on
homology yields `TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrictOfExhaustion`, whose
composition with projection to any compact relative stage and the excision map is given by
`borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToRelative`.

Any two compact exhaustions `K` and `K'` of `V` are dominated by their pointwise union
`K.unionImage K' continuous_id IsOpenMap.id`, and enlarging the compact sets induces compatible
triple-quotient maps on both towers (`TauCeti.LocalCoefficientSystem.relativeChainComplexTowerMap`),
so the restriction morphism is independent of the chosen exhaustion
(`TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrictOfExhaustion_eq`). When `X` is Hausdorff
and `V` is weakly locally compact and sigma-compact, choosing `CompactExhaustion.choice V` defines
the canonical open restriction `TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrict`.

Functoriality and naturality in local coefficients are in
`TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Restriction.Functoriality`, the
degree-zero discrete computation is in
`TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Restriction.Discrete`, and proper-map
base change is in
`TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Restriction.BaseChange`.

## Main declarations

* `TauCeti.LocalCoefficientSystem.locallyFiniteChainComplexToLimComplexOfInjective` and
  `TauCeti.LocalCoefficientSystem.quasiIso_locallyFiniteChainComplexToLimComplexOfInjective`: the
  chain map from locally finite chains on `V` to the limit of the ambient relative tower on `X`
  and its quasi-isomorphism property for open embeddings.
* `TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrictOfExhaustion` and
  `TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrictOfExhaustion_eq`: open restriction via
  an explicit compact exhaustion and its exhaustion independence.
* `borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToRelative`:
  stagewise equation relating open restriction, projection to a compact relative stage `(V, V \ S)`
  followed by excision into `(X, X \ j '' S)`, and direct projection to `(X, X \ j '' S)`.
* `TauCeti.LocalCoefficientSystem.borelMooreHomologyRestrict`: canonical open restriction for an
  open embedding into a Hausdorff space from a weakly locally compact sigma-compact space.

## References

* A. Borel and J. C. Moore, *Homology theory for locally compact spaces*, Michigan Math. J. 7
  (1960), 137–159.
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics 170, Chapter V.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite SimplexCategory Topology
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R]

section ExcisionTower

variable {V X : TopCat.{v}} {j : V ⟶ X}
  (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The chain map `C^lf(V; j⁎L) ⟶ limₙ C(X, X \ j '' Kₙ; L)` formed by composing the limit
identification of locally finite chains on `V` with the excision map of relative towers along an
injective map `j : V ⟶ X`. -/
def locallyFiniteChainComplexToLimComplexOfInjective (K : CompactExhaustion V)
    (hj : Function.Injective j.hom) :
    locallyFiniteChainComplex ((pullback j.hom).obj L) ⟶
      (relativeChainComplexTower L (fun n ↦ j.hom '' K n)
        (fun n ↦ Set.image_mono (K.subset_succ n))).limComplex :=
  (locallyFiniteChainComplexIsoLimComplex ((pullback j.hom).obj L) K).hom ≫
    ComplexTower.limComplexMap (excisionRelativeChainComplexTowerMap L K K.subset_succ hj)

/-- Unfolding `locallyFiniteChainComplexToLimComplexOfInjective` as the limit identification on `V`
followed by the excision tower map. -/
lemma locallyFiniteChainComplexToLimComplexOfInjective_eq (K : CompactExhaustion V)
    (hj : Function.Injective j.hom) :
    locallyFiniteChainComplexToLimComplexOfInjective L K hj =
      locallyFiniteChainComplexToLimComplex ((pullback j.hom).obj L) K K.subset_succ
          K.isCompact ≫
        ComplexTower.limComplexMap (excisionRelativeChainComplexTowerMap L K K.subset_succ hj) := by
  rw [locallyFiniteChainComplexToLimComplexOfInjective,
    locallyFiniteChainComplexIsoLimComplex_hom_eq]

/-- The `n`-th projection of `locallyFiniteChainComplexToLimComplexOfInjective` takes relative
classes on `V` and pushes them along the excision map of pairs. -/
@[reassoc (attr := simp)]
lemma locallyFiniteChainComplexToLimComplexOfInjective_comp_limComplexπ (K : CompactExhaustion V)
    (hj : Function.Injective j.hom) (n : ℕ) :
    locallyFiniteChainComplexToLimComplexOfInjective L K hj ≫
        (relativeChainComplexTower L (fun n ↦ j.hom '' K n)
          (fun n ↦ Set.image_mono (K.subset_succ n))).limComplexπ n =
      (TopPair.ofSubset (K n)ᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
          (K.isCompact n).compl_range_ofSubset_compl_map ≫
        TopPair.twistedChainComplexMapOfFstEq (TopPair.ofSubsetMap j
          (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom (K n)) hj))
          (TopPair.ofSubsetMap_fst _ _) L := by
  rw [locallyFiniteChainComplexToLimComplexOfInjective, Category.assoc,
    ComplexTower.limComplexMap_comp_π,
    locallyFiniteChainComplexIsoLimComplex_hom_comp_limComplexπ_assoc,
    excisionRelativeChainComplexTowerMap_app]
  -- `(relativeChainComplexTower …).obj (op n)` is definitionally
  -- `(TopPair.ofSubset _).twistedChainComplex`, so after `excisionRelativeChainComplexTowerMap_app`
  -- both sides are the same `twistedChainComplexMapOfFstEq` composite.
  rfl

/-- For an open embedding `j : V ⟶ X` and a compact exhaustion `K` with
`closure (j '' Kₙ) ⊆ Set.range j`, `locallyFiniteChainComplexToLimComplexOfInjective` is a
quasi-isomorphism. -/
theorem quasiIso_locallyFiniteChainComplexToLimComplexOfInjective (K : CompactExhaustion V)
    (hj : IsOpenEmbedding j.hom) (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) :
    QuasiIso (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) := by
  have := quasiIso_limComplexMap_excisionRelativeChainComplexTowerMap L K K.subset_succ hj hK
  exact quasiIso_comp _ _

end ExcisionTower

section ExhaustionRestriction

variable {V X : TopCat.{v}} {j : V ⟶ X}
  (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- **Open restriction in Borel–Moore homology via a compact exhaustion.** Given an open embedding
`j : V ⟶ X` and a compact exhaustion `K` of `V` with `closure (j '' Kₙ) ⊆ Set.range j`, this
morphism `Hₖ^BM(X; L) ⟶ Hₖ^BM(V; j⁎L)` is obtained by inverting the excision quasi-isomorphism
`locallyFiniteChainComplexToLimComplexOfInjective`. By
`borelMooreHomologyRestrictOfExhaustion_eq`, it does not depend on the choice of `K`. -/
def borelMooreHomologyRestrictOfExhaustion (hj : IsOpenEmbedding j.hom)
    (K : CompactExhaustion V) (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) (k : ℕ) :
    borelMooreHomology L k ⟶ borelMooreHomology ((pullback j.hom).obj L) k :=
  have := quasiIso_locallyFiniteChainComplexToLimComplexOfInjective L K hj hK
  HomologicalComplex.homologyMap
      (locallyFiniteChainComplexToLimComplex L (fun n ↦ j.hom '' K n)
        (fun n ↦ Set.image_mono (K.subset_succ n))
        (fun n ↦ (K.isCompact n).image j.hom.continuous)) k ≫
    inv (HomologicalComplex.homologyMap
      (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) k)

/-- The defining zigzag equation for `borelMooreHomologyRestrictOfExhaustion`. -/
@[reassoc (attr := simp)]
theorem borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective
    (hj : IsOpenEmbedding j.hom) (K : CompactExhaustion V)
    (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) (k : ℕ) :
    borelMooreHomologyRestrictOfExhaustion L hj K hK k ≫
        HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) k =
      HomologicalComplex.homologyMap
        (locallyFiniteChainComplexToLimComplex L (fun n ↦ j.hom '' K n)
          (fun n ↦ Set.image_mono (K.subset_succ n))
          (fun n ↦ (K.isCompact n).image j.hom.continuous)) k := by
  have := quasiIso_locallyFiniteChainComplexToLimComplexOfInjective L K hj hK
  simp [borelMooreHomologyRestrictOfExhaustion]

/-- Uniqueness characterization of `borelMooreHomologyRestrictOfExhaustion`: a morphism
`Hₖ^BM(X; L) ⟶ Hₖ^BM(V; j⁎L)` equals open restriction if and only if postcomposing with
`locallyFiniteChainComplexToLimComplexOfInjective` yields
`locallyFiniteChainComplexToLimComplex`. -/
theorem eq_borelMooreHomologyRestrictOfExhaustion_iff (hj : IsOpenEmbedding j.hom)
    (K : CompactExhaustion V) (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) (k : ℕ)
    (φ : borelMooreHomology L k ⟶ borelMooreHomology ((pullback j.hom).obj L) k) :
    φ = borelMooreHomologyRestrictOfExhaustion L hj K hK k ↔
      φ ≫ HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) k =
        HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplex L (fun n ↦ j.hom '' K n)
            (fun n ↦ Set.image_mono (K.subset_succ n))
            (fun n ↦ (K.isCompact n).image j.hom.continuous)) k := by
  have := quasiIso_locallyFiniteChainComplexToLimComplexOfInjective L K hj hK
  constructor
  · rintro rfl
    exact
      borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective
        L hj K hK k
  · intro h
    rw [← cancel_mono (HomologicalComplex.homologyMap
        (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) k),
      h,
      borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective]

/-- **Ladder naturality of exhaustion-explicit open restriction.** Given chain maps `a` and `b`
and a chain map `m` between the ambient relative limit complexes forming commuting squares with
`locallyFiniteChainComplexToLimComplex` and `locallyFiniteChainComplexToLimComplexOfInjective`,
open restriction intertwines `HomologicalComplex.homologyMap a k` and
`HomologicalComplex.homologyMap b k`. -/
@[reassoc]
theorem homologyMap_comp_borelMooreHomologyRestrictOfExhaustion
    {V₁ X₁ V₂ X₂ : TopCat.{v}} {j₁ : V₁ ⟶ X₁} {j₂ : V₂ ⟶ X₂}
    {L₁ : LocalCoefficientSystem.{u, v, max v w} R X₁}
    {L₂ : LocalCoefficientSystem.{u, v, max v w} R X₂}
    {hj₁ : IsOpenEmbedding j₁.hom} {hj₂ : IsOpenEmbedding j₂.hom}
    {K₁ : CompactExhaustion V₁} {K₂ : CompactExhaustion V₂}
    {hK₁ : ∀ n, closure (j₁.hom '' K₁ n) ⊆ Set.range j₁.hom}
    {hK₂ : ∀ n, closure (j₂.hom '' K₂ n) ⊆ Set.range j₂.hom}
    {a : locallyFiniteChainComplex L₁ ⟶ locallyFiniteChainComplex L₂}
    {b : locallyFiniteChainComplex ((pullback j₁.hom).obj L₁) ⟶
      locallyFiniteChainComplex ((pullback j₂.hom).obj L₂)}
    {m : (relativeChainComplexTower L₁ (fun n ↦ j₁.hom '' K₁ n)
        (fun n ↦ Set.image_mono (K₁.subset_succ n))).limComplex ⟶
      (relativeChainComplexTower L₂ (fun n ↦ j₂.hom '' K₂ n)
        (fun n ↦ Set.image_mono (K₂.subset_succ n))).limComplex}
    (hleft : a ≫ locallyFiniteChainComplexToLimComplex L₂ (fun n ↦ j₂.hom '' K₂ n)
        (fun n ↦ Set.image_mono (K₂.subset_succ n))
        (fun n ↦ (K₂.isCompact n).image j₂.hom.continuous) =
      locallyFiniteChainComplexToLimComplex L₁ (fun n ↦ j₁.hom '' K₁ n)
        (fun n ↦ Set.image_mono (K₁.subset_succ n))
        (fun n ↦ (K₁.isCompact n).image j₁.hom.continuous) ≫ m)
    (hright : b ≫ locallyFiniteChainComplexToLimComplexOfInjective L₂ K₂ hj₂.injective =
      locallyFiniteChainComplexToLimComplexOfInjective L₁ K₁ hj₁.injective ≫ m)
    (k : ℕ) :
    HomologicalComplex.homologyMap a k ≫
        borelMooreHomologyRestrictOfExhaustion L₂ hj₂ K₂ hK₂ k =
      borelMooreHomologyRestrictOfExhaustion L₁ hj₁ K₁ hK₁ k ≫
        HomologicalComplex.homologyMap b k := by
  have := quasiIso_locallyFiniteChainComplexToLimComplexOfInjective L₂ K₂ hj₂ hK₂
  have hr₁ :=
    borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective
      L₁ hj₁ K₁ hK₁ k
  have hr₂ :=
    borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective
      L₂ hj₂ K₂ hK₂ k
  rw [← cancel_mono (HomologicalComplex.homologyMap
      (locallyFiniteChainComplexToLimComplexOfInjective L₂ K₂ hj₂.injective) k),
    Category.assoc, hr₂]
  calc HomologicalComplex.homologyMap a k ≫
        HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplex L₂ (fun n ↦ j₂.hom '' K₂ n)
            (fun n ↦ Set.image_mono (K₂.subset_succ n))
            (fun n ↦ (K₂.isCompact n).image j₂.hom.continuous)) k
    _ = HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplex L₁ (fun n ↦ j₁.hom '' K₁ n)
            (fun n ↦ Set.image_mono (K₁.subset_succ n))
            (fun n ↦ (K₁.isCompact n).image j₁.hom.continuous)) k ≫
          HomologicalComplex.homologyMap m k := by
        rw [← HomologicalComplex.homologyMap_comp, hleft, HomologicalComplex.homologyMap_comp]
    _ = borelMooreHomologyRestrictOfExhaustion L₁ hj₁ K₁ hK₁ k ≫
          HomologicalComplex.homologyMap b k ≫
            HomologicalComplex.homologyMap
              (locallyFiniteChainComplexToLimComplexOfInjective L₂ K₂ hj₂.injective) k := by
        rw [← hr₁, Category.assoc, ← HomologicalComplex.homologyMap_comp, ← hright,
          HomologicalComplex.homologyMap_comp]
    _ = (borelMooreHomologyRestrictOfExhaustion L₁ hj₁ K₁ hK₁ k ≫
          HomologicalComplex.homologyMap b k) ≫
          HomologicalComplex.homologyMap
            (locallyFiniteChainComplexToLimComplexOfInjective L₂ K₂ hj₂.injective) k :=
        (Category.assoc _ _ _).symm

/-- Restricting via a compact exhaustion and mapping into the relative stage `(V, V \ S)` for any
compact subset `S : Set V`, followed by applying the excision map
`TopPair.twistedChainComplexMapOfFstEq` into `(X, X \ j '' S)`, agrees with mapping directly into
the relative stage `(X, X \ j '' S)`. -/
@[reassoc]
theorem borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToRelative
    (hj : IsOpenEmbedding j.hom) (K : CompactExhaustion V)
    (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) (k : ℕ)
    (S : Set V) (hS : IsCompact S) :
    borelMooreHomologyRestrictOfExhaustion L hj K hK k ≫
        HomologicalComplex.homologyMap
          ((TopPair.ofSubset Sᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
              hS.compl_range_ofSubset_compl_map ≫
            TopPair.twistedChainComplexMapOfFstEq (TopPair.ofSubsetMap j
              (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom S) hj.injective))
              (TopPair.ofSubsetMap_fst _ _) L) k =
      HomologicalComplex.homologyMap
        ((TopPair.ofSubset (j.hom '' S)ᶜ).locallyFiniteChainComplexToRelative L
          (hS.image j.hom.continuous).compl_range_ofSubset_compl_map) k := by
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hS
  -- First establish the identity at stage `n` (`S ⊆ K n`), then project from stage `n` to `S`.
  have hstage :
      borelMooreHomologyRestrictOfExhaustion L hj K hK k ≫
          HomologicalComplex.homologyMap
            ((TopPair.ofSubset (K n)ᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
                (K.isCompact n).compl_range_ofSubset_compl_map ≫
              TopPair.twistedChainComplexMapOfFstEq (TopPair.ofSubsetMap j
                (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom (K n)) hj.injective))
                (TopPair.ofSubsetMap_fst _ _) L) k =
        HomologicalComplex.homologyMap
          ((TopPair.ofSubset (j.hom '' K n)ᶜ).locallyFiniteChainComplexToRelative L
            ((K.isCompact n).image j.hom.continuous).compl_range_ofSubset_compl_map) k := by
    have hπ : HomologicalComplex.homologyMap
          ((TopPair.ofSubset (K n)ᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
              (K.isCompact n).compl_range_ofSubset_compl_map ≫
            TopPair.twistedChainComplexMapOfFstEq (TopPair.ofSubsetMap j
              (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom (K n)) hj.injective))
              (TopPair.ofSubsetMap_fst _ _) L) k =
        HomologicalComplex.homologyMap
          (locallyFiniteChainComplexToLimComplexOfInjective L K hj.injective) k ≫
        HomologicalComplex.homologyMap
          ((relativeChainComplexTower L (fun m ↦ j.hom '' K m)
            (fun m ↦ Set.image_mono (K.subset_succ m))).limComplexπ n) k := by
      rw [← HomologicalComplex.homologyMap_comp,
        locallyFiniteChainComplexToLimComplexOfInjective_comp_limComplexπ]
      rfl
    have hr :=
      borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToLimComplexOfInjective
        L hj K hK k
    exact (congrArg (_ ≫ ·) hπ).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hr).trans <|
        (HomologicalComplex.homologyMap_comp _ _ k).symm.trans <|
          congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
            (locallyFiniteChainComplexToLimComplex_comp_limComplexπ L (fun m ↦ j.hom '' K m)
              (fun m ↦ Set.image_mono (K.subset_succ m))
              (fun m ↦ (K.isCompact m).image j.hom.continuous) n)
  let TV := TopTriple.ofSubset (Set.compl_subset_compl.2 hn)
  let TX := TopTriple.ofSubset (Set.compl_subset_compl.2 (Set.image_mono (f := j.hom) hn))
  let pS := TopPair.ofSubsetMap j (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom S) hj.injective)
  let pK := TopPair.ofSubsetMap j
    (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom (K n)) hj.injective)
  have hsq : TV.twistedChainComplexTotalToOuter ((pullback j.hom).obj L) ≫
        TopPair.twistedChainComplexMapOfFstEq pS (TopPair.ofSubsetMap_fst _ _) L =
      TopPair.twistedChainComplexMapOfFstEq pK (TopPair.ofSubsetMap_fst _ _) L ≫
        TX.twistedChainComplexTotalToOuter L := by
    apply TopPair.twistedChainComplex_hom_ext_of_π_comp_eq
      (ψ₁ := twistedChainComplexMap j L) (ψ₂ := twistedChainComplexMap j L) _ _ rfl
    · refine (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _)
          (TV.twistedChainComplexπ_comp_totalToOuter ((pullback j.hom).obj L))).trans ?_
      exact TopPair.twistedChainComplexπ_comp_twistedChainComplexMapOfFstEq pS
        (TopPair.ofSubsetMap_fst _ _) L
    · refine (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (TopPair.twistedChainComplexπ_comp_twistedChainComplexMapOfFstEq pK
          (TopPair.ofSubsetMap_fst _ _) L)).trans <|
        (Category.assoc _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (TX.twistedChainComplexπ_comp_totalToOuter L)
  have hchain : (TopPair.ofSubset Sᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
        hS.compl_range_ofSubset_compl_map ≫
      TopPair.twistedChainComplexMapOfFstEq pS (TopPair.ofSubsetMap_fst _ _) L =
      ((TopPair.ofSubset (K n)ᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
          (K.isCompact n).compl_range_ofSubset_compl_map ≫
        TopPair.twistedChainComplexMapOfFstEq pK (TopPair.ofSubsetMap_fst _ _) L) ≫
        TX.twistedChainComplexTotalToOuter L := by
    refine (congrArg (· ≫ _)
      (TopTriple.locallyFiniteChainComplexToRelative_comp_twistedChainComplexTotalToOuter TV
        ((pullback j.hom).obj L) (K.isCompact n).compl_range_ofSubset_compl_map
        hS.compl_range_ofSubset_compl_map).symm).trans ?_
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) hsq).trans (Category.assoc _ _ _).symm
  refine (congrArg (fun φ ↦ _ ≫ HomologicalComplex.homologyMap φ k) hchain).trans ?_
  refine (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ k)).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) hstage).trans <|
    (HomologicalComplex.homologyMap_comp _ _ k).symm.trans ?_
  exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
    (TopTriple.locallyFiniteChainComplexToRelative_comp_twistedChainComplexTotalToOuter TX L
      ((K.isCompact n).image j.hom.continuous).compl_range_ofSubset_compl_map
      (hS.image j.hom.continuous).compl_range_ofSubset_compl_map)

/-- `locallyFiniteChainComplexToLimComplexOfInjective` is compatible with enlargement of the
compact exhaustion of `V`. -/
@[reassoc]
lemma locallyFiniteChainComplexToLimComplexOfInjective_comp_limComplexMap
    (hj : Function.Injective j.hom) {K K' : CompactExhaustion V} (h : ∀ n, K n ⊆ K' n) :
    locallyFiniteChainComplexToLimComplexOfInjective L K' hj ≫
        ComplexTower.limComplexMap (relativeChainComplexTowerMap L
          (fun n ↦ Set.image_mono (K.subset_succ n))
          (fun n ↦ Set.image_mono (K'.subset_succ n))
          fun n ↦ Set.image_mono (h n)) =
      locallyFiniteChainComplexToLimComplexOfInjective L K hj := by
  rw [locallyFiniteChainComplexToLimComplexOfInjective,
    locallyFiniteChainComplexToLimComplexOfInjective,
    locallyFiniteChainComplexIsoLimComplex_hom_eq, locallyFiniteChainComplexIsoLimComplex_hom_eq,
    Category.assoc]
  exact locallyFiniteChainComplexToLimComplex_comp_limComplexMap_excision L K.subset_succ
    K'.subset_succ K.isCompact K'.isCompact h hj

private lemma borelMooreHomologyRestrictOfExhaustion_eq_of_subset (hj : IsOpenEmbedding j.hom)
    {K K' : CompactExhaustion V} (h : ∀ n, K n ⊆ K' n)
    (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom)
    (hK' : ∀ n, closure (j.hom '' K' n) ⊆ Set.range j.hom) (k : ℕ) :
    borelMooreHomologyRestrictOfExhaustion L hj K' hK' k =
      borelMooreHomologyRestrictOfExhaustion L hj K hK k := by
  simpa only [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id] using
    (homologyMap_comp_borelMooreHomologyRestrictOfExhaustion (hj₁ := hj) (hj₂ := hj)
      (hK₁ := hK') (hK₂ := hK)
      (a := 𝟙 (locallyFiniteChainComplex L))
      (b := 𝟙 (locallyFiniteChainComplex ((pullback j.hom).obj L)))
      (by rw [Category.id_comp, locallyFiniteChainComplexToLimComplex_comp_limComplexMap L
        (fun n ↦ Set.image_mono (K.subset_succ n))
        (fun n ↦ Set.image_mono (K'.subset_succ n)) _ _ fun n ↦ Set.image_mono (h n)])
      (by rw [Category.id_comp,
        locallyFiniteChainComplexToLimComplexOfInjective_comp_limComplexMap L hj.injective h])
      k).symm

/-- **Exhaustion independence of open restriction.** Any two compact exhaustions of `V` whose
images in `X` have closure in `Set.range j` define the same open restriction map on Borel–Moore
homology. -/
theorem borelMooreHomologyRestrictOfExhaustion_eq (hj : IsOpenEmbedding j.hom)
    (K K' : CompactExhaustion V)
    (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom)
    (hK' : ∀ n, closure (j.hom '' K' n) ⊆ Set.range j.hom) (k : ℕ) :
    borelMooreHomologyRestrictOfExhaustion L hj K hK k =
      borelMooreHomologyRestrictOfExhaustion L hj K' hK' k := by
  let K'' := K.unionImage K' continuous_id IsOpenMap.id
  have hK'' (n : ℕ) : closure (j.hom '' K'' n) ⊆ Set.range j.hom := by
    simp only [K'', CompactExhaustion.unionImage_apply, Set.image_id, Set.image_union,
      closure_union]
    exact Set.union_subset (hK n) (hK' n)
  exact (borelMooreHomologyRestrictOfExhaustion_eq_of_subset L hj
      (fun _ ↦ by simp [K'']) hK hK'' k).symm.trans
    (borelMooreHomologyRestrictOfExhaustion_eq_of_subset L hj
      (fun _ ↦ by simp [K'']) hK' hK'' k)

end ExhaustionRestriction

section CanonicalRestriction

variable {V X : TopCat.{v}}

/-- **Canonical open restriction in Borel–Moore homology.** For an open embedding `j : V ⟶ X`
into a Hausdorff space `X` from a weakly locally compact, sigma-compact space `V`, this is the
restriction morphism `Hₖ^BM(X; L) ⟶ Hₖ^BM(V; j⁎L)`. It agrees with
`borelMooreHomologyRestrictOfExhaustion` for every compact exhaustion of `V`. -/
def borelMooreHomologyRestrict [T2Space X] [WeaklyLocallyCompactSpace V] [SigmaCompactSpace V]
    (j : V ⟶ X) (hj : IsOpenEmbedding j.hom)
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ) :
    borelMooreHomology L k ⟶ borelMooreHomology ((pullback j.hom).obj L) k :=
  borelMooreHomologyRestrictOfExhaustion L hj (CompactExhaustion.choice V)
    ((CompactExhaustion.choice V).closure_image_subset_range j.hom.continuous) k

/-- Canonical open restriction agrees with the exhaustion-explicit restriction for every compact
exhaustion of `V`. -/
theorem borelMooreHomologyRestrict_eq_ofExhaustion [T2Space X] [WeaklyLocallyCompactSpace V]
    [SigmaCompactSpace V] (j : V ⟶ X) (hj : IsOpenEmbedding j.hom)
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (K : CompactExhaustion V)
    (hK : ∀ n, closure (j.hom '' K n) ⊆ Set.range j.hom) (k : ℕ) :
    borelMooreHomologyRestrict j hj L k =
      borelMooreHomologyRestrictOfExhaustion L hj K hK k :=
  borelMooreHomologyRestrictOfExhaustion_eq L hj _ K _ hK k

/-- Canonical open restriction followed by mapping into the relative stage `(V, V \ S)` for any
compact subset `S : Set V` and applying the excision map `TopPair.twistedChainComplexMapOfFstEq`
into `(X, X \ j '' S)` agrees with mapping directly into the relative stage `(X, X \ j '' S)`. -/
@[reassoc]
theorem borelMooreHomologyRestrict_comp_locallyFiniteChainComplexToRelative
    [T2Space X] [WeaklyLocallyCompactSpace V] [SigmaCompactSpace V]
    (j : V ⟶ X) (hj : IsOpenEmbedding j.hom)
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ)
    (S : Set V) (hS : IsCompact S) :
    borelMooreHomologyRestrict j hj L k ≫
        HomologicalComplex.homologyMap
          ((TopPair.ofSubset Sᶜ).locallyFiniteChainComplexToRelative ((pullback j.hom).obj L)
              hS.compl_range_ofSubset_compl_map ≫
            TopPair.twistedChainComplexMapOfFstEq (TopPair.ofSubsetMap j
              (Set.SurjOn.mapsTo_compl (Set.surjOn_image j.hom S) hj.injective))
              (TopPair.ofSubsetMap_fst _ _) L) k =
      HomologicalComplex.homologyMap
        (TopPair.locallyFiniteChainComplexToRelative
          (TopPair.ofSubset (j.hom '' S)ᶜ) L
          (hS.image j.hom.continuous).compl_range_ofSubset_compl_map) k := by
  rw [borelMooreHomologyRestrict_eq_ofExhaustion j hj L (CompactExhaustion.choice V)
    ((CompactExhaustion.choice V).closure_image_subset_range j.hom.continuous) k]
  exact borelMooreHomologyRestrictOfExhaustion_comp_locallyFiniteChainComplexToRelative L hj
    (CompactExhaustion.choice V) _ k S hS

end CanonicalRestriction

end TauCeti.LocalCoefficientSystem
