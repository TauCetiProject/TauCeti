/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex

/-!
# Limit pages and convergence of reindexed spectral sequences

Let `E` be a spectral sequence with first page `r₀`, and `E' = E.reindex d f hf hd` the same
spectral sequence read through a shift `d` of the page numbers and a bijection `f : κ' ≃ κ` of the
positions (`CategoryTheory.SpectralSequence.reindex`), starting on the page `r₀'` with
`r₀ ≤ r₀' + d`. This file shows that reindexing changes nothing about limit pages and convergence.

The object at `j` on the page `r` of `E'` is the object at `f j` on the page `r + d` of `E`, and the
short complexes of the pages through these objects are identified with those of `E`
(`HomologicalComplex.restrictionScIsoOfSurjective`). So, under the identification of the objects
at `j` and `f j` on the first pages, the cycle and boundary towers of `E'` at `j` are those of `E`
at `f j` from the page `r₀' + d` on, that is, those of the rebased spectral sequence
`E.fromPage (r₀' + d)`
(`CategoryTheory.SpectralSequence.cyclesSubobject_reindex`,
`CategoryTheory.SpectralSequence.boundariesSubobject_reindex`). Hence `E'` has a limit page at `j`
exactly when `E` has one at `f j` (`CategoryTheory.SpectralSequence.hasLimitPageAt_reindex_iff`),
and the two limit pages are isomorphic (`CategoryTheory.SpectralSequence.reindexLimitPageIso`),
naturally in the spectral sequence
(`CategoryTheory.SpectralSequence.Hom.limitPageMap_comp_reindexLimitPageIso_hom`).

A bidegree assignment `A` of `E` pulls back to the bidegree assignment `A.comap d f` of `E'`
(`TauCeti.BidegreeAssignment.comap`), with the same filtration and total degrees read through `f`.
Weak convergence, convergence and strong convergence of `E` with respect to `A` give the same
structures for `E'` with respect to `A.comap d f`, with the same abutment
(`CategoryTheory.SpectralSequence.WeakConvergence.reindex`,
`CategoryTheory.SpectralSequence.Convergence.reindex`,
`CategoryTheory.SpectralSequence.StrongConvergence.reindex`). A comparison of `E` that is natural
in the spectral sequence stays natural after reindexing
(`CategoryTheory.SpectralSequence.WeakConvergence.limitPageMap_comp_reindex_comparison_hom`).
This is how a convergence theorem proved in the native indexing of a spectral sequence, such as
Mathlib's indexing of the spectral sequence of a filtered complex, is read in the classical
homological or cohomological indexings.

## Main definitions

* `CategoryTheory.SpectralSequence.reindexLimitPageIso`: the limit page of `E.reindex d f` at `j`
  is the limit page of `E` at `f j`.
* `CategoryTheory.SpectralSequence.WeakConvergence.reindex`,
  `CategoryTheory.SpectralSequence.Convergence.reindex`,
  `CategoryTheory.SpectralSequence.StrongConvergence.reindex`: convergence of a reindexed
  spectral sequence.

## Main results

* `CategoryTheory.SpectralSequence.cyclesSubobject_reindex`,
  `CategoryTheory.SpectralSequence.boundariesSubobject_reindex`: the towers of `E.reindex d f`.
* `CategoryTheory.SpectralSequence.hasLimitPageAt_reindex_iff`: `E.reindex d f` has a limit page at
  `j` if and only if `E` has one at `f j`.
* `CategoryTheory.SpectralSequence.Hom.limitPageMap_comp_reindexLimitPageIso_hom`: naturality of
  `reindexLimitPageIso`.
* `CategoryTheory.SpectralSequence.WeakConvergence.limitPageMap_comp_reindex_comparison_hom`:
  naturality of the comparison of a reindexed weak convergence structure.
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C] {κ κ' : Type*} {c : ℤ → ComplexShape κ}
  {c' : ℤ → ComplexShape κ'} {r₀ r₀' : ℤ} (d : ℤ) (f : κ' ≃ κ)
  (hf : ∀ r i j, (c' r).Rel i j ↔ (c (r + d)).Rel (f i) (f j)) (hd : r₀ ≤ r₀' + d)
  (E : SpectralSequence C c r₀)

/-! ### The towers of a reindexed spectral sequence -/

section Towers

/-- The short complex through the object at `j` of the page `r` of `E.reindex d f` is the short
complex through the object at `f j` of the page `r + d` of `E`. -/
private noncomputable def reindexPageScIso (r : ℤ) (hr : r₀' ≤ r) (j : κ') :
    ((E.reindex d f hf hd).page r hr).sc j ≅ (E.page (r + d)).sc (f j) :=
  (E.page (r + d)).restrictionScIsoOfSurjective
    (ComplexShape.Embedding.mk' _ _ f f.injective (hf r)) f.surjective j (f j) rfl

private lemma reindexPageScIso_hom_τ₂ (r : ℤ) (hr : r₀' ≤ r) (j : κ') :
    (reindexPageScIso d f hf hd E r hr j).hom.τ₂ =
      (E.reindexPageXIso d f hf hd r (r + d) hr rfl j (f j) rfl).hom := by
  simp only [reindexPageScIso, HomologicalComplex.restrictionScIsoOfSurjective_hom_τ₂,
    HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_hom, reindexPageXIso_hom_self]
  -- The object at `j` on the page `r` of `E.reindex d f` is by definition the object at `f j` on
  -- the page `r + d` of `E`, so the two identities agree.
  rfl

private lemma reindexPageScIso_inv_τ₂ (r : ℤ) (hr : r₀' ≤ r) (j : κ') :
    (reindexPageScIso d f hf hd E r hr j).inv.τ₂ =
      (E.reindexPageXIso d f hf hd r (r + d) hr rfl j (f j) rfl).inv := by
  rw [← cancel_epi (E.reindexPageXIso d f hf hd r (r + d) hr rfl j (f j) rfl).hom,
    Iso.hom_inv_id, ← reindexPageScIso_hom_τ₂]
  simp [← ShortComplex.comp_τ₂]

private lemma homologyMap_reindexPageScIso_hom (r : ℤ) (hr : r₀' ≤ r) (j : κ') :
    ShortComplex.homologyMap (reindexPageScIso d f hf hd E r hr j).hom =
      ((E.page (r + d)).restrictionHomologyIsoOfSurjective
        (ComplexShape.Embedding.mk' _ _ f f.injective (hf r)) f.surjective j (f j) rfl).hom :=
  HomologicalComplex.homologyMap_restrictionScIsoOfSurjective_hom _ _ _ _ _ _

/-- The identification of the homology of the page `r` of `E.reindex d f` with the next page,
followed by the identification of the objects with those of `E`, is the map in homology of
`reindexPageScIso` followed by the identification `E.iso` for `E`, whichever way the index of the
next page of `E` is written. -/
private lemma reindex_iso_hom_reindexPageXIso_hom (r : ℤ) (hr : r₀' ≤ r) (j : κ') (t : ℤ)
    (ht : r + 1 + d = t) :
    ((E.reindex d f hf hd).iso r (r + 1) j rfl hr).hom ≫
        (E.reindexPageXIso d f hf hd (r + 1) t (by lia) ht j (f j) rfl).hom =
      ShortComplex.homologyMap (reindexPageScIso d f hf hd E r hr j).hom ≫
        (E.iso (r + d) t (f j) (by lia) (by lia)).hom := by
  subst ht
  rw [reindex_iso, Iso.trans_hom, homologyMap_reindexPageScIso_hom]
  exact (congrArg (_ ≫ ·) (reindexPageXIso_hom_self ..)).trans (Category.comp_id _)

/-- The presentations of the pages of `E.reindex d f` at `j` are mapped to those of the pages of
`E.fromPage (r₀' + d)` at `f j`, through the identifications of the objects. -/
private theorem pagePresentation_reindex_mapsTo (j : κ') (r : ℤ) (hr : r₀' ≤ r) :
    ∀ (t : ℤ) (ht : r + d = t),
      ((E.reindex d f hf hd).pagePresentation j r hr).MapsTo
        ((E.fromPage (r₀' + d) hd).pagePresentation (f j) t (by lia))
        (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom
        (E.reindexPageXIso d f hf hd r t hr ht j (f j) rfl).hom := by
  induction r, hr using Int.leInduction with
  | base =>
    rintro t rfl
    rw [pagePresentation_self, pagePresentation_self]
    exact SubquotientPresentation.mapsTo_refl _
  | succ r hr ih =>
    intro t ht
    obtain rfl : t = r + d + 1 := by lia
    rw [pagePresentation_add_one _ _ r hr, pagePresentation_add_one _ _ (r + d) (by lia)]
    have h := ShortComplex.homologyPresentation_mapsTo _ (reindexPageScIso d f hf hd E r hr j).hom
    rw [reindexPageScIso_hom_τ₂] at h
    refine ((ih (r + d) rfl).trans h).mapIso ?_
    rw [reindex_iso_hom_reindexPageXIso_hom, fromPage_iso]

/-- The presentations of the pages of `E.fromPage (r₀' + d)` at `f j` are mapped to those of the
pages of `E.reindex d f` at `j`, through the identifications of the objects. -/
private theorem pagePresentation_fromPage_mapsTo_reindex (j : κ') (r : ℤ) (hr : r₀' ≤ r) :
    ∀ (t : ℤ) (ht : r + d = t),
      ((E.fromPage (r₀' + d) hd).pagePresentation (f j) t (by lia)).MapsTo
        ((E.reindex d f hf hd).pagePresentation j r hr)
        (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).inv
        (E.reindexPageXIso d f hf hd r t hr ht j (f j) rfl).inv := by
  induction r, hr using Int.leInduction with
  | base =>
    rintro t rfl
    rw [pagePresentation_self, pagePresentation_self]
    exact SubquotientPresentation.mapsTo_refl _
  | succ r hr ih =>
    intro t ht
    obtain rfl : t = r + d + 1 := by lia
    rw [pagePresentation_add_one _ _ r hr, pagePresentation_add_one _ _ (r + d) (by lia)]
    have h := ShortComplex.homologyPresentation_mapsTo _ (reindexPageScIso d f hf hd E r hr j).inv
    rw [reindexPageScIso_inv_τ₂] at h
    refine ((ih (r + d) rfl).trans h).mapIso ?_
    rw [Iso.eq_comp_inv, Category.assoc, reindex_iso_hom_reindexPageXIso_hom]
    simp [← ShortComplex.homologyMap_comp_assoc]

/-- **The cycle tower of a reindexed spectral sequence.** The cycles of the page `r` of
`E.reindex d f` at `j` are the pullback of the cycles of the page `r + d` of `E.fromPage (r₀' + d)`
at `f j`, along the identification of the objects at `j` and `f j` on the first pages. -/
theorem cyclesSubobject_reindex (j : κ') (r : ℤ) (hr : r₀' ≤ r) :
    (E.reindex d f hf hd).cyclesSubobject j r hr =
      (Subobject.pullback
          (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom).obj
        ((E.fromPage (r₀' + d) hd).cyclesSubobject (f j) (r + d) (by lia)) := by
  simpa only [pagePresentation_Z] using (Subobject.pullback_eq_of_comp_eq_id (Iso.hom_inv_id _)
    (pagePresentation_reindex_mapsTo d f hf hd E j r hr _ rfl).Z_le_pullback
    (pagePresentation_fromPage_mapsTo_reindex d f hf hd E j r hr _ rfl).Z_le_pullback).symm

/-- **The boundary tower of a reindexed spectral sequence.** The boundaries of the page `r` of
`E.reindex d f` at `j` are the pullback of the boundaries of the page `r + d` of
`E.fromPage (r₀' + d)` at `f j`, along the identification of the objects at `j` and `f j` on the
first pages. -/
theorem boundariesSubobject_reindex (j : κ') (r : ℤ) (hr : r₀' ≤ r) :
    (E.reindex d f hf hd).boundariesSubobject j r hr =
      (Subobject.pullback
          (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom).obj
        ((E.fromPage (r₀' + d) hd).boundariesSubobject (f j) (r + d) (by lia)) := by
  simpa only [pagePresentation_B] using (Subobject.pullback_eq_of_comp_eq_id (Iso.hom_inv_id _)
    (pagePresentation_reindex_mapsTo d f hf hd E j r hr _ rfl).B_le_pullback
    (pagePresentation_fromPage_mapsTo_reindex d f hf hd E j r hr _ rfl).B_le_pullback).symm

/-- The presentation of the object at `f j` on the page `r₀' + d` of `E` by the identity of the
object at `j` on the first page of `E.reindex d f`; its preimages are the pullbacks along the
identification of the two objects. -/
private noncomputable def reindexFirstPagePresentation (j : κ') :
    SubquotientPresentation (((E.reindex d f hf hd).page r₀').X j) ((E.page (r₀' + d)).X (f j)) :=
  (SubquotientPresentation.refl _).mapIso (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j
    (f j) rfl)

private lemma reindexFirstPagePresentation_preimage (j : κ')
    (K : Subobject ((E.page (r₀' + d)).X (f j))) :
    (reindexFirstPagePresentation d f hf hd E j).preimage K =
      (Subobject.pullback
          (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom).obj
        K := by
  rw [reindexFirstPagePresentation, SubquotientPresentation.preimage_mapIso,
    SubquotientPresentation.preimage_refl]

private theorem range_cyclesSubobject_reindex (j : κ') :
    (Set.range fun r : {r : ℤ // r₀' ≤ r} ↦
        (E.reindex d f hf hd).cyclesSubobject j r.val r.property) =
      (reindexFirstPagePresentation d f hf hd E j).preimage ''
        Set.range fun t : {t : ℤ // r₀' + d ≤ t} ↦
        (E.fromPage (r₀' + d) hd).cyclesSubobject (f j) t.val t.property := by
  rw [← Set.range_comp]
  ext Z
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    refine ⟨⟨r + d, by lia⟩, ?_⟩
    simp only [Function.comp_apply, reindexFirstPagePresentation_preimage, cyclesSubobject_reindex]
  · rintro ⟨⟨t, ht⟩, rfl⟩
    refine ⟨⟨t - d, by lia⟩, ?_⟩
    simp only [Function.comp_apply, reindexFirstPagePresentation_preimage, cyclesSubobject_reindex,
      sub_add_cancel]

private theorem range_boundariesSubobject_reindex (j : κ') :
    (Set.range fun r : {r : ℤ // r₀' ≤ r} ↦
        (E.reindex d f hf hd).boundariesSubobject j r.val r.property) =
      (reindexFirstPagePresentation d f hf hd E j).preimage ''
        Set.range fun t : {t : ℤ // r₀' + d ≤ t} ↦
        (E.fromPage (r₀' + d) hd).boundariesSubobject (f j) t.val t.property := by
  rw [← Set.range_comp]
  ext B
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    refine ⟨⟨r + d, by lia⟩, ?_⟩
    simp only [Function.comp_apply, reindexFirstPagePresentation_preimage,
      boundariesSubobject_reindex]
  · rintro ⟨⟨t, ht⟩, rfl⟩
    refine ⟨⟨t - d, by lia⟩, ?_⟩
    simp only [Function.comp_apply, reindexFirstPagePresentation_preimage,
      boundariesSubobject_reindex, sub_add_cancel]

end Towers

/-! ### Limit pages -/

section LimitPage

/-- `E.reindex d f` has infinite cycles at `j` if and only if `E` has infinite cycles at `f j`. -/
theorem hasInfiniteCyclesAt_reindex_iff (j : κ') :
    (E.reindex d f hf hd).HasInfiniteCyclesAt j ↔ E.HasInfiniteCyclesAt (f j) := by
  rw [← E.hasInfiniteCyclesAt_fromPage_iff (f j) (r₀' + d) hd]
  have : Nonempty {t : ℤ // r₀' + d ≤ t} := ⟨⟨r₀' + d, le_rfl⟩⟩
  have h := (reindexFirstPagePresentation d f hf hd E j).exists_isGLB_preimage_iff
    (Set.range_nonempty fun t : {t : ℤ // r₀' + d ≤ t} ↦
      (E.fromPage (r₀' + d) hd).cyclesSubobject (f j) t.val t.property)
  rw [← range_cyclesSubobject_reindex] at h
  exact ⟨fun ⟨z⟩ ↦ ⟨h.1 z⟩, fun ⟨z⟩ ↦ ⟨h.2 z⟩⟩

/-- `E.reindex d f` has infinite boundaries at `j` if and only if `E` has infinite boundaries at
`f j`. -/
theorem hasInfiniteBoundariesAt_reindex_iff (j : κ') :
    (E.reindex d f hf hd).HasInfiniteBoundariesAt j ↔ E.HasInfiniteBoundariesAt (f j) := by
  rw [← E.hasInfiniteBoundariesAt_fromPage_iff (f j) (r₀' + d) hd]
  have : Nonempty {t : ℤ // r₀' + d ≤ t} := ⟨⟨r₀' + d, le_rfl⟩⟩
  have h := (reindexFirstPagePresentation d f hf hd E j).exists_isLUB_preimage_iff
    (Set.range_nonempty fun t : {t : ℤ // r₀' + d ≤ t} ↦
      (E.fromPage (r₀' + d) hd).boundariesSubobject (f j) t.val t.property)
  rw [← range_boundariesSubobject_reindex] at h
  exact ⟨fun ⟨b⟩ ↦ ⟨h.1 b⟩, fun ⟨b⟩ ↦ ⟨h.2 b⟩⟩

/-- `E.reindex d f` has a limit page at `j` if and only if `E` has a limit page at `f j`. -/
theorem hasLimitPageAt_reindex_iff (j : κ') :
    (E.reindex d f hf hd).HasLimitPageAt j ↔ E.HasLimitPageAt (f j) :=
  ⟨fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_reindex_iff d f hf hd j).1 h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_reindex_iff d f hf hd j).1 h.toHasInfiniteBoundariesAt },
   fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_reindex_iff d f hf hd j).2 h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_reindex_iff d f hf hd j).2 h.toHasInfiniteBoundariesAt }⟩

instance hasLimitPageAt_reindex (j : κ') [E.HasLimitPageAt (f j)] :
    (E.reindex d f hf hd).HasLimitPageAt j :=
  (E.hasLimitPageAt_reindex_iff d f hf hd j).2 inferInstance

/-- The infinite cycles of `E.reindex d f` at `j` are the pullback of those of
`E.fromPage (r₀' + d)` at `f j`. -/
theorem infiniteCycles_reindex (j : κ') [(E.reindex d f hf hd).HasInfiniteCyclesAt j]
    [(E.fromPage (r₀' + d) hd).HasInfiniteCyclesAt (f j)] :
    (E.reindex d f hf hd).infiniteCycles j =
      (Subobject.pullback
          (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom).obj
        ((E.fromPage (r₀' + d) hd).infiniteCycles (f j)) := by
  have : Nonempty {t : ℤ // r₀' + d ≤ t} := ⟨⟨r₀' + d, le_rfl⟩⟩
  refine infiniteCycles_eq_of_isGLB _ _ ?_
  rw [range_cyclesSubobject_reindex, ← reindexFirstPagePresentation_preimage]
  exact ((reindexFirstPagePresentation d f hf hd E j).isGLB_preimage_iff
    (Set.range_nonempty _)).2 (isGLB_infiniteCycles _ _)

/-- The infinite boundaries of `E.reindex d f` at `j` are the pullback of those of
`E.fromPage (r₀' + d)` at `f j`. -/
theorem infiniteBoundaries_reindex (j : κ') [(E.reindex d f hf hd).HasInfiniteBoundariesAt j]
    [(E.fromPage (r₀' + d) hd).HasInfiniteBoundariesAt (f j)] :
    (E.reindex d f hf hd).infiniteBoundaries j =
      (Subobject.pullback
          (E.reindexPageXIso d f hf hd r₀' (r₀' + d) le_rfl rfl j (f j) rfl).hom).obj
        ((E.fromPage (r₀' + d) hd).infiniteBoundaries (f j)) := by
  have : Nonempty {t : ℤ // r₀' + d ≤ t} := ⟨⟨r₀' + d, le_rfl⟩⟩
  refine infiniteBoundaries_eq_of_isLUB _ _ ?_
  rw [range_boundariesSubobject_reindex, ← reindexFirstPagePresentation_preimage]
  exact ((reindexFirstPagePresentation d f hf hd E j).isLUB_preimage_iff
    (Set.range_nonempty _)).2 (isLUB_infiniteBoundaries _ _)

private lemma reindexLimitPagePresentation_B (j : κ') [(E.reindex d f hf hd).HasLimitPageAt j]
    [(E.fromPage (r₀' + d) hd).HasLimitPageAt (f j)] :
    ((E.reindex d f hf hd).limitPagePresentation j).B =
      ((reindexFirstPagePresentation d f hf hd E j).trans
        ((E.fromPage (r₀' + d) hd).limitPagePresentation (f j))).B := by
  rw [limitPagePresentation_B, SubquotientPresentation.trans_B, limitPagePresentation_B,
    reindexFirstPagePresentation_preimage, infiniteBoundaries_reindex]

private lemma reindexLimitPagePresentation_Z (j : κ') [(E.reindex d f hf hd).HasLimitPageAt j]
    [(E.fromPage (r₀' + d) hd).HasLimitPageAt (f j)] :
    ((E.reindex d f hf hd).limitPagePresentation j).Z =
      ((reindexFirstPagePresentation d f hf hd E j).trans
        ((E.fromPage (r₀' + d) hd).limitPagePresentation (f j))).Z := by
  rw [limitPagePresentation_Z, SubquotientPresentation.trans_Z, limitPagePresentation_Z,
    reindexFirstPagePresentation_preimage, infiniteCycles_reindex]

/-- The limit page of `E.reindex d f` at `j` is the limit page of `E.fromPage (r₀' + d)` at `f j`:
both are the quotient of the same infinite cycles by the same infinite boundaries, under the
identification of the objects at `j` and `f j`. -/
private noncomputable def reindexLimitPageIsoFromPage (j : κ')
    [(E.reindex d f hf hd).HasLimitPageAt j] [(E.fromPage (r₀' + d) hd).HasLimitPageAt (f j)] :
    (E.reindex d f hf hd).limitPage j ≅ (E.fromPage (r₀' + d) hd).limitPage (f j) :=
  ((E.reindex d f hf hd).limitPagePresentation j).isoOfEq
    ((reindexFirstPagePresentation d f hf hd E j).trans
      ((E.fromPage (r₀' + d) hd).limitPagePresentation (f j)))
    (reindexLimitPagePresentation_B d f hf hd E j)
    (reindexLimitPagePresentation_Z d f hf hd E j)

/-- `reindexLimitPageIsoFromPage` is natural in the spectral sequence. -/
private lemma limitPageMap_comp_reindexLimitPageIsoFromPage_hom {E E' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (j : κ') [(E.reindex d f hf hd).HasLimitPageAt j]
    [(E.fromPage (r₀' + d) hd).HasLimitPageAt (f j)] [(E'.reindex d f hf hd).HasLimitPageAt j]
    [(E'.fromPage (r₀' + d) hd).HasLimitPageAt (f j)] :
    (reindexMap d f hf hd φ).limitPageMap j ≫ (reindexLimitPageIsoFromPage d f hf hd E' j).hom =
      (reindexLimitPageIsoFromPage d f hf hd E j).hom ≫
        (φ.fromPage (r₀' + d) hd).limitPageMap (f j) := by
  -- On the rebased spectral sequences, `φ` maps the presentations of the limit pages through the
  -- identifications of the first pages to each other.
  have hmaps := ((SubquotientPresentation.mapsTo_refl
    (((reindexMap d f hf hd φ).hom r₀' le_rfl).f j)).mapIso
      (reindexMap_hom_f_comp_reindexPageXIso_hom d f hf hd φ r₀' (r₀' + d) le_rfl rfl j (f j)
        rfl)).trans
    (SubquotientPresentation.mapsTo_mapInduced ((E.fromPage (r₀' + d) hd).limitPagePresentation
      (f j)) ((E'.fromPage (r₀' + d) hd).limitPagePresentation (f j))
      ((φ.hom (r₀' + d) hd).f (f j))
      (by simpa [Hom.fromPage_hom] using (φ.fromPage (r₀' + d) hd).exists_infiniteCycles_le (f j))
      (by simpa [Hom.fromPage_hom] using
        (φ.fromPage (r₀' + d) hd).exists_infiniteBoundaries_le (f j)))
  -- The maps on limit pages are the maps induced on the presentations.
  have hR : ((E.reindex d f hf hd).limitPagePresentation j).MapsTo
      ((E'.reindex d f hf hd).limitPagePresentation j)
      (((reindexMap d f hf hd φ).hom r₀' le_rfl).f j) ((reindexMap d f hf hd φ).limitPageMap j) :=
    SubquotientPresentation.mapsTo_iff.2
      ⟨_, SubquotientPresentation.liftZ_arrow .., (π_limitPageMap ..).symm⟩
  have hF : ((E.fromPage (r₀' + d) hd).limitPagePresentation (f j)).MapsTo
      ((E'.fromPage (r₀' + d) hd).limitPagePresentation (f j))
      (((φ.fromPage (r₀' + d) hd).hom (r₀' + d) le_rfl).f (f j))
      ((φ.fromPage (r₀' + d) hd).limitPageMap (f j)) :=
    SubquotientPresentation.mapsTo_iff.2
      ⟨_, SubquotientPresentation.liftZ_arrow .., (π_limitPageMap ..).symm⟩
  rw [reindexLimitPageIsoFromPage, reindexLimitPageIsoFromPage, ← hR.mapInduced_eq,
    SubquotientPresentation.mapInduced_comp_isoOfEq_hom
      (hB := reindexLimitPagePresentation_B d f hf hd E j)
      (hZ := reindexLimitPagePresentation_Z d f hf hd E j),
    ← hF.mapInduced_eq]
  simp only [Hom.fromPage_hom]
  exact congrArg (_ ≫ ·) (hmaps.mapInduced_eq _ _)

/-- **The limit page of a reindexed spectral sequence.** The limit page of `E.reindex d f` at `j`
is the limit page of `E` at `f j`: once `E` is rebased to the page `r₀' + d`
(`CategoryTheory.SpectralSequence.limitPageIsoFromPage`), both are the quotient of the same infinite
cycles by the same infinite boundaries, under the identification of the objects at `j` and `f j`. -/
noncomputable def reindexLimitPageIso (j : κ') [(E.reindex d f hf hd).HasLimitPageAt j]
    [E.HasLimitPageAt (f j)] :
    (E.reindex d f hf hd).limitPage j ≅ E.limitPage (f j) :=
  haveI := (E.hasLimitPageAt_fromPage_iff (f j) (r₀' + d) hd).2 inferInstance
  reindexLimitPageIsoFromPage d f hf hd E j ≪≫ (E.limitPageIsoFromPage (f j) (r₀' + d) hd).symm

/-- The limit-page isomorphism `reindexLimitPageIso` is natural in the spectral sequence: it
identifies the map on limit pages induced by `reindexMap d f φ` at `j` with the map induced by `φ`
at `f j`. -/
@[reassoc]
theorem Hom.limitPageMap_comp_reindexLimitPageIso_hom {E E' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (j : κ') [(E.reindex d f hf hd).HasLimitPageAt j] [E.HasLimitPageAt (f j)]
    [(E'.reindex d f hf hd).HasLimitPageAt j] [E'.HasLimitPageAt (f j)] :
    (reindexMap d f hf hd φ).limitPageMap j ≫ (E'.reindexLimitPageIso d f hf hd j).hom =
      (E.reindexLimitPageIso d f hf hd j).hom ≫ φ.limitPageMap (f j) := by
  have := (E.hasLimitPageAt_fromPage_iff (f j) (r₀' + d) hd).2 inferInstance
  have := (E'.hasLimitPageAt_fromPage_iff (f j) (r₀' + d) hd).2 inferInstance
  have h := φ.limitPageMap_comp_limitPageIsoFromPage_hom (f j) (r₀' + d) hd
  rw [← Iso.eq_comp_inv] at h
  rw [reindexLimitPageIso, reindexLimitPageIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, reassoc_of% limitPageMap_comp_reindexLimitPageIsoFromPage_hom, h,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end LimitPage

/-! ### Convergence -/

variable {E} {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ} {A : BidegreeAssignment c r₀}

namespace WeakConvergence

/-- **Weak convergence of a reindexed spectral sequence.** If `E` converges weakly in the degrees
`I` to `H` with respect to the bidegree assignment `A`, then `E.reindex d f` converges weakly to
`H` with respect to the pulled-back assignment `A.comap d f`, through the isomorphisms
`reindexLimitPageIso` of the limit pages. -/
noncomputable def reindex (V : E.WeakConvergence A I H) :
    (E.reindex d f hf hd).WeakConvergence
      (A.comap d f f.injective (fun r i j ↦ (hf r i j).1) hd) I H where
  hasLimitPageAt j hj := (E.hasLimitPageAt_reindex_iff d f hf hd j).2 (V.hasLimitPageAt (f j) hj)
  comparison j hj :=
    letI := V.hasLimitPageAt (f j) hj
    letI := (E.hasLimitPageAt_reindex_iff d f hf hd j).2 this
    E.reindexLimitPageIso d f hf hd j ≪≫ V.comparison (f j) hj
  isZero_gr n hn s hs := V.isZero_gr n hn s fun ⟨pq, hpq, hpq'⟩ ↦
    hs ⟨f.symm pq, by simpa using hpq, by simpa using hpq'⟩

@[simp]
theorem reindex_comparison (V : E.WeakConvergence A I H) (j : κ')
    (hj : (A.comap d f f.injective (fun r i j ↦ (hf r i j).1) hd).deg j ∈ I) :
    letI := V.hasLimitPageAt (f j) hj
    letI := (E.hasLimitPageAt_reindex_iff d f hf hd j).2 this
    (V.reindex d f hf hd).comparison j hj =
      E.reindexLimitPageIso d f hf hd j ≪≫ V.comparison (f j) hj := (rfl)

/-- **The comparison of a reindexed spectral sequence is natural.** Let `φ : E ⟶ E'` be a morphism
of spectral sequences converging weakly through `V` and `V'`, and let `g` be a map of graded pieces
of the abutments at `f j` such that the comparisons of `V` and `V'` at `f j` carry the map of limit
pages induced by `φ` to `g`. Then the comparisons of the reindexed structures at `j` carry the map
of limit pages induced by `reindexMap d f φ` to the same `g`. -/
@[reassoc]
theorem limitPageMap_comp_reindex_comparison_hom {E E' : SpectralSequence C c r₀}
    (φ : E ⟶ E') {H' : ℤ → FilteredObject C ℤᵒᵖ} (V : E.WeakConvergence A I H)
    (V' : E'.WeakConvergence A I H') (j : κ') (hj : A.deg (f j) ∈ I)
    (g : (FilteredObject.gr (A.fil (f j))).obj (H (A.deg (f j))) ⟶
      (FilteredObject.gr (A.fil (f j))).obj (H' (A.deg (f j))))
    (h : letI := V.hasLimitPageAt (f j) hj
      letI := V'.hasLimitPageAt (f j) hj
      φ.limitPageMap (f j) ≫ (V'.comparison (f j) hj).hom = (V.comparison (f j) hj).hom ≫ g) :
    letI := V.hasLimitPageAt (f j) hj
    letI := V'.hasLimitPageAt (f j) hj
    (reindexMap d f hf hd φ).limitPageMap j ≫ ((V'.reindex d f hf hd).comparison j hj).hom =
      ((V.reindex d f hf hd).comparison j hj).hom ≫ g :=
  -- The comparison of `V.reindex` is `reindexLimitPageIso` followed by that of `V`
  -- (`WeakConvergence.reindex_comparison`, which holds by `rfl`), so the square is the naturality
  -- square of `reindexLimitPageIso` stacked on the one given by `h`. It is not obtained by
  -- rewriting: `hj` is a membership proof for the total degree of `A` at `f j`, which is that of
  -- `A.comap d f` at `j` only up to unfolding `comap`.
  letI := V.hasLimitPageAt (f j) hj
  letI := V'.hasLimitPageAt (f j) hj
  ((CommSq.mk (Hom.limitPageMap_comp_reindexLimitPageIso_hom d f hf hd φ j)).vert_comp
    (CommSq.mk h)).w

end WeakConvergence

/-- **Convergence of a reindexed spectral sequence**, with respect to the pulled-back bidegree
assignment and with the same abutment. -/
noncomputable def Convergence.reindex (V : E.Convergence A I H) :
    (E.reindex d f hf hd).Convergence
      (A.comap d f f.injective (fun r i j ↦ (hf r i j).1) hd) I H where
  toWeakConvergence := V.toWeakConvergence.reindex d f hf hd
  isExhaustive := V.isExhaustive
  isSeparated := V.isSeparated

/-- **Strong convergence of a reindexed spectral sequence**, with respect to the pulled-back
bidegree assignment and with the same abutment. -/
noncomputable def StrongConvergence.reindex (V : E.StrongConvergence A I H) :
    (E.reindex d f hf hd).StrongConvergence
      (A.comap d f f.injective (fun r i j ↦ (hf r i j).1) hd) I H where
  toConvergence := V.toConvergence.reindex d f hf hd
  isComplete := V.isComplete

end CategoryTheory.SpectralSequence
