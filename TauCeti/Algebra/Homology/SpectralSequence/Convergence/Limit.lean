/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.Limit.Artinian
public import TauCeti.Algebra.Homology.SpectralSequence.Limit.LimitPage
public import TauCeti.CategoryTheory.Filtration.Limit
import TauCeti.CategoryTheory.Abelian.SerreClass.Artinian
import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Limits of towers of strongly convergent spectral sequences

Let `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` be a tower of strongly convergent spectral sequences in a replete abelian
category with countable products, such as modules over a ring. Limits of towers are not exact, so
neither the limit of the spectral sequences nor its convergence is automatic. This file proves that
the limit converges strongly to the limits of the filtered abutments when the first pages have
Artinian entries, such as finite groups, and convergence is uniform along the tower: from some page
on, the same for all terms, no differential enters a given position, and some step of the abutments
in a given degree, the same for all terms, is everything.

Both uniformity conditions hold when the first pages vanish in filtration degrees at most
`α (deg pq)`, for a function `α` that does not depend on the term
(`TauCeti.WeaklyConvergingSpectralSequence.IsUniformArtinianTower.of_boundedAbove`). An Adams
spectral sequence vanishes in negative filtration degrees, so for a tower of bounded below spectra
of finite type over `𝔽_p` only the finiteness of the second pages and completeness remain. This is
the algebraic part of the construction of the inverse limit of Adams spectral sequences by
Lunøe-Nielsen and Rognes.

The proof has two parts. The limit page at `pq` of the limit is the limit of the limit pages, since
no differential enters `pq` from a uniform page on. The graded pieces of the limit of the abutments
are the limits of the graded pieces, and the limit filtration is complete, since the graded pieces
of the terms are Artinian and so have `lim¹ = 0`.

## Main definitions

* `TauCeti.WeaklyConvergingSpectralSequence.IsUniformArtinianTower`: the conditions on the tower.
* `TauCeti.WeaklyConvergingSpectralSequence.IsUniformArtinianTower.strongConvergence`: the limit of
  the spectral sequences converges strongly to the limits of the filtered abutments.

## Main results

* `TauCeti.WeaklyConvergingSpectralSequence.IsUniformArtinianTower.of_boundedAbove`: a criterion in
  terms of a common bound on the filtration degrees.
* `TauCeti.WeaklyConvergingSpectralSequence.IsUniformArtinianTower.limitPageMap_comparison_hom`:
  the projections from the limit to the terms are compatible with the comparison isomorphisms.

The limits exist by `CategoryTheory.SpectralSequence.hasLimit_of_isArtinianObject` and
`CategoryTheory.FilteredObject.hasLimit`.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Math. 17
  (2012), 861–909, Proposition 2.2.
* J. M. Boardman, *Conditionally convergent spectral sequences*, Contemp. Math. 239 (1999), 49–84.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.WeaklyConvergingSpectralSequence

variable {C : Type*} [Category* C] [Abelian C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} {A : BidegreeAssignment c r₀} {I : Set ℤ}

section Diagram

variable {J : Type*} [Category* J] (X : J ⥤ WeaklyConvergingSpectralSequence C A I) (pq : κ)
  (hpq : A.deg pq ∈ I) [∀ j, ((X ⋙ forgetSpectralSequence C A I).obj j).HasLimitPageAt pq]

/-- The comparison isomorphisms of a diagram of weakly converging spectral sequences identify the
diagram of limit pages at `pq` with the diagram of graded pieces of the abutments. -/
def comparisonNatIso :
    SpectralSequence.limitPageDiagram (X ⋙ forgetSpectralSequence C A I) pq ≅
      (X ⋙ abutmentFunctor C A I (A.deg pq)) ⋙ FilteredObject.gr (A.fil pq) :=
  NatIso.ofComponents (fun j ↦ (X.obj j).V.comparison pq hpq) fun f ↦ (X.map f).comm pq hpq

end Diagram

/-- A tower of weakly converging spectral sequences in degrees `I` is a *uniform Artinian tower* if
its first pages have Artinian entries, the abutments in degrees `I` are complete, and both the
vanishing of the entering differentials and the exhaustion of the abutments are uniform along the
tower. Its terms are then strongly convergent. -/
structure IsUniformArtinianTower (X : ℕᵒᵖ ⥤ WeaklyConvergingSpectralSequence C A I) : Prop where
  /-- The entries of the first pages are Artinian. -/
  isArtinianObject (k : ℕ) (pq : κ) : IsArtinianObject (((X.obj (op k)).E.page r₀ le_rfl).X pq)
  /-- At every position in the degrees `I`, no differential of any term enters from a common page
  on. -/
  exists_dTo_eq_zero (pq : κ) (hpq : A.deg pq ∈ I) : ∃ (r₁ : ℤ) (hr₁ : r₀ ≤ r₁),
    ∀ (k : ℕ) (r : ℤ) (hr : r₁ ≤ r), ((X.obj (op k)).E.page r (hr₁.trans hr)).dTo pq = 0
  /-- In every degree of `I`, a common step of the abutments is everything. -/
  exists_step_eq_top (n : ℤ) (hn : n ∈ I) : ∃ a : ℤ, ∀ k : ℕ, ((X.obj (op k)).H n).step (op a) = ⊤
  /-- The abutments in the degrees `I` are complete. -/
  isComplete (n : ℤ) (hn : n ∈ I) (k : ℕ) : ((X.obj (op k)).H n).IsComplete

namespace IsUniformArtinianTower

/-- **Towers that are uniformly bounded above.** A tower of weakly converging spectral sequences
with Artinian first pages and complete exhaustive abutments is a uniform Artinian tower if the first
pages of all its terms vanish at the positions `pq` with `fil pq ≤ α (deg pq)`. For Adams spectral
sequences `α` is the constant `-1`. -/
theorem of_boundedAbove {X : ℕᵒᵖ ⥤ WeaklyConvergingSpectralSequence C A I} (α : ℤ → ℤ)
    (hα : ∀ (k : ℕ) (pq : κ), A.fil pq ≤ α (A.deg pq) →
      IsZero (((X.obj (op k)).E.page r₀ le_rfl).X pq))
    (hE : ∀ (k : ℕ) (pq : κ), IsArtinianObject (((X.obj (op k)).E.page r₀ le_rfl).X pq))
    (hex : ∀ n ∈ I, ∀ k : ℕ, ((X.obj (op k)).H n).IsExhaustive)
    (hcompl : ∀ n ∈ I, ∀ k : ℕ, ((X.obj (op k)).H n).IsComplete) :
    IsUniformArtinianTower X where
  isArtinianObject := hE
  exists_dTo_eq_zero pq _ := ⟨max r₀ (A.fil pq - α (A.deg pq - 1) + A.e), le_max_left _ _,
    fun k r hr ↦ (X.obj (op k)).E.page_dTo_eq_zero_of_boundedAbove A α (hα k) pq r _
      ((le_max_right _ _).trans hr)⟩
  exists_step_eq_top n hn := ⟨α n + 1, fun k ↦
    (hex n hn k).step_eq_top_of_forall_isZero_gr fun p hp ↦
      (X.obj (op k)).V.isZero_gr_of_isZero_page hn le_rfl fun pq hfil hdeg ↦
        hα k pq (by rw [hfil, hdeg]; lia)⟩
  isComplete := hcompl

variable [HasCountableProducts C] [IsReplete C]
  {X : ℕᵒᵖ ⥤ WeaklyConvergingSpectralSequence C A I} (hX : IsUniformArtinianTower X)

include hX

/-- The graded pieces of the abutments have `lim¹ = 0`. -/
theorem isZero_towerLimOne_gr {n : ℤ} (hn : n ∈ I) (p : ℤ) :
    IsZero ((X ⋙ abutmentFunctor C A I n) ⋙ FilteredObject.gr p).towerLimOne :=
  (Functor.isMittagLefflerTower_of_isArtinianObject fun k ↦
    (CategoryTheory.isArtinianObject.is_iff _).2 <|
      (X.obj (op k)).V.prop_gr_of_prop_page CategoryTheory.isArtinianObject hn le_rfl fun pq _ _ ↦
        (CategoryTheory.isArtinianObject.is_iff _).1 (hX.isArtinianObject k pq)).isZero_towerLimOne

/-- The pages of the limit of the spectral sequences are the limits of the pages. -/
def isLimitMapConePageFunctor {s : Cone (X ⋙ forgetSpectralSequence C A I)} (hs : IsLimit s)
    (r : ℤ) (hr : r₀ ≤ r) : IsLimit ((SpectralSequence.pageFunctor C c r₀ r hr).mapCone s) :=
  have := SpectralSequence.preservesLimit_pageFunctor_of_isArtinianObject
    (X ⋙ forgetSpectralSequence C A I) hX.isArtinianObject r hr
  isLimitOfPreserves _ hs

/-- The limit of the spectral sequences is coregular at the positions in degrees `I`. -/
theorem isCoregularAt {s : Cone (X ⋙ forgetSpectralSequence C A I)} (hs : IsLimit s) {pq : κ}
    (hpq : A.deg pq ∈ I) : s.pt.IsCoregularAt pq := by
  have := Functor.hasLimitsOfShape_nat_op C
  obtain ⟨r₁, hr₁, h⟩ := hX.exists_dTo_eq_zero pq hpq
  exact (s.pt.isCoregularAt_iff pq).2 ⟨r₁, hr₁, fun r hr ↦
    SpectralSequence.dTo_eq_zero_of_isLimit pq (hr₁.trans hr)
      (hX.isLimitMapConePageFunctor hs r _) fun k ↦ h k.unop r hr⟩

section Abutment

variable {n : ℤ} (hn : n ∈ I) {t : Cone (X ⋙ abutmentFunctor C A I n)} (ht : IsLimit t)

include hn ht

/-- The quotients of the limit of the abutments are the limits of the quotients. -/
def isLimitMapConeQuotient (p : ℤᵒᵖ) :
    IsLimit ((FilteredObject.quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj p).mapCone t) :=
  have := Functor.hasLimitsOfShape_nat_op C
  FilteredObject.isLimitMapConeQuotient (isLimitOfPreserves _ ht)
    (fun _ ↦ isLimitOfPreserves _ ht) (fun k ↦ hX.isComplete n hn k.unop)
    (hX.isZero_towerLimOne_gr hn) p

/-- The graded pieces of the limit of the abutments are the limits of the graded pieces. -/
def isLimitMapConeGr (p : ℤ) : IsLimit ((FilteredObject.gr p).mapCone t) :=
  FilteredObject.isLimitMapConeGr p (hX.isLimitMapConeQuotient hn ht _)
    (hX.isLimitMapConeQuotient hn ht _)

/-- The limit of the filtered abutments is complete. -/
theorem isComplete_pt : t.pt.IsComplete :=
  have := Functor.hasLimitsOfShape_nat_op C
  FilteredObject.isComplete_of_isLimit (isLimitOfPreserves _ ht)
    (hX.isLimitMapConeQuotient hn ht) fun k ↦ hX.isComplete n hn k.unop

omit [IsReplete C] in
/-- The limit of the filtered abutments is exhaustive. -/
theorem isExhaustive_pt : t.pt.IsExhaustive := by
  have := Functor.hasLimitsOfShape_nat_op C
  obtain ⟨a, ha⟩ := hX.exists_step_eq_top n hn
  exact FilteredObject.isExhaustive_of_step_eq_top _ (FilteredObject.step_eq_top_of_isLimit
    (isLimitOfPreserves _ ht) (isLimitOfPreserves _ ht) fun k ↦ ha k.unop)

end Abutment

section Convergence

variable {s : Cone (X ⋙ forgetSpectralSequence C A I)} (hs : IsLimit s)
  {t : ∀ n, Cone (X ⋙ abutmentFunctor C A I n)} (ht : ∀ n, IsLimit (t n))

/-- The limit page of the limit is the limit of the limit pages. -/
def isLimitLimitPageCone (pq : κ) (hpq : A.deg pq ∈ I)
    [∀ k, ((X ⋙ forgetSpectralSequence C A I).obj k).HasLimitPageAt pq]
    [s.pt.HasLimitPageAt pq] : IsLimit (SpectralSequence.limitPageCone s pq) :=
  have := Functor.hasLimitsOfShape_nat_op C
  have h := hX.exists_dTo_eq_zero pq hpq
  SpectralSequence.isLimitLimitPageCone pq (hX.isLimitMapConePageFunctor hs) h.choose
    h.choose_spec.choose fun k r hr ↦ h.choose_spec.choose_spec k.unop r hr

/-- **The limit of a tower of strongly convergent spectral sequences is strongly convergent** to the
limits of the filtered abutments. -/
def strongConvergence : s.pt.StrongConvergence A I fun n ↦ (t n).pt where
  hasLimitPageAt pq hpq :=
    s.pt.hasLimitPageAt_of_hasCountableProducts_of_isCoregularAt pq (hX.isCoregularAt hs hpq)
  comparison pq hpq :=
    have := s.pt.hasLimitPageAt_of_hasCountableProducts_of_isCoregularAt pq
      (hX.isCoregularAt hs hpq)
    have (k : ℕᵒᵖ) : ((X ⋙ forgetSpectralSequence C A I).obj k).HasLimitPageAt pq :=
      (X.obj k).V.hasLimitPageAt pq hpq
    (hX.isLimitLimitPageCone hs pq hpq).conePointsIsoOfNatIso
      (hX.isLimitMapConeGr hpq (ht _) (A.fil pq)) (comparisonNatIso X pq hpq)
  isZero_gr n hn p hp := (hX.isLimitMapConeGr hn (ht n) p).isZero_pt <|
    Functor.isZero _ fun k ↦ (X.obj k).V.isZero_gr n hn p hp
  isExhaustive n hn := hX.isExhaustive_pt hn (ht n)
  isSeparated n hn := (hX.isComplete_pt hn (ht n)).isSeparated
  isComplete n hn := hX.isComplete_pt hn (ht n)

/-- The comparison isomorphisms of the limit are compatible with those of the terms, through the
projections. -/
theorem limitPageMap_comparison_hom (k : ℕᵒᵖ) (pq : κ) (hpq : A.deg pq ∈ I) :
    let := (hX.strongConvergence hs ht).hasLimitPageAt pq hpq
    let := (X.obj k).V.hasLimitPageAt pq hpq
    SpectralSequence.Hom.limitPageMap (E := s.pt) (E' := (X.obj k).E) (s.π.app k) pq ≫
        ((X.obj k).V.comparison pq hpq).hom =
      ((hX.strongConvergence hs ht).comparison pq hpq).hom ≫
        (FilteredObject.gr (A.fil pq)).map ((t (A.deg pq)).π.app k) := by
  have := (hX.strongConvergence hs ht).hasLimitPageAt pq hpq
  have (k : ℕᵒᵖ) : ((X ⋙ forgetSpectralSequence C A I).obj k).HasLimitPageAt pq :=
    (X.obj k).V.hasLimitPageAt pq hpq
  exact ((hX.isLimitLimitPageCone hs pq hpq).conePointsIsoOfNatIso_hom_comp
    (hX.isLimitMapConeGr hpq (ht _) (A.fil pq)) (comparisonNatIso X pq hpq) k).symm

end Convergence

end IsUniformArtinianTower

end TauCeti.WeaklyConvergingSpectralSequence
