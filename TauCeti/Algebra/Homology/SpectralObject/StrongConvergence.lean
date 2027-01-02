/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.FilteredAbutment
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence

/-!
# Strong convergence from degreewise spectral-object bounds

The degreewise stabilization bounds identify the limit page with the associated graded
of the filtered abutment, naturally in morphisms of spectral objects. The filtration is
finite in each of the specified degrees. So a Serre property of the objects of total degree `n` of
any page passes to the abutment in degree `n`
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.prop_abutment_of_prop_page`).

This is the spectral-object form of Stacks Project, Tag 0BK5, Lemma 24.13.
-/

public section

open CategoryTheory Limits Set

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] {X Y : SpectralObject C EInt}

namespace HasConvergenceBounds

variable {n a b : ℤ}

/-- A page `r ≥ 2` satisfying the inequalities `q - a + 2 ≤ r` and `b - q + 1 ≤ r` under which
convergence bounds `a, b` control the position `pq = (p, q)`. -/
private def boundsPage (a b : ℤ) (pq : ℤ × ℤ) : ℤ := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))

private theorem two_le_boundsPage (a b : ℤ) (pq : ℤ × ℤ) : 2 ≤ boundsPage a b pq :=
  le_max_left _ _

private theorem sub_add_two_le_boundsPage (a b : ℤ) (pq : ℤ × ℤ) :
    pq.2 - a + 2 ≤ boundsPage a b pq := by
  unfold boundsPage; omega

private theorem sub_add_one_le_boundsPage (a b : ℤ) (pq : ℤ × ℤ) :
    b - pq.2 + 1 ≤ boundsPage a b pq := by
  unfold boundsPage; omega

/-- Convergence bounds give a limit page at every position of the bounded total degree. -/
theorem hasLimitPageAt (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) : (X.spectralSequence coreE₂Cohomological).HasLimitPageAt pq :=
  SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq (two_le_boundsPage a b pq)
    (h.stabilisesAt pq hn (two_le_boundsPage a b pq) (sub_add_two_le_boundsPage a b pq)
      (sub_add_one_le_boundsPage a b pq))

open ComposableArrows in
private theorem limitPageIsoGrHom_le (h : X.HasConvergenceBounds n a b)
    (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) {r s : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) (hrs : r ≤ s) :
    let := h.hasLimitPageAt pq hn
    let E := X.spectralSequence coreE₂Cohomological
    (E.limitPageIsoPageX pq r hr (h.stabilisesAt pq hn hr ha hb)).hom ≫
        X.spectralSequencePageXToEInfty r hr pq n hn (h.isZero_H_add_one _ (by omega)) =
      (E.limitPageIsoPageX pq s (hr.trans hrs)
        (h.stabilisesAt pq hn (hr.trans hrs) (ha.trans hrs) (hb.trans hrs))).hom ≫
        X.spectralSequencePageXToEInfty s (hr.trans hrs) pq n hn
          (h.isZero_H_add_one _ (by omega)) := by
  intro _ E
  have htrans := congrArg Iso.hom
    (E.limitPageIsoPageX_trans_pageXIsoOfStabilises pq hr
      (h.stabilisesAt pq hn hr ha hb) hrs)
  rw [← htrans, Iso.trans_hom, Category.assoc, h.pageXIsoOfStabilises_hom pq hn hr ha hb s hrs,
    X.spectralSequencePageXToPageX_spectralSequencePageXToEInfty]

/-- The limit page in the bounded total degree is the associated graded of the abutment. -/
noncomputable def limitPageIsoGr (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    letI := h.hasLimitPageAt pq hn
    (X.spectralSequence coreE₂Cohomological).limitPage pq ≅
      (FilteredObject.gr pq.1).obj (X.filteredAbutment n) := by
  letI := h.hasLimitPageAt pq hn
  have hr := two_le_boundsPage a b pq
  have ha := sub_add_two_le_boundsPage a b pq
  have hb := sub_add_one_le_boundsPage a b pq
  haveI := h.isIso_spectralSequencePageXToEInfty _ hr pq hn ha hb
  exact (X.spectralSequence coreE₂Cohomological).limitPageIsoPageX pq _ hr
      (h.stabilisesAt pq hn hr ha hb) ≪≫
    asIso (X.spectralSequencePageXToEInfty _ hr pq n hn (h.isZero_H_add_one _ (by omega))) ≪≫
    eqToIso (congrArg (fun q ↦ X.EInfty q n) (by omega : pq.2 = n - pq.1)) ≪≫
    X.EInftyIsoGr n pq.1

/-- Any page satisfying the bounds computes the comparison with the graded abutment. -/
theorem limitPageIsoGr_hom (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) {r : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) :
    let := h.hasLimitPageAt pq hn
    (h.limitPageIsoGr pq hn).hom =
      ((X.spectralSequence coreE₂Cohomological).limitPageIsoPageX pq r hr
        (h.stabilisesAt pq hn hr ha hb)).hom ≫
      X.spectralSequencePageXToEInfty r hr pq n hn (h.isZero_H_add_one _ (by omega)) ≫
      (eqToIso (congrArg (fun q ↦ X.EInfty q n) (by omega : pq.2 = n - pq.1))).hom ≫
      (X.EInftyIsoGr n pq.1).hom := by
  intro _
  have ht := two_le_boundsPage a b pq
  have hta := sub_add_two_le_boundsPage a b pq
  have htb := sub_add_one_le_boundsPage a b pq
  unfold limitPageIsoGr
  simp only [Iso.trans_hom, asIso_hom]
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫
    (eqToIso (congrArg (fun q ↦ X.EInfty q n) (by omega : pq.2 = n - pq.1))).hom ≫
      (X.EInftyIsoGr n pq.1).hom)
    ((h.limitPageIsoGrHom_le pq hn ht hta htb (le_max_left (boundsPage a b pq) r)).trans
      (h.limitPageIsoGrHom_le pq hn hr ha hb (le_max_right (boundsPage a b pq) r)).symm)

/-- The comparison with the graded abutment is independent of the convergence bounds. -/
theorem limitPageIsoGr_eq {a' b' : ℤ} (h : X.HasConvergenceBounds n a b)
    (h' : X.HasConvergenceBounds n a' b') (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) :
    let := h.hasLimitPageAt pq hn
    h.limitPageIsoGr pq hn = h'.limitPageIsoGr pq hn := by
  intro _
  let r := max 2 (max (max (pq.2 - a + 2) (b - pq.2 + 1))
    (max (pq.2 - a' + 2) (b' - pq.2 + 1)))
  apply Iso.ext
  rw [h.limitPageIsoGr_hom pq hn (r := r) (by dsimp [r]; omega)
      (by dsimp [r]; omega) (by dsimp [r]; omega),
    h'.limitPageIsoGr_hom pq hn (r := r) (by dsimp [r]; omega)
      (by dsimp [r]; omega) (by dsimp [r]; omega)]

/-- Let `E'` be a spectral sequence starting on page `2` which stabilises at `pq'` from page `s`,
where its object is that of `X.spectralSequence coreE₂Cohomological` at `pq`. If `X` has
convergence bounds `a, b` in the total degree `n` of `pq` and `s` is late enough for them, then the
limit page of `E'` at `pq'` is the graded piece of the abutment at the filtration degree of `pq`. -/
noncomputable def limitPageIsoGrOfPageXIso {κ : Type*}
    {c : ℤ → ComplexShape κ} {E' : SpectralSequence C c 2}
    (h : X.HasConvergenceBounds n a b) (pq' : κ) (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) {s : ℤ}
    (hs : 2 ≤ s) (ha : pq.2 - a + 2 ≤ s) (hb : b - pq.2 + 1 ≤ s) (h' : E'.StabilisesAt pq' s hs)
    (e : (E'.page s hs).X pq' ≅ ((X.spectralSequence coreE₂Cohomological).page s hs).X pq) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq' hs h'
    E'.limitPage pq' ≅ (FilteredObject.gr pq.1).obj (X.filteredAbutment n) :=
  letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq' hs h'
  letI := h.hasLimitPageAt pq hn
  E'.limitPageIsoPageX pq' s hs h' ≪≫ e ≪≫
    ((X.spectralSequence coreE₂Cohomological).limitPageIsoPageX pq s hs
      (h.stabilisesAt pq hn hs ha hb)).symm ≪≫ h.limitPageIsoGr pq hn

/-- `limitPageIsoGrOfPageXIso` is the identification of the limit page of `E'` with its page `s`,
followed by `e` and the canonical map from page `s` to `X.EInfty`, identified with the graded
piece of the abutment. -/
theorem limitPageIsoGrOfPageXIso_hom {κ : Type*}
    {c : ℤ → ComplexShape κ} {E' : SpectralSequence C c 2}
    (h : X.HasConvergenceBounds n a b) (pq' : κ) (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) {s : ℤ}
    (hs : 2 ≤ s) (ha : pq.2 - a + 2 ≤ s) (hb : b - pq.2 + 1 ≤ s) (h' : E'.StabilisesAt pq' s hs)
    (e : (E'.page s hs).X pq' ≅ ((X.spectralSequence coreE₂Cohomological).page s hs).X pq) :
    letI := SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq' hs h'
    (h.limitPageIsoGrOfPageXIso pq' pq hn hs ha hb h' e).hom =
      (E'.limitPageIsoPageX pq' s hs h').hom ≫ e.hom ≫
        X.spectralSequencePageXToEInfty s hs pq n hn (h.isZero_H_add_one _ (by omega)) ≫
        eqToHom (congrArg (fun q ↦ X.EInfty q n) (by omega : pq.2 = n - pq.1)) ≫
        (X.EInftyIsoGr n pq.1).hom := by
  have := h.hasLimitPageAt pq hn
  simp [limitPageIsoGrOfPageXIso, h.limitPageIsoGr_hom pq hn hs ha hb]

/-- The comparison isomorphisms `E_∞ ≅ gr` of the convergence structures of spectral objects with
convergence bounds are natural in morphisms of spectral objects. -/
@[reassoc]
theorem limitPageMap_comp_limitPageIsoGr_hom (φ : X ⟶ Y)
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    let := hX.hasLimitPageAt pq hn
    let := hY.hasLimitPageAt pq hn
    (spectralSequenceMap coreE₂Cohomological φ).limitPageMap pq ≫
        (hY.limitPageIsoGr pq hn).hom =
      (hX.limitPageIsoGr pq hn).hom ≫
        (FilteredObject.gr pq.1).map ((filteredAbutmentFunctor n).map φ) := by
  intro _ _
  have hr := two_le_boundsPage a b pq
  have ha := sub_add_two_le_boundsPage a b pq
  have hb := sub_add_one_le_boundsPage a b pq
  rw [hX.limitPageIsoGr_hom pq hn hr ha hb, hY.limitPageIsoGr_hom pq hn hr ha hb,
    SpectralSequence.Hom.limitPageMap_comp_limitPageIsoPageX_hom_assoc _ pq _ hr
      (hX.stabilisesAt pq hn hr ha hb) (hY.stabilisesAt pq hn hr ha hb)]
  simp only [Category.assoc, spectralSequenceMap_hom, spectralSequencePageMap_f,
    eqToIso.hom]
  rw [spectralSequencePageXToEInfty_naturality_assoc φ _ hr pq n hn
      (hX.isZero_H_add_one _ (by omega)) (hY.isZero_H_add_one _ (by omega)),
    eqToHom_naturality_assoc (fun q ↦ EInftyMap φ q n) (show pq.2 = n - pq.1 by omega),
    EInftyIsoGr_hom_naturality]

end HasConvergenceBounds

/-- Degreewise convergence bounds give strong convergence of the native cohomological
spectral sequence to the filtered abutment, in the degrees where the bounds hold. -/
noncomputable def strongConvergenceOfHasConvergenceBounds (X : SpectralObject C EInt)
    (I : Set ℤ) (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    (X.spectralSequence coreE₂Cohomological).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) I X.filteredAbutment := by
  classical
  let hab (n : ℤ) (hn : n ∈ I) := (h n hn).choose_spec.choose_spec
  let V : (X.spectralSequence coreE₂Cohomological).WeakConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) I X.filteredAbutment :=
    { hasLimitPageAt := fun pq hpq ↦ (hab _ hpq).hasLimitPageAt pq rfl
      comparison := fun pq hpq ↦ (hab _ hpq).limitPageIsoGr pq rfl
      isZero_gr := fun n _ p hn ↦ (hn ⟨(p, n - p), rfl, by simp⟩).elim }
  exact V.toStrongConvergence fun n hn ↦ (hab n hn).isFinite_filteredAbutment

/-- The strong convergence comparison can be computed from any bounds in the given degree. -/
theorem strongConvergenceOfHasConvergenceBounds_comparison (X : SpectralObject C EInt)
    (I : Set ℤ) (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b)
    (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ∈ I) {a b : ℤ}
    (hab : X.HasConvergenceBounds (pq.1 + pq.2) a b) :
    (strongConvergenceOfHasConvergenceBounds X I h).comparison pq hpq =
      hab.limitPageIsoGr pq rfl := by
  classical
  unfold strongConvergenceOfHasConvergenceBounds
  rw [SpectralSequence.WeakConvergence.toWeakConvergence_toStrongConvergence]
  exact HasConvergenceBounds.limitPageIsoGr_eq (h _ hpq).choose_spec.choose_spec hab pq rfl

/-- **A Serre property passes from a page to the abutment under convergence bounds.** If `X` has
convergence bounds in degree `n` and every object of total degree `n` of some page `r ≥ 2` of its
spectral sequence satisfies a Serre property `P` (for instance, is zero), then so does the abutment
of `X` in degree `n`. Nothing is asked of the other degrees. -/
theorem HasConvergenceBounds.prop_abutment_of_prop_page {n a b : ℤ}
    (h : X.HasConvergenceBounds n a b) (P : ObjectProperty C) [P.IsSerreClass] (r : ℤ) (hr : 2 ≤ r)
    (hn : ∀ p q, p + q = n → P (((X.spectralSequence coreE₂Cohomological).page r hr).X (p, q))) :
    P (X.abutment n) := by
  let V := (X.strongConvergenceOfHasConvergenceBounds {n}
    (by rintro _ rfl; exact ⟨_, _, h⟩)).toWeakConvergence
  refine V.prop_abutment_of_finite rfl h.isFinite_filteredAbutment P fun pq hpq ↦ ?_
  let := V.hasLimitPageAt pq hpq
  exact (X.spectralSequence coreE₂Cohomological).prop_limitPage_of_prop_page_X pq P hr
    (hn pq.1 pq.2 hpq)

end CategoryTheory.Abelian.SpectralObject
