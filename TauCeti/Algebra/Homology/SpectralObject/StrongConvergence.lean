/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.FilteredAbutment
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence

/-!
# Strong convergence from degreewise spectral-object bounds

The degreewise stabilization bounds identify the limit page with the associated graded
of the filtered abutment. The filtration is finite in each of the specified degrees.

This is the spectral-object form of Stacks Project, Tag 0BK5, Lemma 24.13.
-/

public section

open CategoryTheory Limits Set

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] {X : SpectralObject C EInt}

namespace HasConvergenceBounds

variable {n a b : ℤ}

/-- Convergence bounds give a limit page at every position of the bounded total degree. -/
theorem hasLimitPageAt (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) : (X.spectralSequence coreE₂Cohomological).HasLimitPageAt pq :=
  let r := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))
  SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq (le_max_left _ _)
    (h.stabilisesAt pq hn (r := r) (le_max_left _ _) (by dsimp [r]; omega)
      (by dsimp [r]; omega))

open ComposableArrows in
private theorem pageXIsoOfStabilises_hom (h : X.HasConvergenceBounds n a b)
    (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) {r : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) (s : ℤ) (hrs : r ≤ s) :
    ((X.spectralSequence coreE₂Cohomological).pageXIsoOfStabilises pq r hr
      (h.stabilisesAt pq hn hr ha hb) s hrs).hom =
      X.spectralSequencePageXToPageX r s hr hrs pq n hn
        (h.isZero_H_add_one _ (by omega)) (h.isZero_H_add_one _ (by omega)) := by
  let E := X.spectralSequence coreE₂Cohomological
  let hstab := h.stabilisesAt pq hn hr ha hb
  have hzero (t : ℤ) (hrt : r ≤ t) :
      IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE
        (bot_le : (⊥ : EInt) ≤ ((pq.2 - t + 2 : ℤ) : EInt))))) :=
    h.isZero_H_add_one _ (by omega)
  induction s, hrs using Int.leInduction with
  | base =>
    rw [SpectralSequence.pageXIsoOfStabilises_self, Iso.refl_hom,
      X.spectralSequencePageXToPageX_self]
  | succ t hrt ih =>
    have hstep :
        ((E.page t (hr.trans hrt)).XIsoHomologyOfDEqZero pq
          (hstab.dTo_eq_zero hrt) (hstab.dFrom_eq_zero hrt)).hom ≫
          (E.iso t (t + 1) pq rfl (hr.trans hrt)).hom =
        X.spectralSequencePageXToPageX t (t + 1) (hr.trans hrt) (by omega) pq n hn
          (hzero t hrt) (hzero (t + 1) (by omega)) := by
      let K := E.page t (hr.trans hrt)
      let e := K.iCyclesIso pq _ rfl (hstab.dFrom_eq_zero hrt)
      apply (cancel_epi e.hom).1
      rw [HomologicalComplex.XIsoHomologyOfDEqZero_hom, ← Category.assoc,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact (X.iCycles_spectralSequencePageXToPageX t (t + 1) rfl (hr.trans hrt)
        pq n hn (hzero t hrt) (hzero (t + 1) (by omega))).symm
    rw [E.pageXIsoOfStabilises_add_one pq r hr hstab t hrt, Iso.trans_hom, Iso.trans_hom, ih]
    erw [hstep, X.spectralSequencePageXToPageX_comp]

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
  let r := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))
  have hr : 2 ≤ r := le_max_left _ _
  have ha : pq.2 - a + 2 ≤ r := by dsimp [r]; omega
  have hb : b - pq.2 + 1 ≤ r := by dsimp [r]; omega
  haveI := h.isIso_spectralSequencePageXToEInfty r hr pq hn ha hb
  exact (X.spectralSequence coreE₂Cohomological).limitPageIsoPageX pq r hr
      (h.stabilisesAt pq hn hr ha hb) ≪≫
    asIso (X.spectralSequencePageXToEInfty r hr pq n hn (h.isZero_H_add_one _ (by omega))) ≪≫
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
  let t := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))
  have ht : 2 ≤ t := le_max_left _ _
  have hta : pq.2 - a + 2 ≤ t := by dsimp [t]; omega
  have htb : b - pq.2 + 1 ≤ t := by dsimp [t]; omega
  unfold limitPageIsoGr
  simp only [Iso.trans_hom, asIso_hom]
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫
    (eqToIso (congrArg (fun q ↦ X.EInfty q n) (by omega : pq.2 = n - pq.1))).hom ≫
      (X.EInftyIsoGr n pq.1).hom)
    ((h.limitPageIsoGrHom_le pq hn ht hta htb (le_max_left t r)).trans
      (h.limitPageIsoGrHom_le pq hn hr ha hb (le_max_right t r)).symm)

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

end CategoryTheory.Abelian.SpectralObject
