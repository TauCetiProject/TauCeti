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

/-- The page objects and both differentials at a position stabilize after the degreewise bound. -/
theorem stabilisesAt (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) {r : ℤ} (hr : 2 ≤ r)
    (ha : pq.2 - a + 2 ≤ r) (hb : b - pq.2 + 1 ≤ r) :
    (X.spectralSequence coreE₂Cohomological).StabilisesAt pq r hr := by
  rw [SpectralSequence.stabilisesAt_iff_forall_d_eq_zero _ pq r hr]
  intro s hs pq'
  exact ⟨h.page_d_eq_zero s (hr.trans hs) pq hn (ha.trans hs) (hb.trans hs) (.inl rfl),
    h.page_d_eq_zero s (hr.trans hs) pq hn (ha.trans hs) (hb.trans hs) (.inr rfl)⟩

/-- Convergence bounds give a limit page at every position of the bounded total degree. -/
theorem hasLimitPageAt (h : X.HasConvergenceBounds n a b) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) : (X.spectralSequence coreE₂Cohomological).HasLimitPageAt pq :=
  let r := max 2 (max (pq.2 - a + 2) (b - pq.2 + 1))
  SpectralSequence.hasLimitPageAt_of_stabilisesAt _ pq (le_max_left _ _)
    (h.stabilisesAt pq hn (r := r) (le_max_left _ _) (by dsimp [r]; omega)
      (by dsimp [r]; omega))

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

end HasConvergenceBounds

/-- Degreewise convergence bounds give strong convergence of the native cohomological
spectral sequence to the filtered abutment, in the degrees where the bounds hold. -/
noncomputable def strongConvergenceOfHasConvergenceBounds (X : SpectralObject C EInt)
    (I : Set ℤ) (h : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    (X.spectralSequence coreE₂Cohomological).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) I X.filteredAbutment := by
  classical
  choose a b hab using h
  let V : (X.spectralSequence coreE₂Cohomological).WeakConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) I X.filteredAbutment :=
    { hasLimitPageAt := fun pq hpq ↦ (hab _ hpq).hasLimitPageAt pq rfl
      comparison := fun pq hpq ↦ (hab _ hpq).limitPageIsoGr pq rfl
      isZero_gr := fun n _ p hn ↦ (hn ⟨(p, n - p), rfl, by simp⟩).elim }
  exact V.toStrongConvergence fun n hn ↦ (hab n hn).isFinite_filteredAbutment

end CategoryTheory.Abelian.SpectralObject
