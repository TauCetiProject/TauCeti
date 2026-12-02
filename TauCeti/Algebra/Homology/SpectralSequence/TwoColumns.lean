/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Spectral sequences with two columns

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the columns `p = 0` and `p = 1`. A differential of the page `r ≥ 2` changes the column by
`r`, so one of its ends lies outside the two columns, and every differential from the page `2` on
vanishes (`CategoryTheory.SpectralSequence.page_d_eq_zero_of_twoColumns`); the objects in the two
columns stabilise from the page `2`
(`CategoryTheory.SpectralSequence.stabilisesAt_two_of_twoColumns`).

If `E` converges in degree `n` to a filtered object `H n`, with the cohomological bidegree
assignment, the graded pieces `gr^p H^n` vanish for `p ∉ {0, 1}`, so the filtration is
`H^n = F^0 ⊇ F^1 ⊇ F^2 = 0`. The short exact sequence `0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 ⟶ 0`
(`CategoryTheory.FilteredObject.shortExact_stepShortComplex`) then reads
`0 ⟶ E_2^{1,n-1} ⟶ H^n ⟶ E_2^{0,n} ⟶ 0`, through
`CategoryTheory.SpectralSequence.Convergence.twoColumnsIsoX₁` and
`CategoryTheory.SpectralSequence.Convergence.twoColumnsIsoX₃`.

## Main declarations

* `CategoryTheory.SpectralSequence.page_d_eq_zero_of_twoColumns`: the differentials from the page
  `2` on vanish.
* `CategoryTheory.SpectralSequence.Convergence.step_zero_eq_top_of_twoColumns`,
  `CategoryTheory.SpectralSequence.Convergence.step_two_eq_bot_of_twoColumns`: the abutment
  filtration is `H^n = F^0 ⊇ F^1 ⊇ F^2 = 0`.
* `CategoryTheory.SpectralSequence.Convergence.twoColumnsIsoX₁`,
  `CategoryTheory.SpectralSequence.Convergence.twoColumnsIsoX₃`: the identifications
  `F^1 H^n ≅ E_2^{1,n-1}` and `H^n / F^1 H^n ≅ E_2^{0,n}`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]
  {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}

/-- In a two-column spectral sequence, the positions joined by a differential of a page `r ≥ 2` to
a position in the columns `0` and `1` lie outside these columns. -/
lemma isZero_page_two_X_of_rel_of_twoColumns
    (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ 0 → pq.1 ≠ 1 → IsZero ((E.page 2).X pq)) {pq : ℤ × ℤ}
    (hpq : pq.1 = 0 ∨ pq.1 = 1) (s : ℤ) (hs : 2 ≤ s) (pq' : ℤ × ℤ)
    (h : (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq' pq) :
    IsZero ((E.page 2).X pq') := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨p', q'⟩ := pq'
  have hp' : p' = p + s ∨ p = p' + s := by
    rcases h with h | h
    · exact Or.inl (by simpa using (congrArg _root_.Prod.fst h).symm)
    · exact Or.inr (by simpa using (congrArg _root_.Prod.fst h).symm)
  apply hE <;> simp only at hpq ⊢ <;> lia

/-- In a two-column spectral sequence, the objects in the columns `0` and `1` stabilise from the
page `2`. -/
lemma stabilisesAt_two_of_twoColumns
    (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ 0 → pq.1 ≠ 1 → IsZero ((E.page 2).X pq)) {pq : ℤ × ℤ}
    (hpq : pq.1 = 0 ∨ pq.1 = 1) : E.StabilisesAt pq 2 le_rfl :=
  E.stabilisesAt_of_forall_isZero le_rfl fun s hs pq' h ↦
    isZero_page_two_X_of_rel_of_twoColumns hE hpq s hs pq' h

/-- **A two-column spectral sequence degenerates at the page `2`**: every differential of a page
`r ≥ 2` vanishes. -/
lemma page_d_eq_zero_of_twoColumns
    (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ 0 → pq.1 ≠ 1 → IsZero ((E.page 2).X pq)) (r : ℤ) (hr : 2 ≤ r)
    (pq pq' : ℤ × ℤ) : (E.page r hr).d pq pq' = 0 := by
  by_cases hpq : pq.1 = 0 ∨ pq.1 = 1
  · exact E.page_d_eq_zero_of_forall_isZero le_rfl
      (fun s hs pq' h ↦ isZero_page_two_X_of_rel_of_twoColumns hE hpq s hs pq' h) r hr
      (Or.inl rfl)
  · push Not at hpq
    exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hE pq hpq.1 hpq.2)) r hr

namespace Convergence

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}
  (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H)
  (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ 0 → pq.1 ≠ 1 → IsZero ((E.page 2).X pq)) {n : ℤ} (hn : n ∈ I)

include V hE hn

/-- In a converging two-column spectral sequence, the graded pieces `gr^p H^n` vanish outside
`p ∈ {0, 1}`. -/
lemma isZero_gr_of_twoColumns (p : ℤ) (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    IsZero ((FilteredObject.gr p).obj (H n)) := by
  have hdeg : (TauCeti.BidegreeAssignment.cohomological 2).deg (p, n - p) ∈ I := by
    simpa using hn
  let := V.hasLimitPageAt (p, n - p) hdeg
  have h := (E.isZero_limitPage_of_isZero_page_X (p, n - p) 2 le_rfl
    (hE (p, n - p) hp₀ hp₁)).of_iso (V.comparison (p, n - p) hdeg).symm
  simpa using h

/-- In a converging two-column spectral sequence, the step `F^0 H^n` is the whole abutment. -/
lemma step_zero_eq_top_of_twoColumns : (H n).step (op 0) = ⊤ :=
  (V.isExhaustive n hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.isZero_gr_of_twoColumns hE hn p (by lia) (by lia)

/-- In a converging two-column spectral sequence, the step `F^2 H^n` is zero. -/
lemma step_two_eq_bot_of_twoColumns : (H n).step (op 2) = ⊥ :=
  (V.isSeparated n hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.isZero_gr_of_twoColumns hE hn p (by lia) (by lia)

/-- The graded piece `gr^p H^n` of a converging two-column spectral sequence, for `p ∈ {0, 1}`, is
the object `E_2^{p,n-p}` of the page `2`. -/
noncomputable def grIsoPageTwoXOfTwoColumns (p : ℤ) (hp : p = 0 ∨ p = 1) :
    (FilteredObject.gr p).obj (H n) ≅ (E.page 2).X (p, n - p) :=
  have hdeg : (TauCeti.BidegreeAssignment.cohomological 2).deg (p, n - p) ∈ I := by
    simpa using hn
  letI := V.hasLimitPageAt (p, n - p) hdeg
  (FilteredObject.gr p).mapIso (eqToIso (by simp)) ≪≫ (V.comparison (p, n - p) hdeg).symm ≪≫
    E.limitPageIsoPageX (p, n - p) 2 le_rfl (stabilisesAt_two_of_twoColumns hE hp)

/-- **Two columns, the subobject.** In a converging two-column spectral sequence, the step
`F^1 H^n` is the object `E_2^{1,n-1}` of the page `2`. -/
noncomputable def twoColumnsIsoX₁ :
    ((H n).stepShortComplex 1).X₁ ≅ (E.page 2).X (1, n - 1) :=
  ((H n).grIsoOfStepEqBot 1 (V.step_two_eq_bot_of_twoColumns hE hn)).symm ≪≫
    V.grIsoPageTwoXOfTwoColumns hE hn 1 (Or.inr rfl)

/-- **Two columns, the quotient.** In a converging two-column spectral sequence, the quotient
`H^n / F^1 H^n` is the object `E_2^{0,n}` of the page `2`. -/
noncomputable def twoColumnsIsoX₃ :
    ((H n).stepShortComplex 1).X₃ ≅ (E.page 2).X (0, n) :=
  ((H n).grIsoOfStepEqTop 0 (V.step_zero_eq_top_of_twoColumns hE hn)).symm ≪≫
    V.grIsoPageTwoXOfTwoColumns hE hn 0 (Or.inl rfl) ≪≫ eqToIso (by simp)

end Convergence

end CategoryTheory.SpectralSequence
