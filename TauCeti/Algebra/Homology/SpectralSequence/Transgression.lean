/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.FirstQuadrant

/-!
# The transgression of a first-quadrant spectral sequence with vanishing rows

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
unless `p ≥ 0` and `q ≥ 0`, and let `m ≥ 1` be such that the rows `0 < q < m` of the page `2`
vanish as well. A differential of the page `r ≥ 2` goes from `(p, q)` to `(p + r, q - r + 1)`.
Hence:

* every position `(j, 0)` with `j ≤ m` of the bottom row stabilises from the page `2`
  (`CategoryTheory.SpectralSequence.stabilisesAt_bottomRow_of_vanishingRows`): a differential
  arriving there starts in a vanishing row or left of the column `0`;
* on the pages `2 ≤ r ≤ m`, every differential at `(0, m)` or at `(m + 1, 0)` vanishes, so both
  objects survive unchanged to the page `m + 1`, and the only differential that can be nonzero at
  them is the *transgression* `d_{m+1} : E_{m+1}^{0,m} ⟶ E_{m+1}^{m+1,0}`. Read on the page `2`,
  it is `CategoryTheory.SpectralSequence.transgressionOfVanishingRows`;
* the limit page `E_∞^{0,m}` is the kernel of the transgression and `E_∞^{m+1,0}` its cokernel
  (`CategoryTheory.SpectralSequence.exact_limitPageToPageX_transgressionOfVanishingRows`,
  `CategoryTheory.SpectralSequence.exact_transgressionOfVanishingRows_pageXToLimitPage`).

If `E` moreover converges to filtered objects `H^n`, with the cohomological bidegree assignment,
the graded pieces `gr^p H^n` with `0 < p < n` vanish for `n ≤ m`. Hence the edge morphism
`E_2^{j,0} ⟶ H^j` is an isomorphism for `j < m`
(`CategoryTheory.SpectralSequence.Convergence.isIso_toAbutmentOfFirstQuadrant_of_vanishingRows`)
and a monomorphism for `j = m`, and splicing gives the exact sequence
`0 ⟶ E_2^{m,0} ⟶ H^m ⟶ E_2^{0,m} ⟶ E_2^{m+1,0} ⟶ H^{m+1}` of the edge morphisms and the
transgression (`CategoryTheory.SpectralSequence.Convergence.exact_of_vanishingRows`). For `m = 1`
the hypothesis on the rows is empty, the transgression is `d_2`
(`CategoryTheory.SpectralSequence.transgressionOfVanishingRows_one`), and this case is the
five-term exact sequence `CategoryTheory.SpectralSequence.Convergence.fiveTerm_exact`.

## Main declarations

* `CategoryTheory.SpectralSequence.transgressionOfVanishingRows`: the transgression
  `E_2^{0,m} ⟶ E_2^{m+1,0}`, the differential of the page `m + 1` read on the page `2`.
* `CategoryTheory.SpectralSequence.Convergence.isIso_toAbutmentOfFirstQuadrant_of_vanishingRows`:
  `E_2^{j,0} ≅ H^j` for `j < m`.
* `CategoryTheory.SpectralSequence.Convergence.exact_of_vanishingRows`: the exact sequence
  `E_2^{m,0} ⟶ H^m ⟶ E_2^{0,m} ⟶ E_2^{m+1,0} ⟶ H^{m+1}`, whose first map is a monomorphism
  (`CategoryTheory.SpectralSequence.Convergence.mono_toAbutmentOfFirstQuadrant_of_vanishingRows`).
* `CategoryTheory.SpectralSequence.Convergence.fiveTerm_exact`: the case `m = 1`, the five-term
  exact sequence `E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2 (the exact sequence of a first-quadrant spectral sequence with vanishing rows) and
  §6.2 (transgression).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2 le_rfl).X pq))

section VanishingRows

variable {m : ℤ} (hm : ∀ pq : ℤ × ℤ, 0 < pq.2 → pq.2 < m → IsZero ((E.page 2 le_rfl).X pq))

include hE hm

/-- In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on the page `2`, every
position `(j, 0)` with `j ≤ m` stabilises from the page `2`: a differential of the page `r ≥ 2`
leaving it lands in the row `1 - r < 0`, and one arriving at it starts at `(j - r, r - 1)`, in a
vanishing row if `r ≤ m` and left of the column `0` otherwise. -/
lemma stabilisesAt_bottomRow_of_vanishingRows {j : ℤ} (hj : j ≤ m) :
    E.StabilisesAt (j, 0) 2 le_rfl :=
  E.stabilisesAt_of_forall_isZero le_rfl fun s hs ⟨p, q⟩ hpq' ↦ by
    simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hpq'
    rcases hpq' with ⟨-, h⟩ | ⟨h₁, h₂⟩
    · exact hE _ (Or.inr (by simp only; lia))
    · by_cases hsm : s - 1 < m
      · exact hm _ (by simp only; lia) (by simp only; lia)
      · exact hE _ (Or.inl (by simp only; lia))

/-- On the pages `2 ≤ s ≤ m`, the objects of the page `2` joined to `(0, m)` by a differential
vanish: such a differential goes to the vanishing row `m - s + 1`, or comes from the column
`-s < 0`. -/
lemma isZero_page_two_X_of_rel_leftColumn (s : ℤ) (hs : 2 ≤ s) (hsm : s < m + 1)
    (pq' : ℤ × ℤ) (hpq' : (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel (0, m) pq' ∨
      (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq' (0, m)) :
    IsZero ((E.page 2 le_rfl).X pq') := by
  obtain ⟨p, q⟩ := pq'
  simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hpq'
  rcases hpq' with ⟨-, h⟩ | ⟨h, -⟩
  · exact hm _ (by simp only; lia) (by simp only; lia)
  · exact hE _ (Or.inl (by simp only; lia))

/-- On the pages `2 ≤ s ≤ m`, the objects of the page `2` joined to `(m + 1, 0)` by a differential
vanish: such a differential goes to the row `1 - s < 0`, or comes from the vanishing row
`s - 1`. -/
lemma isZero_page_two_X_of_rel_bottomRow (s : ℤ) (hs : 2 ≤ s) (hsm : s < m + 1)
    (pq' : ℤ × ℤ) (hpq' : (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel (m + 1, 0) pq' ∨
      (ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)).Rel pq' (m + 1, 0)) :
    IsZero ((E.page 2 le_rfl).X pq') := by
  obtain ⟨p, q⟩ := pq'
  simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hpq'
  rcases hpq' with ⟨-, h⟩ | ⟨-, h⟩
  · exact hE _ (Or.inr (by simp only; lia))
  · exact hm _ (by simp only; lia) (by simp only; lia)

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

omit hE in
/-- In a spectral sequence whose rows `0 < q < m` vanish on the page `2`, converging weakly in
degree `n`, the graded piece `gr^p H^n` vanishes when `0 < n - p < m`: it is the limit page at
`(p, n - p)`, a subquotient of the vanishing object of the page `2`. -/
lemma WeakConvergence.isZero_gr_of_vanishingRows
    (V : E.WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ} (hn : n ∈ I)
    (p : ℤ) (hp₀ : p < n) (hpm : n - p < m) :
    IsZero ((FilteredObject.gr p).obj (H n)) :=
  letI := V.hasLimitPageAt (p, n - p) (by simpa using hn)
  (E.isZero_limitPage_of_isZero_page_X (p, n - p) 2 le_rfl
    (hm (p, n - p) (by simp only; lia) (by simp only; lia))).of_iso
    ((FilteredObject.gr p).mapIso (eqToIso (by simp)) ≪≫
      (V.comparison (p, n - p) (by simpa using hn)).symm)

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H)

include V

/-- In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on the page `2`, converging
in degree `j < m`, the step `F^j H^j` is the whole abutment: the graded pieces `gr^p H^j` with
`p < j` sit left of the column `0` or in a vanishing row. -/
lemma step_eq_top_of_vanishingRows {j : ℤ} (hj : j ∈ I) (hjm : j < m) :
    (H j).step (op j) = ⊤ :=
  (V.isExhaustive _ hj).step_eq_top_of_forall_isZero_gr fun p hp ↦ by
    by_cases hp₀ : p < 0
    · exact V.toWeakConvergence.isZero_gr_of_firstQuadrant hE hj p (Or.inl hp₀)
    · exact V.toWeakConvergence.isZero_gr_of_vanishingRows hm hj p hp (by lia)

/-- **The bottom row below the gap.** In a first-quadrant spectral sequence whose rows `0 < q < m`
vanish on the page `2`, converging in degree `j < m`, the edge morphism `E_2^{j,0} ⟶ H^j` is an
isomorphism: the position `(j, 0)` stabilises from the page `2`, and `F^j H^j = H^j`. -/
theorem isIso_toAbutmentOfFirstQuadrant_of_vanishingRows {j : ℤ} (hj : j ∈ I) (hjm : j < m) :
    IsIso (V.toAbutmentOfFirstQuadrant hE hj) := by
  let := V.hasLimitPageAt (j, 0) (by simpa using hj)
  have : IsIso ((H j).stepι (op j)) :=
    ((H j).step_eq_top_iff _).1 (V.step_eq_top_of_vanishingRows hE hm hj hjm)
  rw [toAbutmentOfFirstQuadrant_def, E.pageXToLimitPage_eq_limitPageIsoPageX_inv (j, 0) _
    (stabilisesAt_bottomRow_of_vanishingRows hE hm hjm.le)]
  infer_instance

/-- In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on the page `2`, converging
in degree `j ≤ m`, the edge morphism `E_2^{j,0} ⟶ H^j` is a monomorphism: the position `(j, 0)`
stabilises from the page `2`. -/
theorem mono_toAbutmentOfFirstQuadrant_of_vanishingRows {j : ℤ} (hj : j ∈ I) (hjm : j ≤ m) :
    Mono (V.toAbutmentOfFirstQuadrant hE hj) := by
  let := V.hasLimitPageAt (j, 0) (by simpa using hj)
  rw [toAbutmentOfFirstQuadrant_def, E.pageXToLimitPage_eq_limitPageIsoPageX_inv (j, 0) _
    (stabilisesAt_bottomRow_of_vanishingRows hE hm hjm)]
  infer_instance

end Convergence

variable (hm₁ : 1 ≤ m)

include hm₁

/-- The object at `(0, m)` survives unchanged from the page `2` to the page `m + 1`. -/
private noncomputable def leftColumnIsoOfVanishingRows :
    (E.page (m + 1) (by lia)).X (0, m) ≅ (E.page 2 le_rfl).X (0, m) :=
  E.pageXIsoOfLEOfIsZeroOfLT le_rfl (m + 1) (by lia) fun s hs hsm ↦
    isZero_page_two_X_of_rel_leftColumn hE hm s hs hsm

/-- The object at `(m + 1, 0)` survives unchanged from the page `2` to the page `m + 1`. -/
private noncomputable def bottomRowIsoOfVanishingRows :
    (E.page (m + 1) (by lia)).X (m + 1, 0) ≅ (E.page 2 le_rfl).X (m + 1, 0) :=
  E.pageXIsoOfLEOfIsZeroOfLT le_rfl (m + 1) (by lia) fun s hs hsm ↦
    isZero_page_two_X_of_rel_bottomRow hE hm s hs hsm

/-- The presentation of the page `m + 1` at `(0, m)` is the identity presentation, transported
along `leftColumnIsoOfVanishingRows`. -/
private lemma pagePresentation_leftColumn_of_vanishingRows :
    E.pagePresentation (0, m) (m + 1) (by lia) = (TauCeti.SubquotientPresentation.refl _).mapIso
      (leftColumnIsoOfVanishingRows hE hm hm₁).symm :=
  E.pagePresentation_eq_mapIso_pageXIsoOfLEOfIsZeroOfLT (m + 1) (by lia) _

/-- The presentation of the page `m + 1` at `(m + 1, 0)` is the identity presentation, transported
along `bottomRowIsoOfVanishingRows`. -/
private lemma pagePresentation_bottomRow_of_vanishingRows :
    E.pagePresentation (m + 1, 0) (m + 1) (by lia) =
      (TauCeti.SubquotientPresentation.refl _).mapIso
        (bottomRowIsoOfVanishingRows hE hm hm₁).symm :=
  E.pagePresentation_eq_mapIso_pageXIsoOfLEOfIsZeroOfLT (m + 1) (by lia) _

/-- **The transgression.** In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on
the page `2`, the objects at `(0, m)` and `(m + 1, 0)` survive unchanged to the page `m + 1`
(`CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT`), and the transgression
`E_2^{0,m} ⟶ E_2^{m+1,0}` is the differential `d_{m+1}` of the page `m + 1` between them, read
through these identifications. -/
noncomputable def transgressionOfVanishingRows :
    (E.page 2 le_rfl).X (0, m) ⟶ (E.page 2 le_rfl).X (m + 1, 0) :=
  (leftColumnIsoOfVanishingRows hE hm hm₁).inv ≫ (E.page (m + 1) (by lia)).d (0, m) (m + 1, 0) ≫
    (bottomRowIsoOfVanishingRows hE hm hm₁).hom

/-- `transgressionOfVanishingRows` is the differential of the page `m + 1`, conjugated by the
identifications `pageXIsoOfLEOfIsZeroOfLT` of the pages `m + 1` and `2` at `(0, m)` and
`(m + 1, 0)`. -/
theorem transgressionOfVanishingRows_def :
    E.transgressionOfVanishingRows hE hm hm₁ =
      (E.pageXIsoOfLEOfIsZeroOfLT le_rfl (m + 1) (by lia) fun s hs hsm ↦
          isZero_page_two_X_of_rel_leftColumn hE hm s hs hsm).inv ≫
        (E.page (m + 1) (by lia)).d (0, m) (m + 1, 0) ≫
        (E.pageXIsoOfLEOfIsZeroOfLT le_rfl (m + 1) (by lia) fun s hs hsm ↦
          isZero_page_two_X_of_rel_bottomRow hE hm s hs hsm).hom :=
  (rfl)

/-- `transgressionOfVanishingRows` through the named survival isomorphisms. -/
private lemma transgressionOfVanishingRows_eq :
    E.transgressionOfVanishingRows hE hm hm₁ =
      (leftColumnIsoOfVanishingRows hE hm hm₁).inv ≫
        (E.page (m + 1) (by lia)).d (0, m) (m + 1, 0) ≫
          (bottomRowIsoOfVanishingRows hE hm hm₁).hom :=
  (rfl)

/-- The limit page at `(0, m)`, included in the page `2`, followed by the transgression, is zero.
-/
@[reassoc (attr := simp)]
lemma limitPageToPageX_transgressionOfVanishingRows [E.HasLimitPageAt (0, m)] :
    E.limitPageToPageX (0, m) (fun r hr ↦ E.page_dTo_eq_zero_of_firstQuadrant hE m r hr) ≫
      E.transgressionOfVanishingRows hE hm hm₁ = 0 := by
  have : (E.fromPage (m + 1) (by lia)).HasLimitPageAt (0, m) :=
    (E.hasLimitPageAt_fromPage_iff (0, m) (m + 1) (by lia)).2 inferInstance
  rw [E.limitPageToPageX_eq_limitPageIsoFromPage_hom_limitPageToPageX (0, m) _ (m + 1) (by lia) _
    (pagePresentation_leftColumn_of_vanishingRows hE hm hm₁), transgressionOfVanishingRows_eq]
  simp

/-- The transgression, followed by the projection of the page `2` onto the limit page at
`(m + 1, 0)`, is zero. -/
@[reassoc (attr := simp)]
lemma transgressionOfVanishingRows_pageXToLimitPage [E.HasLimitPageAt (m + 1, 0)] :
    E.transgressionOfVanishingRows hE hm hm₁ ≫
      E.pageXToLimitPage (m + 1, 0)
        (fun r hr ↦ E.page_dFrom_eq_zero_of_firstQuadrant hE (m + 1) r hr) = 0 := by
  have : (E.fromPage (m + 1) (by lia)).HasLimitPageAt (m + 1, 0) :=
    (E.hasLimitPageAt_fromPage_iff (m + 1, 0) (m + 1) (by lia)).2 inferInstance
  rw [E.pageXToLimitPage_eq_pageXToLimitPage_limitPageIsoFromPage_inv (m + 1, 0) _ (m + 1)
    (by lia) _ (pagePresentation_bottomRow_of_vanishingRows hE hm hm₁),
    transgressionOfVanishingRows_eq]
  simpa using (E.fromPage (m + 1) (by lia)).d_pageXToLimitPage_assoc (m + 1, 0) _ (0, m)
    (E.limitPageIsoFromPage (m + 1, 0) (m + 1) (by lia)).inv

/-- **The limit page at `(0, m)` is the kernel of the transgression.** In a first-quadrant spectral
sequence whose rows `0 < q < m` vanish on the page `2`, the inclusion `E_∞^{0,m} ↪ E_2^{0,m}`
followed by the transgression `E_2^{0,m} ⟶ E_2^{m+1,0}` is exact. -/
theorem exact_limitPageToPageX_transgressionOfVanishingRows [E.HasLimitPageAt (0, m)] :
    (ShortComplex.mk _ _ (E.limitPageToPageX_transgressionOfVanishingRows hE hm hm₁)).Exact := by
  have : (E.fromPage (m + 1) (by lia)).HasLimitPageAt (0, m) :=
    (E.hasLimitPageAt_fromPage_iff (0, m) (m + 1) (by lia)).2 inferInstance
  have hst : (E.fromPage (m + 1) (by lia)).StabilisesAt (0, m) (m + 2) (by lia) :=
    (E.stabilisesAt_fromPage_iff (0, m) (m + 1) (m + 2) (by lia) (by lia)).2
      (E.stabilisesAt_of_firstQuadrant hE (0, m) (m + 2) (by lia) (by simp only; lia))
  -- On the page `m + 1`, the differential arriving at `(0, m)` starts left of the column `0`.
  have hprev : (ComplexShape.up' ((m + 1, 1 - (m + 1)) : ℤ × ℤ)).prev (0, m) = (-(m + 1), 2 * m) :=
    ComplexShape.prev_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; lia)
  have hnext : (ComplexShape.up' ((m + 1, 1 - (m + 1)) : ℤ × ℤ)).next (0, m) = (m + 1, 0) :=
    ComplexShape.next_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; lia)
  have hd : ((E.fromPage (m + 1) (by lia)).page (m + 1) le_rfl).d (-(m + 1), 2 * m) (0, m) = 0 :=
    (E.isZero_page_X_of_le le_rfl (hE _ (Or.inl (by simp only; lia))) (m + 1)
      (by lia)).eq_of_src _ _
  let α := leftColumnIsoOfVanishingRows hE hm hm₁
  let β := bottomRowIsoOfVanishingRows hE hm hm₁
  refine ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _
    ((E.limitPageIsoFromPage (0, m) (m + 1) (by lia)).hom ≫
      ((E.fromPage (m + 1) (by lia)).limitPageIsoPageX (0, m) (m + 2) (by lia) hst).hom)
    ((E.fromPage (m + 1) (by lia)).nextPageXToPageX (m + 1) (m + 2) (by lia) le_rfl hprev hd ≫
      α.hom)
    (α.inv ≫ (E.page (m + 1) (by lia)).d (0, m) (m + 1, 0)) β.hom ?_ ?_ ?_ ?_
  · rw [E.limitPageToPageX_eq_limitPageIsoFromPage_hom_limitPageToPageX (0, m) _ (m + 1) (by lia)
      α (pagePresentation_leftColumn_of_vanishingRows hE hm hm₁),
      (E.fromPage (m + 1) (by lia)).limitPageToPageX_eq_limitPageIsoPageX_hom_nextPageXToPageX
        (0, m) _ (m + 2) (by lia) hst hprev]
    simp only [Category.assoc]
  · rw [transgressionOfVanishingRows_eq, Category.assoc]
  · simp
  · have h := (E.fromPage (m + 1) (by lia)).exact_nextPageXToPageX_d (m + 1) (m + 2) (by lia)
      le_rfl hprev hd hnext
    refine ShortComplex.exact_of_iso ?_ h
    exact ShortComplex.isoMk (Iso.refl _) α (Iso.refl _) (by simp) (by simp)

/-- **The limit page at `(m + 1, 0)` is the cokernel of the transgression.** In a first-quadrant
spectral sequence whose rows `0 < q < m` vanish on the page `2`, the transgression
`E_2^{0,m} ⟶ E_2^{m+1,0}` followed by the projection `E_2^{m+1,0} ↠ E_∞^{m+1,0}` is exact. -/
theorem exact_transgressionOfVanishingRows_pageXToLimitPage [E.HasLimitPageAt (m + 1, 0)] :
    (ShortComplex.mk _ _ (E.transgressionOfVanishingRows_pageXToLimitPage hE hm hm₁)).Exact := by
  have : (E.fromPage (m + 1) (by lia)).HasLimitPageAt (m + 1, 0) :=
    (E.hasLimitPageAt_fromPage_iff (m + 1, 0) (m + 1) (by lia)).2 inferInstance
  have hst : (E.fromPage (m + 1) (by lia)).StabilisesAt (m + 1, 0) (m + 2) (by lia) :=
    (E.stabilisesAt_fromPage_iff (m + 1, 0) (m + 1) (m + 2) (by lia) (by lia)).2
      (E.stabilisesAt_of_firstQuadrant hE (m + 1, 0) (m + 2) (by lia) (by simp only; lia))
  -- On the page `m + 1`, the differential leaving `(m + 1, 0)` lands below the row `0`.
  have hnext : (ComplexShape.up' ((m + 1, 1 - (m + 1)) : ℤ × ℤ)).next (m + 1, 0) =
      (2 * m + 2, -m) :=
    ComplexShape.next_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; lia)
  have hprev : (ComplexShape.up' ((m + 1, 1 - (m + 1)) : ℤ × ℤ)).prev (m + 1, 0) = (0, m) :=
    ComplexShape.prev_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; lia)
  have hd : ((E.fromPage (m + 1) (by lia)).page (m + 1) le_rfl).d (m + 1, 0) (2 * m + 2, -m) = 0 :=
    (E.isZero_page_X_of_le le_rfl (hE _ (Or.inr (by simp only; lia))) (m + 1)
      (by lia)).eq_of_tgt _ _
  let α := leftColumnIsoOfVanishingRows hE hm hm₁
  let β := bottomRowIsoOfVanishingRows hE hm hm₁
  refine ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ α.inv
    ((E.page (m + 1) (by lia)).d (0, m) (m + 1, 0) ≫ β.hom)
    (β.inv ≫ (E.fromPage (m + 1) (by lia)).pageXToNextPageX (m + 1) (m + 2) (by lia) le_rfl
      hnext hd)
    (((E.fromPage (m + 1) (by lia)).limitPageIsoPageX (m + 1, 0) (m + 2) (by lia) hst).inv ≫
      (E.limitPageIsoFromPage (m + 1, 0) (m + 1) (by lia)).inv) ?_ ?_ ?_ ?_
  · exact transgressionOfVanishingRows_eq hE hm hm₁
  · rw [E.pageXToLimitPage_eq_pageXToLimitPage_limitPageIsoFromPage_inv (m + 1, 0) _ (m + 1)
      (by lia) β (pagePresentation_bottomRow_of_vanishingRows hE hm hm₁),
      (E.fromPage (m + 1) (by lia)).pageXToLimitPage_eq_pageXToNextPageX_limitPageIsoPageX_inv
        (m + 1, 0) _ (m + 2) (by lia) hst hnext]
    simp only [Category.assoc]
  · simpa using (E.fromPage (m + 1) (by lia)).d_pageXToNextPageX (m + 1) (m + 2) (by lia) le_rfl
      hnext hd (0, m)
  · have h := (E.fromPage (m + 1) (by lia)).exact_d_pageXToNextPageX (m + 1) (m + 2) (by lia)
      le_rfl hnext hd hprev
    refine ShortComplex.exact_of_iso ?_ h
    exact ShortComplex.isoMk (Iso.refl _) β (Iso.refl _) (by simp) (by simp)

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H) (hmI : m ∈ I)

include V

section DegreeM

include hmI

/-- In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on the page `2`, converging
in degree `m`, the edge morphism `H^m ⟶ E_2^{0,m}` followed by the transgression is zero. -/
@[reassoc (attr := simp)]
lemma fromAbutmentOfFirstQuadrant_transgressionOfVanishingRows :
    V.fromAbutmentOfFirstQuadrant hE hmI ≫ E.transgressionOfVanishingRows hE hm hm₁ = 0 := by
  let := V.hasLimitPageAt (0, m) (by simpa using hmI)
  simp [fromAbutmentOfFirstQuadrant_def]

/-- **Exactness at `H^m`.** In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on
the page `2`, converging in degree `m`, the edge morphisms `E_2^{m,0} ⟶ H^m ⟶ E_2^{0,m}` form an
exact sequence: the image `F^m H^m` of the first is the kernel `F^1 H^m` of the second, the graded
pieces in between sitting in vanishing rows. -/
theorem exact_toAbutmentOfFirstQuadrant_fromAbutmentOfFirstQuadrant_of_vanishingRows :
    (ShortComplex.mk (V.toAbutmentOfFirstQuadrant hE hmI) (V.fromAbutmentOfFirstQuadrant hE hmI)
      (V.toAbutmentOfFirstQuadrant_fromAbutmentOfFirstQuadrant hE hmI hm₁)).Exact := by
  let := V.hasLimitPageAt (m, 0) (by simpa using hmI)
  let := V.hasLimitPageAt (0, m) (by simpa using hmI)
  -- The steps `F^m H^m ⊆ F^1 H^m` coincide, so the inclusion between them is an isomorphism.
  have := (H m).isIso_stepMap_of_step_eq (homOfLE hm₁).op
    ((H m).step_eq_of_forall_isZero_gr hm₁ fun p hp hpm ↦
      V.toWeakConvergence.isZero_gr_of_vanishingRows hm hmI p hpm (by lia)).symm
  refine ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _
    (E.pageXToLimitPage (m, 0) (fun r hr ↦ E.page_dFrom_eq_zero_of_firstQuadrant hE m r hr) ≫
      (V.limitPageIsoStepOfFirstQuadrant hE hmI).hom ≫ (H m).stepMap (homOfLE hm₁).op)
    ((H m).stepι (op 1)) (cokernel.π ((H m).stepι (op 1)))
    ((V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hmI).hom ≫
      E.limitPageToPageX (0, m) (fun r hr ↦ E.page_dTo_eq_zero_of_firstQuadrant hE m r hr))
    ?_ (V.fromAbutmentOfFirstQuadrant_def hE hmI) _ (ShortComplex.cokernelSequence_exact _)
  rw [toAbutmentOfFirstQuadrant_def]
  simp only [Category.assoc, FilteredObject.stepMap_stepι]

/-- **Exactness at `E_2^{0,m}`.** In a first-quadrant spectral sequence whose rows `0 < q < m`
vanish on the page `2`, converging in degree `m`, the edge morphism `H^m ⟶ E_2^{0,m}` followed by
the transgression is exact: its image `E_∞^{0,m}` is the kernel of the transgression. -/
theorem exact_fromAbutmentOfFirstQuadrant_transgressionOfVanishingRows :
    (ShortComplex.mk _ _
      (V.fromAbutmentOfFirstQuadrant_transgressionOfVanishingRows hE hm hm₁ hmI)).Exact := by
  let := V.hasLimitPageAt (0, m) (by simpa using hmI)
  exact ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _
    (cokernel.π ((H m).stepι (op 1)) ≫ (V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hmI).hom)
    _ _ (𝟙 _) ((V.fromAbutmentOfFirstQuadrant_def hE hmI).trans (Category.assoc _ _ _).symm)
    (Category.comp_id _).symm _ (E.exact_limitPageToPageX_transgressionOfVanishingRows hE hm hm₁)

end DegreeM

section DegreeMAddOne

variable (hmI' : m + 1 ∈ I)

include hmI'

/-- In a first-quadrant spectral sequence whose rows `0 < q < m` vanish on the page `2`, converging
in degree `m + 1`, the transgression followed by the edge morphism `E_2^{m+1,0} ⟶ H^{m+1}` is
zero. -/
@[reassoc (attr := simp)]
lemma transgressionOfVanishingRows_toAbutmentOfFirstQuadrant :
    E.transgressionOfVanishingRows hE hm hm₁ ≫ V.toAbutmentOfFirstQuadrant hE hmI' = 0 := by
  let := V.hasLimitPageAt (m + 1, 0) (by simpa using hmI')
  simp [toAbutmentOfFirstQuadrant_def]

/-- **Exactness at `E_2^{m+1,0}`.** In a first-quadrant spectral sequence whose rows `0 < q < m`
vanish on the page `2`, converging in degree `m + 1`, the transgression followed by the edge
morphism `E_2^{m+1,0} ⟶ H^{m+1}` is exact: the image `F^{m+1} H^{m+1} ≅ E_∞^{m+1,0}` of the edge
morphism is the cokernel of the transgression. -/
theorem exact_transgressionOfVanishingRows_toAbutmentOfFirstQuadrant :
    (ShortComplex.mk _ _
      (V.transgressionOfVanishingRows_toAbutmentOfFirstQuadrant hE hm hm₁ hmI')).Exact := by
  let := V.hasLimitPageAt (m + 1, 0) (by simpa using hmI')
  exact ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _
    (Category.id_comp _).symm (V.toAbutmentOfFirstQuadrant_def hE hmI') _
    (E.exact_transgressionOfVanishingRows_pageXToLimitPage hE hm hm₁)

end DegreeMAddOne

/-- **The exact sequence of a first-quadrant spectral sequence with vanishing rows.** In a
cohomological spectral sequence whose page `2` vanishes unless `p ≥ 0` and `q ≥ 0`, and also in the
rows `0 < q < m` for some `m ≥ 1`, converging in degrees `m` and `m + 1`, the sequence
`E_2^{m,0} ⟶ H^m ⟶ E_2^{0,m} ⟶ E_2^{m+1,0} ⟶ H^{m+1}` of the edge morphisms and the transgression
is exact. Its first map is a monomorphism
(`CategoryTheory.SpectralSequence.Convergence.mono_toAbutmentOfFirstQuadrant_of_vanishingRows`), so
`0 ⟶ E_2^{m,0} ⟶ H^m ⟶ E_2^{0,m} ⟶ E_2^{m+1,0} ⟶ H^{m+1}` is exact. -/
theorem exact_of_vanishingRows (hmI' : m + 1 ∈ I) :
    (ComposableArrows.mk₄ (V.toAbutmentOfFirstQuadrant hE hmI)
      (V.fromAbutmentOfFirstQuadrant hE hmI) (E.transgressionOfVanishingRows hE hm hm₁)
      (V.toAbutmentOfFirstQuadrant hE hmI')).Exact :=
  ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
    (V.toAbutmentOfFirstQuadrant_fromAbutmentOfFirstQuadrant hE hmI hm₁)
    (V.exact_toAbutmentOfFirstQuadrant_fromAbutmentOfFirstQuadrant_of_vanishingRows hE hm hm₁ hmI))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.fromAbutmentOfFirstQuadrant_transgressionOfVanishingRows hE hm hm₁ hmI)
      (V.exact_fromAbutmentOfFirstQuadrant_transgressionOfVanishingRows hE hm hm₁ hmI))
      (ComposableArrows.exact₂_mk _
        (V.transgressionOfVanishingRows_toAbutmentOfFirstQuadrant hE hm hm₁ hmI')
        (V.exact_transgressionOfVanishingRows_toAbutmentOfFirstQuadrant hE hm hm₁ hmI')))

end Convergence

end VanishingRows

/-- For `m = 1`, the hypothesis on the rows `0 < q < m` is empty, and the transgression is the
differential `d_2 : E_2^{0,1} ⟶ E_2^{2,0}`. -/
theorem transgressionOfVanishingRows_one :
    E.transgressionOfVanishingRows hE (m := 1) (fun _ h₀ h₁ ↦ absurd h₁ (by lia)) le_rfl =
      (E.page 2 le_rfl).d (0, 1) (2, 0) := by
  rw [transgressionOfVanishingRows_def]
  simp

namespace Convergence

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}
  (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H)

/-- **The five-term exact sequence.** In a cohomological spectral sequence whose page `2` vanishes
unless `p ≥ 0` and `q ≥ 0`, converging in degrees `1` and `2`, the sequence
`E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2` of the edge maps and `d_2` is exact. Its first map
is a monomorphism (`CategoryTheory.SpectralSequence.Convergence.mono_fiveTermToAbutmentOne`), so
`0 ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2` is exact. This is the case `m = 1` of
`CategoryTheory.SpectralSequence.Convergence.exact_of_vanishingRows`. -/
theorem fiveTerm_exact (h₁ : 1 ∈ I) (h₂ : 2 ∈ I) :
    (ComposableArrows.mk₄ (V.fiveTermToAbutmentOne hE h₁) (V.fiveTermFromAbutmentOne hE h₁)
      ((E.page 2 le_rfl).d (0, 1) (2, 0)) (V.fiveTermToAbutmentTwo hE h₂)).Exact := by
  rw [← toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentOne,
    ← fromAbutmentOfFirstQuadrant_eq_fiveTermFromAbutmentOne,
    ← toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentTwo,
    ← transgressionOfVanishingRows_one hE]
  exact V.exact_of_vanishingRows hE _ le_rfl h₁ h₂

end Convergence

end CategoryTheory.SpectralSequence
