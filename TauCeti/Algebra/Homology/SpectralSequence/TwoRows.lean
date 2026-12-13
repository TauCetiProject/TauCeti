/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.NextPage
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Converging spectral sequences with two rows

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the rows `q = 0` and `q = 1`. A differential of the page `r ≥ 3` changes the row by
`r - 1 ≥ 2`, so one of its ends lies outside the two rows: `E` degenerates at the page `3`
(`CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`). Only `d_2` can be nonzero,
and the page `3` is its homology: `E_3^{p,0}` is the cokernel of `d_2 : E_2^{p-2,1} ⟶ E_2^{p,0}`
and `E_3^{p,1}` the kernel of `d_2 : E_2^{p,1} ⟶ E_2^{p+2,0}`
(`CategoryTheory.SpectralSequence.pageXToNextPageX` and
`CategoryTheory.SpectralSequence.nextPageXToPageX`).

If `E` converges in degree `n + 1` to a filtered object `H (n + 1)`, with the cohomological
bidegree assignment, the graded pieces `gr^p H^{n+1}` vanish for `p ∉ {n, n + 1}`, so the
filtration is `H^{n+1} = F^n ⊇ F^{n+1} ⊇ F^{n+2} = 0`, with `F^{n+1} ≅ E_3^{n+1,0}` and
`H^{n+1} / F^{n+1} ≅ E_3^{n,1}`. Splicing the cokernel of `d_2`, the short exact sequence
`0 ⟶ F^{n+1} ⟶ H^{n+1} ⟶ H^{n+1} / F^{n+1} ⟶ 0` and the kernel of `d_2` gives the exact sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`
(`CategoryTheory.SpectralSequence.Convergence.twoRows_exact`), whose outer maps are `d_2`.

The sequences in degrees `n + 1` and `n + 2` share `d_2 : E_2^{n,1} ⟶ E_2^{n+2,0}`, so convergence
in every degree of an interval splices them into one exact sequence
`⋯ ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0} ⟶ H^{n+2} ⟶ ⋯`. Exactness at each of its
positions is one of three lemmas, at `E_2^{n+1,0}`, at `H^{n+1}` and at `E_2^{n,1}`, each needing
convergence in degree `n + 1` only and allowing any indices for the adjacent differentials
(`CategoryTheory.SpectralSequence.Convergence.twoRows_exact_splice` assembles two degrees).

## Main declarations

* `CategoryTheory.SpectralSequence.Convergence.step_eq_top_of_twoRows`,
  `CategoryTheory.SpectralSequence.Convergence.step_add_two_eq_bot_of_twoRows`: the abutment
  filtration in degree `n + 1` is `H^{n+1} = F^n ⊇ F^{n+1} ⊇ F^{n+2} = 0`.
* `CategoryTheory.SpectralSequence.Convergence.pageThreeIsoStep`,
  `CategoryTheory.SpectralSequence.Convergence.cokernelIsoPageThree`: the identifications
  `E_3^{n+1,0} ≅ F^{n+1} H^{n+1}` and `H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRowsToAbutment`: the edge map
  `E_2^{n+1,0} ↠ E_3^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRowsFromAbutment`: the edge map
  `H^{n+1} ↠ H^{n+1} / F^{n+1} ≅ E_3^{n,1} ↪ E_2^{n,1}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRows_exact`: the exact sequence
  `E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRows_exact_d_twoRowsToAbutment`,
  `CategoryTheory.SpectralSequence.Convergence.twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment`,
  `CategoryTheory.SpectralSequence.Convergence.twoRows_exact_twoRowsFromAbutment_d`: exactness at
  each position of the spliced long exact sequence.
* `CategoryTheory.SpectralSequence.Convergence.twoRows_exact_splice`: the spliced exact sequence
  `E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0} ⟶ H^{n+2} ⟶ E_2^{n+1,1} ⟶
  E_2^{n+3,0}` for convergence in degrees `n + 1` and `n + 2`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2,
  the exercise on spectral sequences with two rows.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  -- The page index proof is written out as `le_rfl`, as in `TwoColumns.lean`.
  (hE : ∀ pq : ℤ × ℤ, pq.2 ≠ 0 → pq.2 ≠ 1 → IsZero ((E.page 2 le_rfl).X pq))

include hE

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

namespace WeakConvergence

variable (V : E.WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ}
  (hn : n + 1 ∈ I)

include V hn

/-- `WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(p, n + 1 - p)` and the page
`3`, where the spectral sequence degenerates by `degeneratesAt_three_of_twoRows`. -/
private noncomputable def grIsoPageThreeXOfTwoRows (p : ℤ) :
    (FilteredObject.gr p).obj (H (n + 1)) ≅ (E.page 3).X (p, n + 1 - p) :=
  (FilteredObject.gr p).mapIso (eqToIso (by
      simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
    V.grIsoPageXOfStabilisesAt (p, n + 1 - p)
      (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel] using hn)
      3 (by lia) ((E.degeneratesAt_three_of_twoRows 0 fun pq h₀ h₁ ↦
        hE pq h₀ (by simpa using h₁)).stabilisesAt _)

/-- In a weakly converging two-row spectral sequence, the graded pieces `gr^p H^{n+1}` vanish
outside `p ∈ {n, n + 1}`. -/
lemma isZero_gr_of_twoRows (p : ℤ) (hp₀ : p ≠ n) (hp₁ : p ≠ n + 1) :
    IsZero ((FilteredObject.gr p).obj (H (n + 1))) :=
  (E.isZero_page_X_of_le le_rfl (hE (p, n + 1 - p) (by simp only; lia) (by simp only; lia)) 3
    (by lia)).of_iso (V.grIsoPageThreeXOfTwoRows hE hn p)

end WeakConvergence

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ}
  (hn : n + 1 ∈ I)

include V hn

/-- In a converging two-row spectral sequence, the step `F^n H^{n+1}` is the whole abutment. -/
lemma step_eq_top_of_twoRows : (H (n + 1)).step (op n) = ⊤ :=
  (V.isExhaustive _ hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoRows hE hn p (by lia) (by lia)

/-- In a converging two-row spectral sequence, the step `F^{n+2} H^{n+1}` is zero. -/
lemma step_add_two_eq_bot_of_twoRows : (H (n + 1)).step (op (n + 2)) = ⊥ :=
  (V.isSeparated _ hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoRows hE hn p (by lia) (by lia)

/-- The identification `E_3^{n+1,0} ≅ F^{n+1} H^{n+1}` in a two-row spectral sequence converging
in degree `n + 1`: the step `F^{n+2} H^{n+1}` vanishes, so `F^{n+1} H^{n+1}` is the graded piece
`gr^{n+1} H^{n+1}`. -/
noncomputable def pageThreeIsoStep :
    (E.page 3).X (n + 1, 0) ≅ (H (n + 1)).filtration.obj (op (n + 1)) :=
  eqToIso (by rw [sub_self]) ≪≫
    (V.toWeakConvergence.grIsoPageThreeXOfTwoRows hE hn (n + 1)).symm ≪≫
    (H (n + 1)).grIsoOfStepEqBot (n + 1) (by
      rw [add_assoc, one_add_one_eq_two]
      exact V.step_add_two_eq_bot_of_twoRows hE hn)

/-- `pageThreeIsoStep` is the inverse of `WeakConvergence.grIsoPageXOfStabilisesAt` at the
position `(n + 1, n + 1 - (n + 1))` followed by `FilteredObject.grIsoOfStepEqBot`. -/
theorem pageThreeIsoStep_def :
    V.pageThreeIsoStep hE hn =
      eqToIso (by rw [sub_self]) ≪≫
        ((FilteredObject.gr (n + 1)).mapIso (eqToIso (by
            simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
          V.grIsoPageXOfStabilisesAt (n + 1, n + 1 - (n + 1))
            (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel]
              using hn)
            3 (by lia) ((E.degeneratesAt_three_of_twoRows 0 fun pq h₀ h₁ ↦
              hE pq h₀ (by simpa using h₁)).stabilisesAt _)).symm ≪≫
        (H (n + 1)).grIsoOfStepEqBot (n + 1) (by
          rw [add_assoc, one_add_one_eq_two]
          exact V.step_add_two_eq_bot_of_twoRows hE hn) :=
  (rfl)

/-- The identification `H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1}` in a two-row spectral sequence
converging in degree `n + 1`: the step `F^n H^{n+1}` is everything, so the quotient is the graded
piece `gr^n H^{n+1}`. -/
noncomputable def cokernelIsoPageThree :
    cokernel ((H (n + 1)).stepι (op (n + 1))) ≅ (E.page 3).X (n, 1) :=
  ((H (n + 1)).grIsoOfStepEqTop n (V.step_eq_top_of_twoRows hE hn)).symm ≪≫
    V.toWeakConvergence.grIsoPageThreeXOfTwoRows hE hn n ≪≫ eqToIso (by rw [add_sub_cancel_left])

/-- `cokernelIsoPageThree` is the inverse of `FilteredObject.grIsoOfStepEqTop` followed by
`WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(n, n + 1 - n)`. -/
theorem cokernelIsoPageThree_def :
    V.cokernelIsoPageThree hE hn =
      ((H (n + 1)).grIsoOfStepEqTop n (V.step_eq_top_of_twoRows hE hn)).symm ≪≫
        ((FilteredObject.gr n).mapIso (eqToIso (by
            simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
          V.grIsoPageXOfStabilisesAt (n, n + 1 - n)
            (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel]
              using hn)
            3 (by lia) ((E.degeneratesAt_three_of_twoRows 0 fun pq h₀ h₁ ↦
              hE pq h₀ (by simpa using h₁)).stabilisesAt _)) ≪≫
        eqToIso (by rw [add_sub_cancel_left]) :=
  (rfl)

/-- **The edge map from the bottom row.** In a two-row spectral sequence converging in degree
`n + 1`, the composite `E_2^{n+1,0} ↠ E_3^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`. -/
noncomputable def twoRowsToAbutment : (E.page 2 le_rfl).X (n + 1, 0) ⟶ (H (n + 1)).X :=
  E.pageXToNextPageX 2 3 (by lia) le_rfl (pq := (n + 1, 0)) (pq' := (n + 3, -1))
      (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_tgt _ _) ≫
    (V.pageThreeIsoStep hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1))

/-- `twoRowsToAbutment` is `pageXToNextPageX` from the page `2` to the page `3`, followed by
`pageThreeIsoStep` and the inclusion of the step `F^{n+1} H^{n+1}`. -/
theorem twoRowsToAbutment_def :
    V.twoRowsToAbutment hE hn =
      E.pageXToNextPageX 2 3 (by lia) le_rfl (pq := (n + 1, 0)) (pq' := (n + 3, -1))
          (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
          ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_tgt _ _) ≫
        (V.pageThreeIsoStep hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1)) :=
  (rfl)

/-- A differential of the page `2` arriving at `(n + 1, 0)`, followed by `twoRowsToAbutment`, is
zero. -/
@[reassoc (attr := simp)]
lemma d_twoRowsToAbutment (pq : ℤ × ℤ) :
    (E.page 2 le_rfl).d pq (n + 1, 0) ≫ V.twoRowsToAbutment hE hn = 0 := by
  simp [twoRowsToAbutment_def]

/-- **The edge map to the top row.** In a two-row spectral sequence converging in degree `n + 1`,
the composite `H^{n+1} ↠ H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1} ↪ E_2^{n,1}`. -/
noncomputable def twoRowsFromAbutment : (H (n + 1)).X ⟶ (E.page 2 le_rfl).X (n, 1) :=
  cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageThree hE hn).hom ≫
    E.nextPageXToPageX 2 3 (by lia) le_rfl (pq₀ := (n - 2, 2)) (pq := (n, 1))
      (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_src _ _)

/-- `twoRowsFromAbutment` is the projection onto `H^{n+1} / F^{n+1} H^{n+1}` followed by
`cokernelIsoPageThree` and `nextPageXToPageX` from the page `3` to the page `2`. -/
theorem twoRowsFromAbutment_def :
    V.twoRowsFromAbutment hE hn =
      cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageThree hE hn).hom ≫
        E.nextPageXToPageX 2 3 (by lia) le_rfl (pq₀ := (n - 2, 2)) (pq := (n, 1))
          (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
          ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_src _ _) :=
  (rfl)

/-- `twoRowsToAbutment` followed by `twoRowsFromAbutment` is zero. -/
@[reassoc (attr := simp)]
lemma twoRowsToAbutment_twoRowsFromAbutment :
    V.twoRowsToAbutment hE hn ≫ V.twoRowsFromAbutment hE hn = 0 := by
  simp [twoRowsToAbutment_def, twoRowsFromAbutment_def]

/-- `twoRowsFromAbutment`, followed by a differential of the page `2` leaving `(n, 1)`, is
zero. -/
@[reassoc (attr := simp)]
lemma twoRowsFromAbutment_d (pq : ℤ × ℤ) :
    V.twoRowsFromAbutment hE hn ≫ (E.page 2 le_rfl).d (n, 1) pq = 0 := by
  simp [twoRowsFromAbutment_def]

/-- Exactness at `E_2^{n+1,0}`: in a two-row spectral sequence converging in degree `n + 1`, the
differential `d_2 : E_2^{p,1} ⟶ E_2^{n+1,0}` (with `p + 2 = n + 1`) followed by
`twoRowsToAbutment` is exact. -/
lemma twoRows_exact_d_twoRowsToAbutment (p : ℤ) (hp : p + 2 = n + 1) :
    (ShortComplex.mk ((E.page 2 le_rfl).d (p, 1) (n + 1, 0)) (V.twoRowsToAbutment hE hn)
      (V.d_twoRowsToAbutment hE hn _)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _ (Category.id_comp _).symm
    (V.twoRowsToAbutment_def hE hn) _
    (E.exact_d_pageXToNextPageX 2 3 (by lia) le_rfl (pq := (n + 1, 0)) (pq' := (n + 3, -1))
      (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_tgt _ _)
      (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (p := p) (q := 1) hp (by lia))))

/-- Exactness at `H^{n+1}`: in a two-row spectral sequence converging in degree `n + 1`,
`twoRowsToAbutment` followed by `twoRowsFromAbutment` is exact. -/
lemma twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment :
    (ShortComplex.mk (V.twoRowsToAbutment hE hn) (V.twoRowsFromAbutment hE hn)
      (V.twoRowsToAbutment_twoRowsFromAbutment hE hn)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ _
    ((V.twoRowsToAbutment_def hE hn).trans (Category.assoc _ _ _).symm)
    (V.twoRowsFromAbutment_def hE hn) _ (ShortComplex.cokernelSequence_exact _)

/-- Exactness at `E_2^{n,1}`: in a two-row spectral sequence converging in degree `n + 1`,
`twoRowsFromAbutment` followed by the differential `d_2 : E_2^{n,1} ⟶ E_2^{q,0}` (with
`n + 2 = q`) is exact. -/
lemma twoRows_exact_twoRowsFromAbutment_d (q : ℤ) (hq : n + 2 = q) :
    (ShortComplex.mk (V.twoRowsFromAbutment hE hn) ((E.page 2 le_rfl).d (n, 1) (q, 0))
      (V.twoRowsFromAbutment_d hE hn _)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _)
    ((V.twoRowsFromAbutment_def hE hn).trans (Category.assoc _ _ _).symm)
    (Category.comp_id _).symm _
    (E.exact_nextPageXToPageX_d 2 3 (by lia) le_rfl (pq₀ := (n - 2, 2)) (pq := (n, 1))
      (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE _ (by simp only; lia) (by simp only; lia)).eq_of_src _ _)
      (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (p' := q) (q' := 0) hq (by lia))))

/-- **Two rows.** In a cohomological spectral sequence whose page `2` vanishes outside the rows
`0` and `1`, converging in degree `n + 1`, the sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`, whose outer maps are the
differentials `d_2` and whose middle maps are `twoRowsToAbutment` and `twoRowsFromAbutment`, is
exact. -/
theorem twoRows_exact :
    (ComposableArrows.mk₄ ((E.page 2 le_rfl).d (n - 1, 1) (n + 1, 0))
      (V.twoRowsToAbutment hE hn) (V.twoRowsFromAbutment hE hn)
      ((E.page 2 le_rfl).d (n, 1) (n + 2, 0))).Exact :=
  ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ (V.d_twoRowsToAbutment hE hn _)
    (V.twoRows_exact_d_twoRowsToAbutment hE hn _ (by lia)))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.twoRowsToAbutment_twoRowsFromAbutment hE hn)
      (V.twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment hE hn))
      (ComposableArrows.exact₂_mk _ (V.twoRowsFromAbutment_d hE hn _)
        (V.twoRows_exact_twoRowsFromAbutment_d hE hn _ rfl)))

/-- **Splicing two rows.** In a two-row spectral sequence converging in degrees `n + 1` and
`n + 2`, the exact sequences of `twoRows_exact` in these degrees share the differential
`d_2 : E_2^{n,1} ⟶ E_2^{n+2,0}`, and splice into the exact sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0} ⟶ H^{n+2} ⟶ E_2^{n+1,1} ⟶
E_2^{n+3,0}`. Over an interval of degrees of convergence, exactness at each position of the
spliced sequence is `twoRows_exact_d_twoRowsToAbutment`,
`twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment` or `twoRows_exact_twoRowsFromAbutment_d`,
which only need convergence in the degree of that position. -/
theorem twoRows_exact_splice (hn' : n + 1 + 1 ∈ I) :
    (((ComposableArrows.mk₅ (V.twoRowsFromAbutment hE hn)
      ((E.page 2 le_rfl).d (n, 1) (n + 1 + 1, 0)) (V.twoRowsToAbutment hE hn')
      (V.twoRowsFromAbutment hE hn') ((E.page 2 le_rfl).d (n + 1, 1) (n + 1 + 2, 0))).precomp
        (V.twoRowsToAbutment hE hn)).precomp
      ((E.page 2 le_rfl).d (n - 1, 1) (n + 1, 0))).Exact :=
  ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ (V.d_twoRowsToAbutment hE hn _)
    (V.twoRows_exact_d_twoRowsToAbutment hE hn _ (by lia)))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.twoRowsToAbutment_twoRowsFromAbutment hE hn)
      (V.twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment hE hn))
      (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
        (V.twoRowsFromAbutment_d hE hn _)
          (V.twoRows_exact_twoRowsFromAbutment_d hE hn _ (by lia)))
        (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
          (V.d_twoRowsToAbutment hE hn' _)
          (V.twoRows_exact_d_twoRowsToAbutment hE hn' _ (by lia)))
          (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
            (V.twoRowsToAbutment_twoRowsFromAbutment hE hn')
            (V.twoRows_exact_twoRowsToAbutment_twoRowsFromAbutment hE hn'))
            (ComposableArrows.exact₂_mk _ (V.twoRowsFromAbutment_d hE hn' _)
              (V.twoRows_exact_twoRowsFromAbutment_d hE hn' _ rfl))))))

end Convergence

end CategoryTheory.SpectralSequence
