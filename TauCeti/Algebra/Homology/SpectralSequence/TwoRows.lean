/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Converging spectral sequences with two rows

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the rows `q = 0` and `q = 1`. A differential of the page `r ≥ 3` changes the row by
`r - 1 ≥ 2`, so one of its ends lies outside the two rows: `E` degenerates at the page `3`
(`CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`). Only `d_2` can be nonzero,
and the page `3` is its homology: `E_3^{p,0}` is the cokernel of `d_2 : E_2^{p-2,1} ⟶ E_2^{p,0}`
and `E_3^{p,1}` the kernel of `d_2 : E_2^{p,1} ⟶ E_2^{p+2,0}`. More generally, at any position
`(p, q)` of the page `2` whose outgoing (resp. incoming) differential `d_2` has a zero end, the
page `3` is a quotient (resp. a subobject) of the page `2`.

If `E` converges in degree `n + 1` to a filtered object `H (n + 1)`, with the cohomological
bidegree assignment, the graded pieces `gr^p H^{n+1}` vanish for `p ∉ {n, n + 1}`, so the
filtration is `H^{n+1} = F^n ⊇ F^{n+1} ⊇ F^{n+2} = 0`, with `F^{n+1} ≅ E_3^{n+1,0}` and
`H^{n+1} / F^{n+1} ≅ E_3^{n,1}`. Splicing the cokernel of `d_2`, the short exact sequence
`0 ⟶ F^{n+1} ⟶ H^{n+1} ⟶ H^{n+1} / F^{n+1} ⟶ 0` and the kernel of `d_2` gives the exact sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`
(`CategoryTheory.SpectralSequence.Convergence.twoRows_exact`), whose outer maps are `d_2`.

## Main declarations

* `CategoryTheory.SpectralSequence.pageTwoToPageThree`: the quotient map `E_2^{p,q} ↠ E_3^{p,q}`
  when `E_2^{p+2,q-1} = 0`, with `E_2^{p-2,q+1} ⟶ E_2^{p,q} ↠ E_3^{p,q}` exact
  (`CategoryTheory.SpectralSequence.exact_d_pageTwoToPageThree`).
* `CategoryTheory.SpectralSequence.pageThreeToPageTwo`: the inclusion `E_3^{p,q} ↪ E_2^{p,q}`
  when `E_2^{p-2,q+1} = 0`, with `E_3^{p,q} ↪ E_2^{p,q} ⟶ E_2^{p+2,q-1}` exact
  (`CategoryTheory.SpectralSequence.exact_pageThreeToPageTwo_d`).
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

/-- The differential of the page `2` goes from `(p, q)` to `(p + 2, q - 1)`. -/
private lemma rel_page_two {p q p' q' : ℤ} (hp : p + 2 = p') (hq : q = q' + 1) :
    (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel (p, q) (p', q') := by
  subst hp hq
  simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
  lia

section

variable (E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2)

/-- **The quotient map `E_2 ↠ E_3`.** If the object of the page `2` at `(p + 2, q - 1)` vanishes,
the differential out of `(p, q)` is zero, so the homology at `(p, q)` is the cokernel of the
differential into it; this is the quotient map `E_2^{p,q} ↠ E_3^{p,q}`. -/
noncomputable def pageTwoToPageThree (p q : ℤ) (h : IsZero ((E.page 2 le_rfl).X (p + 2, q - 1))) :
    (E.page 2 le_rfl).X (p, q) ⟶ (E.page 3).X (p, q) :=
  (E.page 2 le_rfl).pOpcycles (p, q) ≫
    ((E.page 2 le_rfl).isoHomologyι (p, q) (p + 2, q - 1)
      (ComplexShape.next_eq' _ (rel_page_two rfl (by lia))) (h.eq_of_tgt _ _)).inv ≫
    (E.iso 2 3 (p, q)).hom

instance epi_pageTwoToPageThree (p q : ℤ) (h : IsZero ((E.page 2 le_rfl).X (p + 2, q - 1))) :
    Epi (E.pageTwoToPageThree p q h) := by
  unfold pageTwoToPageThree
  infer_instance

/-- `d_2 : E_2^{p-2,q+1} ⟶ E_2^{p,q}` followed by `E_2^{p,q} ↠ E_3^{p,q}` is exact. The source
`pq = (p - 2, q + 1)` of the differential is given through the relation `hpq` of the page `2`. -/
lemma exact_d_pageTwoToPageThree {pq : ℤ × ℤ} {p q : ℤ}
    (hpq : (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel pq (p, q))
    (h : IsZero ((E.page 2 le_rfl).X (p + 2, q - 1))) :
    (ShortComplex.mk ((E.page 2 le_rfl).d pq (p, q)) (E.pageTwoToPageThree p q h)
      (by simp [pageTwoToPageThree])).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _ (Category.id_comp _).symm rfl _
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk ((E.page 2 le_rfl).d pq (p, q)) ((E.page 2 le_rfl).pOpcycles (p, q))
        (by simp))
      ((E.page 2 le_rfl).opcyclesIsCokernel pq (p, q) (ComplexShape.prev_eq' _ hpq)))

/-- **The inclusion `E_3 ↪ E_2`.** If the object of the page `2` at `(p - 2, q + 1)` vanishes,
the differential into `(p, q)` is zero, so the homology at `(p, q)` is the kernel of the
differential out of it; this is the inclusion `E_3^{p,q} ↪ E_2^{p,q}`. -/
noncomputable def pageThreeToPageTwo (p q : ℤ) (h : IsZero ((E.page 2 le_rfl).X (p - 2, q + 1))) :
    (E.page 3).X (p, q) ⟶ (E.page 2 le_rfl).X (p, q) :=
  (E.iso 2 3 (p, q)).inv ≫
    ((E.page 2 le_rfl).isoHomologyπ (p - 2, q + 1) (p, q)
      (ComplexShape.prev_eq' _ (rel_page_two (by lia) rfl)) (h.eq_of_src _ _)).inv ≫
    (E.page 2 le_rfl).iCycles (p, q)

instance mono_pageThreeToPageTwo (p q : ℤ) (h : IsZero ((E.page 2 le_rfl).X (p - 2, q + 1))) :
    Mono (E.pageThreeToPageTwo p q h) := by
  unfold pageThreeToPageTwo
  infer_instance

/-- `E_3^{p,q} ↪ E_2^{p,q}` followed by `d_2 : E_2^{p,q} ⟶ E_2^{p+2,q-1}` is exact. The target
`pq = (p + 2, q - 1)` of the differential is given through the relation `hpq` of the page `2`. -/
lemma exact_pageThreeToPageTwo_d {p q : ℤ} {pq : ℤ × ℤ}
    (hpq : (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel (p, q) pq)
    (h : IsZero ((E.page 2 le_rfl).X (p - 2, q + 1))) :
    (ShortComplex.mk (E.pageThreeToPageTwo p q h) ((E.page 2 le_rfl).d (p, q) pq)
      (by simp [pageThreeToPageTwo])).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _) (Category.assoc _ _ _).symm
    (Category.comp_id _).symm _
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((E.page 2 le_rfl).iCycles (p, q)) ((E.page 2 le_rfl).d (p, q) pq)
        (by simp))
      ((E.page 2 le_rfl).cyclesIsKernel (p, q) pq (ComplexShape.next_eq' _ hpq)))

end

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  -- The page index proof is written out as `le_rfl`, as in `TwoColumns.lean`.
  (hE : ∀ pq : ℤ × ℤ, pq.2 ≠ 0 → pq.2 ≠ 1 → IsZero ((E.page 2 le_rfl).X pq))

include hE

namespace Convergence

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}
  (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ} (hn : n + 1 ∈ I)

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

/-- In a converging two-row spectral sequence, the graded pieces `gr^p H^{n+1}` vanish outside
`p ∈ {n, n + 1}`. -/
lemma isZero_gr_of_twoRows (p : ℤ) (hp₀ : p ≠ n) (hp₁ : p ≠ n + 1) :
    IsZero ((FilteredObject.gr p).obj (H (n + 1))) :=
  (E.isZero_page_X_of_le le_rfl (hE (p, n + 1 - p) (by simp only; lia) (by simp only; lia)) 3
    (by lia)).of_iso (V.grIsoPageThreeXOfTwoRows hE hn p)

/-- In a converging two-row spectral sequence, the step `F^n H^{n+1}` is the whole abutment. -/
lemma step_eq_top_of_twoRows : (H (n + 1)).step (op n) = ⊤ :=
  (V.isExhaustive _ hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.isZero_gr_of_twoRows hE hn p (by lia) (by lia)

/-- In a converging two-row spectral sequence, the step `F^{n+2} H^{n+1}` is zero. -/
lemma step_add_two_eq_bot_of_twoRows : (H (n + 1)).step (op (n + 2)) = ⊥ :=
  (V.isSeparated _ hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.isZero_gr_of_twoRows hE hn p (by lia) (by lia)

/-- The identification `E_3^{n+1,0} ≅ F^{n+1} H^{n+1}` in a two-row spectral sequence converging
in degree `n + 1`: the step `F^{n+2} H^{n+1}` vanishes, so `F^{n+1} H^{n+1}` is the graded piece
`gr^{n+1} H^{n+1}`. -/
noncomputable def pageThreeIsoStep :
    (E.page 3).X (n + 1, 0) ≅ (H (n + 1)).filtration.obj (op (n + 1)) :=
  eqToIso (by rw [sub_self]) ≪≫ (V.grIsoPageThreeXOfTwoRows hE hn (n + 1)).symm ≪≫
    (H (n + 1)).grIsoOfStepEqBot (n + 1) (by
      rw [add_assoc, one_add_one_eq_two]
      exact V.step_add_two_eq_bot_of_twoRows hE hn)

/-- The identification `H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1}` in a two-row spectral sequence
converging in degree `n + 1`: the step `F^n H^{n+1}` is everything, so the quotient is the graded
piece `gr^n H^{n+1}`. -/
noncomputable def cokernelIsoPageThree :
    cokernel ((H (n + 1)).stepι (op (n + 1))) ≅ (E.page 3).X (n, 1) :=
  ((H (n + 1)).grIsoOfStepEqTop n (V.step_eq_top_of_twoRows hE hn)).symm ≪≫
    V.grIsoPageThreeXOfTwoRows hE hn n ≪≫ eqToIso (by rw [add_sub_cancel_left])

/-- **The edge map from the bottom row.** In a two-row spectral sequence converging in degree
`n + 1`, the composite `E_2^{n+1,0} ↠ E_3^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`. -/
noncomputable def twoRowsToAbutment : (E.page 2 le_rfl).X (n + 1, 0) ⟶ (H (n + 1)).X :=
  E.pageTwoToPageThree (n + 1) 0 (hE _ (by simp only; lia) (by simp only; lia)) ≫
    (V.pageThreeIsoStep hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1))

/-- `twoRowsToAbutment` is `pageTwoToPageThree` followed by `pageThreeIsoStep` and the inclusion
of the step `F^{n+1} H^{n+1}`. -/
theorem twoRowsToAbutment_def :
    V.twoRowsToAbutment hE hn =
      E.pageTwoToPageThree (n + 1) 0 (hE _ (by simp only; lia) (by simp only; lia)) ≫
        (V.pageThreeIsoStep hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1)) :=
  (rfl)

/-- **The edge map to the top row.** In a two-row spectral sequence converging in degree `n + 1`,
the composite `H^{n+1} ↠ H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1} ↪ E_2^{n,1}`. -/
noncomputable def twoRowsFromAbutment : (H (n + 1)).X ⟶ (E.page 2 le_rfl).X (n, 1) :=
  cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageThree hE hn).hom ≫
    E.pageThreeToPageTwo n 1 (hE _ (by simp only; lia) (by simp only; lia))

/-- `twoRowsFromAbutment` is the projection onto `H^{n+1} / F^{n+1} H^{n+1}` followed by
`cokernelIsoPageThree` and `pageThreeToPageTwo`. -/
theorem twoRowsFromAbutment_def :
    V.twoRowsFromAbutment hE hn =
      cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageThree hE hn).hom ≫
        E.pageThreeToPageTwo n 1 (hE _ (by simp only; lia) (by simp only; lia)) :=
  (rfl)

/-- **Two rows.** In a cohomological spectral sequence whose page `2` vanishes outside the rows
`0` and `1`, converging in degree `n + 1`, the sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`, whose outer maps are the
differentials `d_2` and whose middle maps are `twoRowsToAbutment` and `twoRowsFromAbutment`, is
exact. -/
theorem twoRows_exact :
    (ComposableArrows.mk₄ ((E.page 2 le_rfl).d (n - 1, 1) (n + 1, 0))
      (V.twoRowsToAbutment hE hn) (V.twoRowsFromAbutment hE hn)
      ((E.page 2 le_rfl).d (n, 1) (n + 2, 0))).Exact := by
  have h₁ := E.exact_d_pageTwoToPageThree (pq := (n - 1, 1)) (p := n + 1) (q := 0)
    (rel_page_two (by lia) rfl) (hE _ (by simp only; lia) (by simp only; lia))
  have h₃ := E.exact_pageThreeToPageTwo_d (p := n) (q := 1) (pq := (n + 2, 0))
    (rel_page_two rfl rfl) (hE _ (by simp only; lia) (by simp only; lia))
  refine ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ ?_
    (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _ (Category.id_comp _).symm
      (V.twoRowsToAbutment_def hE hn) _ h₁))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _ ?_
      (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ _
        ((V.twoRowsToAbutment_def hE hn).trans (Category.assoc _ _ _).symm)
        (V.twoRowsFromAbutment_def hE hn) _ (ShortComplex.cokernelSequence_exact _)))
      (ComposableArrows.exact₂_mk _ ?_
        (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _)
          ((V.twoRowsFromAbutment_def hE hn).trans (Category.assoc _ _ _).symm)
          (Category.comp_id _).symm _ h₃)))
  all_goals simp [twoRowsToAbutment_def, twoRowsFromAbutment_def, pageTwoToPageThree,
    pageThreeToPageTwo]

end Convergence

end CategoryTheory.SpectralSequence
