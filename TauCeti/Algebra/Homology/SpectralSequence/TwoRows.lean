/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Converging spectral sequences with two rows

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the rows `q = 0` and `q = 1`. A differential of the page `r ≥ 3` changes the row by
`r - 1 ≥ 2`, so one of its ends lies outside the two rows: `E` degenerates at the page `3`
(`CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`). Only `d_2` can be nonzero,
and the page `3` is its homology: `E_3^{p,0}` is the cokernel of `d_2 : E_2^{p-2,1} ⟶ E_2^{p,0}`
and `E_3^{p,1}` the kernel of `d_2 : E_2^{p,1} ⟶ E_2^{p+2,0}`.

If `E` converges in degree `n + 1` to a filtered object `H (n + 1)`, with the cohomological
bidegree assignment, the graded pieces `gr^p H^{n+1}` vanish for `p ∉ {n, n + 1}`, so the
filtration is `H^{n+1} = F^n ⊇ F^{n+1} ⊇ F^{n+2} = 0`, with `F^{n+1} ≅ E_3^{n+1,0}` and
`H^{n+1} / F^{n+1} ≅ E_3^{n,1}`. Splicing the cokernel of `d_2`, the short exact sequence
`0 ⟶ F^{n+1} ⟶ H^{n+1} ⟶ H^{n+1} / F^{n+1} ⟶ 0` and the kernel of `d_2` gives the exact sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`
(`CategoryTheory.SpectralSequence.Convergence.twoRows_exact`), whose outer maps are `d_2`.

## Main declarations

* `CategoryTheory.SpectralSequence.degeneratesAt_three_of_twoRows`: a two-row spectral sequence
  degenerates at the page `3`.
* `CategoryTheory.SpectralSequence.Convergence.step_eq_top_of_twoRows`,
  `CategoryTheory.SpectralSequence.Convergence.step_add_two_eq_bot_of_twoRows`: the abutment
  filtration in degree `n + 1` is `H^{n+1} = F^n ⊇ F^{n+1} ⊇ F^{n+2} = 0`.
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

/-- Precomposing the first map of an exact short complex with an epimorphism keeps it exact. -/
private lemma exact_mk_of_eq_epi_comp {X' X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (e : X' ⟶ X₁) [Epi e] {f' : X' ⟶ X₂}
    (hf : f' = e ≫ f) :
    (ShortComplex.mk f' g (by rw [hf, Category.assoc, w, comp_zero])).Exact := by
  subst hf
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (e ≫ f) g (by rw [Category.assoc, w, comp_zero]))
    (S₂ := ShortComplex.mk f g w)
    { τ₁ := e, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }).2 h

/-- Postcomposing the second map of an exact short complex with a monomorphism keeps it exact. -/
private lemma exact_mk_of_eq_comp_mono {X₁ X₂ X₃ X' : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) (m : X₃ ⟶ X') [Mono m] {g' : X₂ ⟶ X'}
    (hg : g' = g ≫ m) :
    (ShortComplex.mk f g' (by rw [hg, ← Category.assoc, w, zero_comp])).Exact := by
  subst hg
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk f g w)
    (S₂ := ShortComplex.mk f (g ≫ m) (by rw [← Category.assoc, w, zero_comp]))
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := m }).1 h

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  -- The page index proof is written out as `le_rfl`, as in `TwoColumns.lean`.
  (hE : ∀ pq : ℤ × ℤ, pq.2 ≠ 0 → pq.2 ≠ 1 → IsZero ((E.page 2 le_rfl).X pq))

include hE

/-- **Degeneration with two rows.** If the page `2` of a cohomological spectral sequence vanishes
outside the rows `0` and `1`, the spectral sequence degenerates at the page `3`: a differential of
the page `r ≥ 3` changes the row by `r - 1 ≥ 2`, so one of its ends lies outside the two rows. -/
lemma degeneratesAt_three_of_twoRows : E.DegeneratesAt 3 := by
  refine (E.degeneratesAt_iff 3).2 fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · obtain ⟨p, q⟩ := pq
    simp only [ComplexShape.up', Prod.mk_add_mk] at hrel
    subst hrel
    refine E.page_d_eq_zero_of_le le_rfl ?_ r (by lia)
    by_cases hq : q = 0 ∨ q = 1
    · exact Or.inr (hE _ (by simp only; lia) (by simp only; lia))
    · exact Or.inl (hE _ (by simp only; lia) (by simp only; lia))
  · exact HomologicalComplex.shape _ _ _ hrel

/-- The differential of the page `2` out of the row `0` vanishes. -/
private lemma page_two_d_row_zero (p : ℤ) :
    (E.page 2 le_rfl).d (p, 0) (p + 2, -1) = 0 :=
  (hE _ (by simp) (by simp)).eq_of_tgt _ _

/-- The differential of the page `2` into the row `1` vanishes. -/
private lemma page_two_d_row_one (p : ℤ) :
    (E.page 2 le_rfl).d (p - 2, 2) (p, 1) = 0 :=
  (hE _ (by simp) (by simp)).eq_of_src _ _

/-- The quotient map `E_2^{p,0} ↠ E_3^{p,0}`: the differential out of `(p, 0)` vanishes, so the
homology at `(p, 0)` is the cokernel of the differential into it. -/
private noncomputable def pageTwoToPageThree (p : ℤ) :
    (E.page 2 le_rfl).X (p, 0) ⟶ (E.page 3).X (p, 0) :=
  (E.page 2 le_rfl).pOpcycles (p, 0) ≫
    ((E.page 2 le_rfl).isoHomologyι (p, 0) (p + 2, -1)
      (by simp only [ComplexShape.next_eq' _ (show (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)).Rel
        (p, 0) (p + 2, -1) by simp only [ComplexShape.up', Prod.mk_add_mk]; ext <;> simp)])
      (page_two_d_row_zero hE p)).inv ≫ (E.iso 2 3 (p, 0)).hom

private instance (p : ℤ) : Epi (pageTwoToPageThree hE p) := by
  unfold pageTwoToPageThree
  infer_instance

/-- `d_2 : E_2^{p-2,1} ⟶ E_2^{p,0}` followed by `E_2^{p,0} ↠ E_3^{p,0}` is exact. -/
private lemma exact_d_pageTwoToPageThree (p : ℤ) :
    (ShortComplex.mk ((E.page 2 le_rfl).d (p - 2, 1) (p, 0)) (pageTwoToPageThree hE p)
      (by simp [pageTwoToPageThree])).Exact := by
  have hc := (E.page 2 le_rfl).opcyclesIsCokernel (p - 2, 1) (p, 0)
    (ComplexShape.prev_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk]; ext <;> simp))
  have h := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk ((E.page 2 le_rfl).d (p - 2, 1) (p, 0)) ((E.page 2 le_rfl).pOpcycles (p, 0))
      (by simp)) hc
  exact exact_mk_of_eq_comp_mono h _ rfl

/-- The inclusion `E_3^{p,1} ↪ E_2^{p,1}`: the differential into `(p, 1)` vanishes, so the
homology at `(p, 1)` is the kernel of the differential out of it. -/
private noncomputable def pageThreeToPageTwo (p : ℤ) :
    (E.page 3).X (p, 1) ⟶ (E.page 2 le_rfl).X (p, 1) :=
  (E.iso 2 3 (p, 1)).inv ≫
    ((E.page 2 le_rfl).isoHomologyπ (p - 2, 2) (p, 1)
      (ComplexShape.prev_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk]; ext <;> simp))
      (page_two_d_row_one hE p)).inv ≫ (E.page 2 le_rfl).iCycles (p, 1)

private instance (p : ℤ) : Mono (pageThreeToPageTwo hE p) := by
  unfold pageThreeToPageTwo
  infer_instance

/-- `E_3^{p,1} ↪ E_2^{p,1}` followed by `d_2 : E_2^{p,1} ⟶ E_2^{p+2,0}` is exact. -/
private lemma exact_pageThreeToPageTwo_d (p : ℤ) :
    (ShortComplex.mk (pageThreeToPageTwo hE p) ((E.page 2 le_rfl).d (p, 1) (p + 2, 0))
      (by simp [pageThreeToPageTwo])).Exact := by
  have hk := (E.page 2 le_rfl).cyclesIsKernel (p, 1) (p + 2, 0)
    (ComplexShape.next_eq' _ (by simp only [ComplexShape.up', Prod.mk_add_mk]; ext <;> simp))
  have h := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk ((E.page 2 le_rfl).iCycles (p, 1)) ((E.page 2 le_rfl).d (p, 1) (p + 2, 0))
      (by simp)) hk
  exact exact_mk_of_eq_epi_comp h _ (Category.assoc _ _ _).symm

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
      3 (by lia) ((degeneratesAt_three_of_twoRows hE).stabilisesAt _)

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

/-- The identification `E_3^{n+1,0} ≅ F^{n+1} H^{n+1}`. -/
private noncomputable def pageThreeIsoStep :
    (E.page 3).X (n + 1, 0) ≅ (H (n + 1)).filtration.obj (op (n + 1)) :=
  eqToIso (by rw [sub_self]) ≪≫ (V.grIsoPageThreeXOfTwoRows hE hn (n + 1)).symm ≪≫
    (H (n + 1)).grIsoOfStepEqBot (n + 1) (by
      rw [add_assoc, one_add_one_eq_two]
      exact V.step_add_two_eq_bot_of_twoRows hE hn)

/-- The identification `H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1}`. -/
private noncomputable def cokernelIsoPageThree :
    cokernel ((H (n + 1)).stepι (op (n + 1))) ≅ (E.page 3).X (n, 1) :=
  ((H (n + 1)).grIsoOfStepEqTop n (V.step_eq_top_of_twoRows hE hn)).symm ≪≫
    V.grIsoPageThreeXOfTwoRows hE hn n ≪≫ eqToIso (by rw [add_sub_cancel_left])

/-- **The edge map onto the bottom row.** In a two-row spectral sequence converging in degree
`n + 1`, the composite `E_2^{n+1,0} ↠ E_3^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`. -/
noncomputable def twoRowsToAbutment : (E.page 2 le_rfl).X (n + 1, 0) ⟶ (H (n + 1)).X :=
  pageTwoToPageThree hE (n + 1) ≫ (V.pageThreeIsoStep hE hn).hom ≫
    (H (n + 1)).stepι (op (n + 1))

/-- **The edge map to the top row.** In a two-row spectral sequence converging in degree `n + 1`,
the composite `H^{n+1} ↠ H^{n+1} / F^{n+1} H^{n+1} ≅ E_3^{n,1} ↪ E_2^{n,1}`. -/
noncomputable def twoRowsFromAbutment : (H (n + 1)).X ⟶ (E.page 2 le_rfl).X (n, 1) :=
  cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageThree hE hn).hom ≫
    pageThreeToPageTwo hE n

/-- **Two rows.** In a cohomological spectral sequence whose page `2` vanishes outside the rows
`0` and `1`, converging in degree `n + 1`, the sequence
`E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`, whose outer maps are the
differentials `d_2` and whose middle maps are `twoRowsToAbutment` and `twoRowsFromAbutment`, is
exact. -/
theorem twoRows_exact :
    (ComposableArrows.mk₄ ((E.page 2 le_rfl).d (n - 1, 1) (n + 1, 0))
      (V.twoRowsToAbutment hE hn) (V.twoRowsFromAbutment hE hn)
      ((E.page 2 le_rfl).d (n, 1) (n + 2, 0))).Exact := by
  have h₁ := exact_d_pageTwoToPageThree hE (n + 1)
  rw [show n + 1 - 2 = n - 1 by lia] at h₁
  have h₂ := ShortComplex.cokernelSequence_exact ((H (n + 1)).stepι (op (n + 1)))
  have h₃ := exact_pageThreeToPageTwo_d hE n
  have hto : V.twoRowsToAbutment hE hn = pageTwoToPageThree hE (n + 1) ≫
      ((V.pageThreeIsoStep hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1))) := rfl
  have hto' : V.twoRowsToAbutment hE hn = (pageTwoToPageThree hE (n + 1) ≫
      (V.pageThreeIsoStep hE hn).hom) ≫ (H (n + 1)).stepι (op (n + 1)) := by
    rw [hto, Category.assoc]
  have hfrom : V.twoRowsFromAbutment hE hn = cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫
      ((V.cokernelIsoPageThree hE hn).hom ≫ pageThreeToPageTwo hE n) := rfl
  have hfrom' : V.twoRowsFromAbutment hE hn = (cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫
      (V.cokernelIsoPageThree hE hn).hom) ≫ pageThreeToPageTwo hE n := by
    rw [hfrom, Category.assoc]
  refine ComposableArrows.exact_of_δ₀ ?_ (ComposableArrows.exact_of_δ₀ ?_ ?_)
  · exact ComposableArrows.exact₂_mk _ _ (exact_mk_of_eq_comp_mono h₁ _ hto)
  · exact ComposableArrows.exact₂_mk _ _ (exact_mk_of_eq_comp_mono
      (exact_mk_of_eq_epi_comp h₂ _ hto') _ hfrom)
  · exact ComposableArrows.exact₂_mk _ _ (exact_mk_of_eq_epi_comp h₃ _ hfrom')

end Convergence

end CategoryTheory.SpectralSequence
