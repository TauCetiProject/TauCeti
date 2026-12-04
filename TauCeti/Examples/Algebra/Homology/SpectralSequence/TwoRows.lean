/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.TwoRows

/-!
# The two-row exact sequence for the pages of `S¹ → S³ → S²`

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the positions `(0, 0)`, `(0, 1)`, `(2, 0)` and `(2, 1)`, with `d_2 : E_2^{0,1} ⟶ E_2^{2,0}`
an isomorphism. With `ℤ` at the four positions these are the pages of the Serre spectral sequence
of the Hopf fibration `S¹ → S³ → S²`. If `E` converges in degrees `0` to `3`, the two-row exact
sequence `E_2^{n-1,1} ⟶ E_2^{n+1,0} ⟶ H^{n+1} ⟶ E_2^{n,1} ⟶ E_2^{n+2,0}`
(`CategoryTheory.SpectralSequence.Convergence.twoRows_exact`) gives `H^1 = H^2 = 0`
(`isZero_abutment_one`, `isZero_abutment_two`), `H^0 ≅ E_2^{0,0}` (`isIso_twoRowsToAbutment_zero`)
and `H^3 ≅ E_2^{2,1}` (`isIso_twoRowsFromAbutment_three`). Applied to the Serre spectral
sequence of `S¹ → S³ → S²`, once that spectral sequence and its convergence are available, this
would give `H^0 = H^3 = ℤ`.

## Main declarations

* `TauCeti.Examples.TwoRows.isZero_abutment_one`, `TauCeti.Examples.TwoRows.isZero_abutment_two`:
  `H^1 = H^2 = 0`.
* `TauCeti.Examples.TwoRows.isIso_twoRowsToAbutment_zero`: the edge map `E_2^{0,0} ⟶ H^0` is an
  isomorphism.
* `TauCeti.Examples.TwoRows.isIso_twoRowsFromAbutment_three`: the edge map `H^3 ⟶ E_2^{2,1}` is
  an isomorphism.
-/

public section

open CategoryTheory Limits SpectralSequence

namespace TauCeti.Examples.TwoRows

variable {C : Type*} [Category* C] [Abelian C]
  {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  (hE : ∀ pq : ℤ × ℤ, pq ≠ (0, 0) → pq ≠ (0, 1) → pq ≠ (2, 0) → pq ≠ (2, 1) →
    IsZero ((E.page 2 le_rfl).X pq))
  {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}
  (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H)

include hE

/-- The page `2` vanishes outside the rows `0` and `1`. -/
lemma isZero_page_two_X_of_ne_zero_of_ne_one (pq : ℤ × ℤ) (h₀ : pq.2 ≠ 0) (h₁ : pq.2 ≠ 1) :
    IsZero ((E.page 2 le_rfl).X pq) :=
  hE pq (by rintro rfl; simp at h₀) (by rintro rfl; simp at h₁) (by rintro rfl; simp at h₀)
    (by rintro rfl; simp at h₁)

include V

/-- **`H^1 = 0`.** If `d_2 : E_2^{0,1} ⟶ E_2^{2,0}` is an isomorphism and `E` converges in
degree `1`, then `H^1 = 0`. -/
theorem isZero_abutment_one [IsIso ((E.page 2 le_rfl).d (0, 1) (2, 0))] (h : 1 ∈ I) :
    IsZero (H 1).X := by
  -- In `E_2^{-1,1} ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0}`, the object `E_2^{1,0}` vanishes,
  -- so `H^1 ⟶ E_2^{0,1}` is a monomorphism, and it is zero since `d_2` is a monomorphism.
  have hS := V.twoRows_exact (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 0) h
  have hz : IsZero ((E.page 2 le_rfl).X (0 + 1, 0)) := hE _ (by simp) (by simp) (by simp) (by simp)
  have : Mono (V.twoRowsFromAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 0) h) :=
    (ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).1 (hS.exact 1)
  have h0 : V.twoRowsFromAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 0) h = 0 := by
    rw [← cancel_mono ((E.page 2 le_rfl).d (0, 1) (2, 0)), zero_comp]
    exact V.twoRowsFromAbutment_d (isZero_page_two_X_of_ne_zero_of_ne_one hE) h (2, 0)
  rw [h0] at this
  exact IsZero.of_mono_zero (H (0 + 1)).X ((E.page 2 le_rfl).X (0, 1))

/-- **`H^2 = 0`.** If `d_2 : E_2^{0,1} ⟶ E_2^{2,0}` is an isomorphism and `E` converges in
degree `2`, then `H^2 = 0`. -/
theorem isZero_abutment_two [IsIso ((E.page 2 le_rfl).d (0, 1) (2, 0))] (h : 2 ∈ I) :
    IsZero (H 2).X := by
  -- In `E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2 ⟶ E_2^{1,1} ⟶ E_2^{3,0}`, the object `E_2^{1,1}` vanishes,
  -- so `E_2^{2,0} ⟶ H^2` is an epimorphism, and it is zero since `d_2` is an epimorphism.
  have h' : 1 + 1 ∈ I := h
  have hS := V.twoRows_exact (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 1) h'
  have hz : IsZero ((E.page 2 le_rfl).X (1, 1)) := hE _ (by simp) (by simp) (by simp) (by simp)
  have : Epi (V.twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 1) h') :=
    (ShortComplex.exact_iff_epi _ (hz.eq_of_tgt _ _)).1 (hS.exact 1)
  have h0 : V.twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 1) h' = 0 := by
    rw [← cancel_epi ((E.page 2 le_rfl).d (0, 1) (2, 0)), comp_zero]
    exact V.d_twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) h' (0, 1)
  rw [h0] at this
  exact IsZero.of_epi_zero ((E.page 2 le_rfl).X (1 + 1, 0)) (H (1 + 1)).X

/-- **`H^0 ≅ E_2^{0,0}`.** If `E` converges in degree `0`, then the edge map `E_2^{0,0} ⟶ H^0`
is an isomorphism. -/
theorem isIso_twoRowsToAbutment_zero (h : 0 ∈ I) :
    IsIso (V.twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := -1)
      (by simpa using h)) := by
  -- In `E_2^{-2,1} ⟶ E_2^{0,0} ⟶ H^0 ⟶ E_2^{-1,1} ⟶ E_2^{1,0}`, the objects `E_2^{-2,1}` and
  -- `E_2^{-1,1}` vanish.
  have hS := V.twoRows_exact (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := -1)
    (by simpa using h)
  have hz₀ : IsZero ((E.page 2 le_rfl).X (-1 - 1, 1)) :=
    hE _ (by simp) (by simp) (by simp) (by simp)
  have hz₁ : IsZero ((E.page 2 le_rfl).X (-1, 1)) := hE _ (by simp) (by simp) (by simp) (by simp)
  have : Mono (V.twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := -1)
      (by simpa using h)) :=
    (ShortComplex.exact_iff_mono _ (hz₀.eq_of_src _ _)).1 (hS.exact 0)
  have : Epi (V.twoRowsToAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := -1)
      (by simpa using h)) :=
    (ShortComplex.exact_iff_epi _ (hz₁.eq_of_tgt _ _)).1 (hS.exact 1)
  exact isIso_of_mono_of_epi _

/-- **`H^3 ≅ E_2^{2,1}`.** If `E` converges in degree `3`, then the edge map `H^3 ⟶ E_2^{2,1}`
is an isomorphism. -/
theorem isIso_twoRowsFromAbutment_three (h : 3 ∈ I) :
    IsIso (V.twoRowsFromAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 2) h) := by
  -- In `E_2^{1,1} ⟶ E_2^{3,0} ⟶ H^3 ⟶ E_2^{2,1} ⟶ E_2^{4,0}`, the objects `E_2^{3,0}` and
  -- `E_2^{4,0}` vanish.
  have hS := V.twoRows_exact (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 2) h
  have hz₀ : IsZero ((E.page 2 le_rfl).X (2 + 1, 0)) :=
    hE _ (by simp) (by simp) (by simp) (by simp)
  have hz₁ : IsZero ((E.page 2 le_rfl).X (2 + 2, 0)) :=
    hE _ (by simp) (by simp) (by simp) (by simp)
  have : Mono (V.twoRowsFromAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 2) h) :=
    (ShortComplex.exact_iff_mono _ (hz₀.eq_of_src _ _)).1 (hS.exact 1)
  have : Epi (V.twoRowsFromAbutment (isZero_page_two_X_of_ne_zero_of_ne_one hE) (n := 2) h) :=
    (ShortComplex.exact_iff_epi _ (hz₁.eq_of_tgt _ _)).1 (hS.exact 2)
  exact isIso_of_mono_of_epi _

end TauCeti.Examples.TwoRows
