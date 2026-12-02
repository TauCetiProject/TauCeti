/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.TwoColumns
public import TauCeti.Examples.Algebra.Homology.SpectralSequence.ZModFourComparison

/-!
# Check: two columns do not determine the abutment

Fix a total degree `n`. The cohomological spectral sequence with zero differentials, starting at
page `2`, with `ℤ/2` at the positions `(0, n)` and `(1, n − 1)` and zero elsewhere
(`twoPointE₂ n`), lives in the two columns `p = 0, 1`. It converges in degree `n` to `ℤ/4` with
`F^0 = ℤ/4`, `F^1 = 2ℤ/4ℤ`, `F^2 = 0` (`zmodFourConvergence n`) and to `ℤ/2 ⊕ ℤ/2` with `F^1`
the first summand (`kleinConvergence n`). In both cases the two-column short exact sequence
`0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 H^n ⟶ 0` has both ends `ℤ/2 = E_2^{1,n-1} = E_2^{0,n}`, but the
middle terms `ℤ/4` and `ℤ/2 ⊕ ℤ/2` are not isomorphic: the page `2` determines the abutment only
up to extension.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence TauCeti.Examples.ZModFourFiltration
  TauCeti.Examples.ZModFourComparison

namespace TauCeti.Examples.TwoColumns

/-- The cohomological spectral sequence, from page `2`, with zero differentials and with `ℤ/2` at
`(0, n)` and `(1, n − 1)` on every page, every other object zero. -/
noncomputable abbrev twoPointE₂ (n : ℤ) :
    SpectralSequence (ModuleCat.{0} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  ofZeroDifferentials _ 2 (twoPointObj n)

/-- `twoPointE₂ n` lives in the columns `p = 0` and `p = 1`. -/
lemma isZero_twoPointE₂ (n : ℤ) (pq : ℤ × ℤ) (h₀ : pq.1 ≠ 0) (h₁ : pq.1 ≠ 1) :
    IsZero (((twoPointE₂ n).page 2).X pq) :=
  isZero_twoPointObj fun h ↦ h.2.elim h₀ h₁

/-- `twoPointE₂ n` converges in degree `n` to every finitely filtered object whose graded pieces
are `ℤ/2` in degrees `0` and `1` and zero otherwise. -/
noncomputable def convergence (n : ℤ) (F : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ)
    (hF : F.IsFinite)
    (h₀₁ : ∀ p, p = 0 ∨ p = 1 → Nonempty ((gr p).obj F ≅ ModuleCat.of ℤ (ZMod 2)))
    (hz : ∀ p, ¬ (p = 0 ∨ p = 1) → IsZero ((gr p).obj F)) :
    (twoPointE₂ n).Convergence (BidegreeAssignment.cohomological 2) {n} (fun _ ↦ F) where
  hasLimitPageAt pq _ := inferInstance
  comparison pq h :=
    if hpq : pq.1 = 0 ∨ pq.1 = 1 then
      limitPageIsoOfZeroDifferentials (twoPointObj n) pq ≪≫
        eqToIso (twoPointObj_of_isTwoPoint ⟨by simpa using h, hpq⟩) ≪≫
        (h₀₁ pq.1 hpq).some.symm
    else
      IsZero.iso (isZero_limitPage_of_isZero_page_X _ pq 2 le_rfl
        (isZero_twoPointObj fun h' ↦ hpq h'.2)) (hz pq.1 hpq)
  isZero_gr m _ s h := (h ⟨(s, m - s), rfl, by simp⟩).elim
  isExhaustive _ _ := hF.isExhaustive
  isSeparated _ _ := hF.isSeparated

/-- `twoPointE₂ n`, converging in degree `n` to `ℤ/4` with `F^1 = 2ℤ/4ℤ`. -/
noncomputable def zmodFourConvergence (n : ℤ) :
    (twoPointE₂ n).Convergence (BidegreeAssignment.cohomological 2) {n}
      (fun _ ↦ zmodFourFiltration) :=
  convergence n _ isFinite_zmodFourFiltration (fun _ ↦ nonempty_gr_zmodFour_iso)
    fun _ ↦ isZero_gr_zmodFour

/-- `twoPointE₂ n`, converging in degree `n` to `ℤ/2 ⊕ ℤ/2` with `F^1` the first summand. -/
noncomputable def kleinConvergence (n : ℤ) :
    (twoPointE₂ n).Convergence (BidegreeAssignment.cohomological 2) {n}
      (fun _ ↦ kleinFiltration) :=
  convergence n _ isFinite_kleinFiltration (fun _ ↦ nonempty_gr_klein_iso)
    fun _ ↦ isZero_gr_klein

/-- The object `ℤ/2` of `twoPointE₂ n` at `(1, n − 1)`. -/
lemma page_two_X_one (n : ℤ) :
    ((twoPointE₂ n).page 2).X (1, n - 1) = ModuleCat.of ℤ (ZMod 2) :=
  twoPointObj_of_isTwoPoint ⟨by simp, Or.inr rfl⟩

/-- The object `ℤ/2` of `twoPointE₂ n` at `(0, n)`. -/
lemma page_two_X_zero (n : ℤ) :
    ((twoPointE₂ n).page 2).X (0, n) = ModuleCat.of ℤ (ZMod 2) :=
  twoPointObj_of_isTwoPoint ⟨by simp, Or.inl rfl⟩

/-- **Two columns, the ends.** For both abutments, the two-column short exact sequence
`0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 H^n ⟶ 0` has both ends `ℤ/2`. -/
theorem nonempty_isos_twoColumns (n : ℤ) :
    Nonempty ((zmodFourFiltration.stepShortComplex 1).X₁ ≅ ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((zmodFourFiltration.stepShortComplex 1).X₃ ≅ ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((kleinFiltration.stepShortComplex 1).X₁ ≅ ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((kleinFiltration.stepShortComplex 1).X₃ ≅ ModuleCat.of ℤ (ZMod 2)) :=
  ⟨⟨(zmodFourConvergence n).twoColumnsIsoX₁ (isZero_twoPointE₂ n) rfl ≪≫
      eqToIso (page_two_X_one n)⟩,
    ⟨(zmodFourConvergence n).twoColumnsIsoX₃ (isZero_twoPointE₂ n) rfl ≪≫
      eqToIso (page_two_X_zero n)⟩,
    ⟨(kleinConvergence n).twoColumnsIsoX₁ (isZero_twoPointE₂ n) rfl ≪≫
      eqToIso (page_two_X_one n)⟩,
    ⟨(kleinConvergence n).twoColumnsIsoX₃ (isZero_twoPointE₂ n) rfl ≪≫
      eqToIso (page_two_X_zero n)⟩⟩

/-- **Two columns, the middle.** The middle terms `ℤ/4` and `ℤ/2 ⊕ ℤ/2` of the two short exact
sequences are not isomorphic, although the pages agree. -/
theorem not_nonempty_iso_X₂ :
    ¬ Nonempty ((zmodFourFiltration.stepShortComplex 1).X₂ ≅
      (kleinFiltration.stepShortComplex 1).X₂) :=
  not_nonempty_iso

end TauCeti.Examples.TwoColumns
