/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.TwoColumns
public import TauCeti.Examples.Algebra.Homology.SpectralSequence.ZModFourComparison
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Check: two columns do not determine the abutment

Fix a total degree `n`. The cohomological spectral sequence with zero differentials, starting at
page `2`, with `ℤ/2` at the positions `(0, n)` and `(1, n − 1)` and zero elsewhere
(`twoPointE₂ n`, the spectral sequence
`TauCeti.Examples.ZModFourComparison.twoPointSpectralSequence n` from page `2`), lives in the two
columns `p = 0, 1`. Rebasing the strong convergences
`TauCeti.Examples.ZModFourComparison.zmodFourStrongConvergence` and
`TauCeti.Examples.ZModFourComparison.kleinStrongConvergence` to page `2`, it converges in degree
`n` to `ℤ/4` with `F^0 = ℤ/4`, `F^1 = 2ℤ/4ℤ`, `F^2 = 0` (`zmodFourConvergence n`) and to
`ℤ/2 ⊕ ℤ/2` with `F^1` the first summand (`kleinConvergence n`). In both cases the two-column
short exact sequence `0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 H^n ⟶ 0` has both ends
`ℤ/2 = E_2^{1,n-1} = E_2^{0,n}` (`nonempty_isos_twoColumns`), but the middle terms `ℤ/4` and
`ℤ/2 ⊕ ℤ/2` are not isomorphic (`TauCeti.Examples.ZModFourFiltration.not_nonempty_iso`): the
page `2` determines the abutment only up to extension. In particular the two-column short exact
sequence for `ℤ/4` does not split (`not_nonempty_splitting_zmodFour`): a splitting would make
`ℤ/4` the biproduct of its ends `ℤ/2`, which is `ℤ/2 ⊕ ℤ/2`.
-/

@[expose] public section

open CategoryTheory Limits Opposite FilteredObject SpectralSequence
  TauCeti.Examples.ZModFourFiltration TauCeti.Examples.ZModFourComparison

namespace TauCeti.Examples.TwoColumns

/-- The cohomological spectral sequence, from page `2`, with zero differentials and with `ℤ/2` at
`(0, n)` and `(1, n − 1)` on every page, every other object zero: `twoPointSpectralSequence n`
rebased to the page `2`. -/
noncomputable abbrev twoPointE₂ (n : ℤ) :
    SpectralSequence (ModuleCat.{0} ℤ) (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  (twoPointSpectralSequence n).fromPage 2

/-- `twoPointE₂ n` lives in the columns `p = 0` and `p = 1`. -/
lemma isZero_twoPointE₂ (n : ℤ) (pq : ℤ × ℤ) (h₀ : pq.1 ≠ 0) (h₁ : pq.1 ≠ 1) :
    IsZero (((twoPointE₂ n).page 2).X pq) := by
  rw [fromPage_page, ofZeroDifferentials_page]
  exact isZero_twoPointObj fun h ↦ h.2.elim h₀ h₁

/-- `twoPointE₂ n`, converging in degree `n` to `ℤ/4` with `F^1 = 2ℤ/4ℤ`: the strong convergence
`zmodFourStrongConvergence n` rebased to the page `2`. -/
noncomputable def zmodFourConvergence (n : ℤ) :
    (twoPointE₂ n).Convergence (BidegreeAssignment.cohomological 2) {n}
      (fun _ ↦ zmodFourFiltration) :=
  -- `Convergence.fromPage` produces a convergence for `(cohomological 1).fromPage 2`, which is
  -- `cohomological 2` by definition: both are exposed and have the same fields.
  (zmodFourStrongConvergence n).toConvergence.fromPage 2 (by lia)

/-- `twoPointE₂ n`, converging in degree `n` to `ℤ/2 ⊕ ℤ/2` with `F^1` the first summand: the
strong convergence `kleinStrongConvergence n` rebased to the page `2`. -/
noncomputable def kleinConvergence (n : ℤ) :
    (twoPointE₂ n).Convergence (BidegreeAssignment.cohomological 2) {n}
      (fun _ ↦ kleinFiltration) :=
  -- As in `zmodFourConvergence`, `(cohomological 1).fromPage 2` is `cohomological 2`.
  (kleinStrongConvergence n).toConvergence.fromPage 2 (by lia)

/-- The object `ℤ/2` of `twoPointE₂ n` at `(1, n − 1)`. -/
lemma page_two_X_one (n : ℤ) :
    ((twoPointE₂ n).page 2).X (1, n - 1) = ModuleCat.of ℤ (ZMod 2) := by
  rw [fromPage_page, ofZeroDifferentials_page]
  exact twoPointObj_of_isTwoPoint ⟨by simp, Or.inr rfl⟩

/-- The object `ℤ/2` of `twoPointE₂ n` at `(0, n)`. -/
lemma page_two_X_zero (n : ℤ) :
    ((twoPointE₂ n).page 2).X (0, n) = ModuleCat.of ℤ (ZMod 2) := by
  rw [fromPage_page, ofZeroDifferentials_page]
  exact twoPointObj_of_isTwoPoint ⟨by simp, Or.inl rfl⟩

/-- **Two columns, the ends.** For both abutments, the two-column short exact sequence
`0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 H^n ⟶ 0` has both ends `ℤ/2`. -/
theorem nonempty_isos_twoColumns (n : ℤ) :
    Nonempty ((ShortComplex.cokernelSequence (zmodFourFiltration.stepι (op 1))).X₁ ≅
      ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((ShortComplex.cokernelSequence (zmodFourFiltration.stepι (op 1))).X₃ ≅
      ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((ShortComplex.cokernelSequence (kleinFiltration.stepι (op 1))).X₁ ≅
      ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((ShortComplex.cokernelSequence (kleinFiltration.stepι (op 1))).X₃ ≅
      ModuleCat.of ℤ (ZMod 2)) := by
  have hn : n ∈ ({n} : Set ℤ) := Set.mem_singleton n
  -- The two-column results with `p₀ = 0`, whose second column is `0 + 1`.
  have hE (pq : ℤ × ℤ) (h₀ : pq.1 ≠ 0) (h₁ : pq.1 ≠ 0 + 1) :=
    isZero_twoPointE₂ n pq h₀ (by rwa [zero_add] at h₁)
  have e₁ := (zmodFourConvergence n).twoColumnsX₁Iso 0 hE hn
  have e₃ := (zmodFourConvergence n).twoColumnsX₃Iso 0 hE hn
  have e₁' := (kleinConvergence n).twoColumnsX₁Iso 0 hE hn
  have e₃' := (kleinConvergence n).twoColumnsX₃Iso 0 hE hn
  rw [zero_add] at e₁ e₃ e₁' e₃'
  rw [sub_zero] at e₃ e₃'
  exact ⟨⟨e₁ ≪≫ eqToIso (page_two_X_one n)⟩, ⟨e₃ ≪≫ eqToIso (page_two_X_zero n)⟩,
    ⟨e₁' ≪≫ eqToIso (page_two_X_one n)⟩, ⟨e₃' ≪≫ eqToIso (page_two_X_zero n)⟩⟩

/-- **Two columns, no splitting.** The two-column short exact sequence
`0 ⟶ F^1 H^n ⟶ H^n ⟶ H^n / F^1 H^n ⟶ 0` for the abutment `ℤ/4` of `twoPointE₂ n`
(`zmodFourConvergence n`) does not split: a splitting would give `ℤ/4 ≅ ℤ/2 ⊞ ℤ/2`, and the
biproduct `ℤ/2 ⊞ ℤ/2` of `ℤ`-modules is `ℤ/2 ⊕ ℤ/2`, which is not `ℤ/4`. -/
theorem not_nonempty_splitting_zmodFour :
    ¬ Nonempty (ShortComplex.cokernelSequence (zmodFourFiltration.stepι (op 1))).Splitting := by
  rintro ⟨s⟩
  -- The ends are `ℤ/2` by the two-column isomorphisms, in any total degree.
  obtain ⟨⟨e₁⟩, ⟨e₃⟩, -⟩ := nonempty_isos_twoColumns 0
  -- The composite ends in `ModuleCat.of ℤ (ZMod 2 × ZMod 2)`, which is the underlying object
  -- `kleinFiltration.X` of the `ofSubmodules` filtration by definition.
  exact not_nonempty_iso ⟨s.isoBinaryBiproduct ≪≫ biprod.mapIso e₁ e₃ ≪≫
    ModuleCat.biprodIsoProd _ _⟩

end TauCeti.Examples.TwoColumns
