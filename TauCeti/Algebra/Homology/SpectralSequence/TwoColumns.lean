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
# Converging spectral sequences with two columns

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the columns `p = p₀` and `p = p₀ + 1`. Then `E` degenerates at the page `2`
(`CategoryTheory.SpectralSequence.degeneratesAt_two_of_twoColumns`).

If `E` converges in degree `n` to a filtered object `H n`, with the cohomological bidegree
assignment, the graded pieces `gr^p H^n` vanish for `p ∉ {p₀, p₀ + 1}`, so the filtration is
`H^n = F^{p₀} ⊇ F^{p₀+1} ⊇ F^{p₀+2} = 0`. The short exact sequence
`0 ⟶ F^{p₀+1} H^n ⟶ H^n ⟶ H^n / F^{p₀+1} ⟶ 0` (`TauCeti.cokernelSequence_shortExact` of the
inclusion `F^{p₀+1} H^n ⟶ H^n`) then reads `0 ⟶ E_2^{p₀+1,n-p₀-1} ⟶ H^n ⟶ E_2^{p₀,n-p₀} ⟶ 0`,
through `CategoryTheory.SpectralSequence.Convergence.twoColumnsX₁Iso` and
`CategoryTheory.SpectralSequence.Convergence.twoColumnsX₃Iso`.

## Main declarations

* `CategoryTheory.SpectralSequence.Convergence.step_eq_top_of_twoColumns`,
  `CategoryTheory.SpectralSequence.Convergence.step_add_two_eq_bot_of_twoColumns`: the abutment
  filtration is `H^n = F^{p₀} ⊇ F^{p₀+1} ⊇ F^{p₀+2} = 0`.
* `CategoryTheory.SpectralSequence.Convergence.twoColumnsX₁Iso`,
  `CategoryTheory.SpectralSequence.Convergence.twoColumnsX₃Iso`: the identifications
  `F^{p₀+1} H^n ≅ E_2^{p₀+1,n-p₀-1}` and `H^n / F^{p₀+1} H^n ≅ E_2^{p₀,n-p₀}`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2,
  the exercise on spectral sequences with two columns.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]
  {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

namespace WeakConvergence

variable (V : E.WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I H) (p₀ : ℤ)
  -- The page index proof is written out as `le_rfl`: elaborated by the default tactic, it would
  -- become an auxiliary proof private to this module in the types of the definitions below.
  (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ p₀ → pq.1 ≠ p₀ + 1 → IsZero ((E.page 2 le_rfl).X pq))
  {n : ℤ} (hn : n ∈ I)

include V hE hn

/-- `WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(p, n - p)`, where the
spectral sequence degenerates by `degeneratesAt_two_of_twoColumns`. -/
private noncomputable def grIsoPageTwoXOfTwoColumns (p : ℤ) :
    (FilteredObject.gr p).obj (H n) ≅ (E.page 2 le_rfl).X (p, n - p) :=
  (FilteredObject.gr p).mapIso (eqToIso (by
      simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
    V.grIsoPageXOfStabilisesAt (p, n - p)
      (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel] using hn)
      2 le_rfl ((E.degeneratesAt_two_of_twoColumns p₀ hE).stabilisesAt _)

/-- In a weakly converging two-column spectral sequence, the graded pieces `gr^p H^n` vanish
outside `p ∈ {p₀, p₀ + 1}`. -/
lemma isZero_gr_of_twoColumns (p : ℤ) (hp₀ : p ≠ p₀) (hp₁ : p ≠ p₀ + 1) :
    IsZero ((FilteredObject.gr p).obj (H n)) :=
  (hE (p, n - p) hp₀ hp₁).of_iso (V.grIsoPageTwoXOfTwoColumns p₀ hE hn p)

end WeakConvergence

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H) (p₀ : ℤ)
  -- As in the `WeakConvergence` section, the page index proof is written out as `le_rfl`.
  (hE : ∀ pq : ℤ × ℤ, pq.1 ≠ p₀ → pq.1 ≠ p₀ + 1 → IsZero ((E.page 2 le_rfl).X pq))
  {n : ℤ} (hn : n ∈ I)

include V hE hn

/-- In a converging two-column spectral sequence, the step `F^{p₀} H^n` is the whole abutment. -/
lemma step_eq_top_of_twoColumns : (H n).step (op p₀) = ⊤ :=
  (V.isExhaustive n hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoColumns p₀ hE hn p (by lia) (by lia)

/-- In a converging two-column spectral sequence, the step `F^{p₀+2} H^n` is zero. -/
lemma step_add_two_eq_bot_of_twoColumns : (H n).step (op (p₀ + 2)) = ⊥ :=
  (V.isSeparated n hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoColumns p₀ hE hn p (by lia) (by lia)

/-- **Two columns, the subobject.** In a converging two-column spectral sequence, the step
`F^{p₀+1} H^n` is the object `E_2^{p₀+1,n-p₀-1}` of the page `2`. -/
noncomputable def twoColumnsX₁Iso :
    (ShortComplex.cokernelSequence ((H n).stepι (op (p₀ + 1)))).X₁ ≅
      (E.page 2 le_rfl).X (p₀ + 1, n - (p₀ + 1)) :=
  eqToIso (ShortComplex.cokernelSequence_X₁ _) ≪≫
    ((H n).grIsoOfStepEqBot (p₀ + 1) (by
      rw [add_assoc, one_add_one_eq_two]
      exact V.step_add_two_eq_bot_of_twoColumns p₀ hE hn)).symm ≪≫
    V.toWeakConvergence.grIsoPageTwoXOfTwoColumns p₀ hE hn (p₀ + 1)

/-- `twoColumnsX₁Iso` is the inverse of `FilteredObject.grIsoOfStepEqBot` followed by
`WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(p₀ + 1, n - (p₀ + 1))`. -/
theorem twoColumnsX₁Iso_def :
    V.twoColumnsX₁Iso p₀ hE hn =
      eqToIso (ShortComplex.cokernelSequence_X₁ _) ≪≫
        ((H n).grIsoOfStepEqBot (p₀ + 1) (by
          rw [add_assoc, one_add_one_eq_two]
          exact V.step_add_two_eq_bot_of_twoColumns p₀ hE hn)).symm ≪≫
        (FilteredObject.gr (p₀ + 1)).mapIso (eqToIso (by
          simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
        V.grIsoPageXOfStabilisesAt (p₀ + 1, n - (p₀ + 1))
          (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel] using hn)
          2 le_rfl ((E.degeneratesAt_two_of_twoColumns p₀ hE).stabilisesAt _) :=
  (rfl)

/-- **Two columns, the quotient.** In a converging two-column spectral sequence, the quotient
`H^n / F^{p₀+1} H^n` is the object `E_2^{p₀,n-p₀}` of the page `2`. -/
noncomputable def twoColumnsX₃Iso :
    (ShortComplex.cokernelSequence ((H n).stepι (op (p₀ + 1)))).X₃ ≅
      (E.page 2 le_rfl).X (p₀, n - p₀) :=
  eqToIso (ShortComplex.cokernelSequence_X₃ _) ≪≫
    ((H n).grIsoOfStepEqTop p₀ (V.step_eq_top_of_twoColumns p₀ hE hn)).symm ≪≫
    V.toWeakConvergence.grIsoPageTwoXOfTwoColumns p₀ hE hn p₀

/-- `twoColumnsX₃Iso` is the inverse of `FilteredObject.grIsoOfStepEqTop` followed by
`WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(p₀, n - p₀)`. -/
theorem twoColumnsX₃Iso_def :
    V.twoColumnsX₃Iso p₀ hE hn =
      eqToIso (ShortComplex.cokernelSequence_X₃ _) ≪≫
        ((H n).grIsoOfStepEqTop p₀ (V.step_eq_top_of_twoColumns p₀ hE hn)).symm ≪≫
        (FilteredObject.gr p₀).mapIso (eqToIso (by
          simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
        V.grIsoPageXOfStabilisesAt (p₀, n - p₀)
          (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel] using hn)
          2 le_rfl ((E.degeneratesAt_two_of_twoColumns p₀ hE).stabilisesAt _) :=
  (rfl)

end Convergence

end CategoryTheory.SpectralSequence
