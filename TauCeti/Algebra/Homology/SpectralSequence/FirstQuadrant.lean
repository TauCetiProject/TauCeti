/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.Algebra.Homology.SpectralSequence.Bounded
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.NextPage
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# The five-term exact sequence of a first-quadrant spectral sequence

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
unless `p ≥ 0` and `q ≥ 0`. If `E` converges weakly in degree `n` to a filtered object `H n`, with
the cohomological bidegree assignment, the graded piece `gr^p H^n` is the object of a late enough
page at `(p, n - p)` (`CategoryTheory.SpectralSequence.WeakConvergence.grIsoPageXOfFirstQuadrant`),
so it vanishes unless `0 ≤ p ≤ n`
(`CategoryTheory.SpectralSequence.WeakConvergence.isZero_gr_of_firstQuadrant`). With convergence,
the filtration is `H^n = F^0 ⊇ ⋯ ⊇ F^{n+1} = 0`.

In low degrees only the page `2` matters. The position `(1, 0)` stabilises from the page `2`, so
`E_2^{1,0} ≅ F^1 H^1`; the position `(0, 1)` stabilises from the page `3`, and `E_3^{0,1}` is the
kernel of `d_2 : E_2^{0,1} ⟶ E_2^{2,0}`, so `H^1 / F^1 H^1 ≅ E_3^{0,1} ↪ E_2^{0,1}`; and the
position `(2, 0)` stabilises from the page `3`, where `E_3^{2,0}` is the cokernel of the same
`d_2`, so `E_2^{2,0} ↠ E_3^{2,0} ≅ F^2 H^2 ↪ H^2`. Splicing these gives the five-term exact
sequence `0 ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2`
(`CategoryTheory.SpectralSequence.Convergence.fiveTerm_exact` and
`CategoryTheory.SpectralSequence.Convergence.mono_fiveTermToAbutmentOne`).

## Main declarations

* `CategoryTheory.SpectralSequence.WeakConvergence.grIsoPageXOfFirstQuadrant`: `gr^p H^n` is the
  object at `(p, n - p)` of every page `s > max p (n - p + 1)`.
* `CategoryTheory.SpectralSequence.Convergence.step_zero_eq_top_of_firstQuadrant`,
  `CategoryTheory.SpectralSequence.Convergence.step_add_one_eq_bot_of_firstQuadrant`: the abutment
  filtration in degree `n` is `H^n = F^0 ⊇ F^{n+1} = 0`.
* `CategoryTheory.SpectralSequence.Convergence.fiveTermToAbutmentOne`,
  `CategoryTheory.SpectralSequence.Convergence.fiveTermFromAbutmentOne` and
  `CategoryTheory.SpectralSequence.Convergence.fiveTermToAbutmentTwo`: the edge maps
  `E_2^{1,0} ≅ F^1 H^1 ↪ H^1`, `H^1 ↠ H^1 / F^1 H^1 ≅ E_3^{0,1} ↪ E_2^{0,1}` and
  `E_2^{2,0} ↠ E_3^{2,0} ≅ F^2 H^2 ↪ H^2`.
* `CategoryTheory.SpectralSequence.Convergence.fiveTerm_exact`: the exact sequence
  `E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2`, whose first map is a monomorphism.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.2.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2}
  (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2 le_rfl).X pq))

include hE

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

namespace WeakConvergence

variable (V : E.WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ}
  (hn : n ∈ I)

include V hn

/-- In a first-quadrant spectral sequence converging weakly in degree `n`, the graded piece
`gr^p H^n` is the object at `pq = (p, n - p)` of every page `s > max p (n - p + 1)`, from which
the spectral sequence stabilises at `pq` (`stabilisesAt_of_firstQuadrant`). -/
noncomputable def grIsoPageXOfFirstQuadrant (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 = n) (s : ℤ)
    (hs : 2 ≤ s) (hps : max pq.1 (pq.2 + 1) < s) :
    (FilteredObject.gr pq.1).obj (H n) ≅ (E.page s hs).X pq :=
  (FilteredObject.gr pq.1).mapIso (eqToIso (by
      rw [TauCeti.BidegreeAssignment.cohomological_deg, hpq])) ≪≫
    V.grIsoPageXOfStabilisesAt pq (by rwa [TauCeti.BidegreeAssignment.cohomological_deg, hpq])
      s hs (E.stabilisesAt_of_firstQuadrant hE pq s hs hps)

/-- `grIsoPageXOfFirstQuadrant` is `WeakConvergence.grIsoPageXOfStabilisesAt` after identifying
`H n` with `H (p + (n - p))`. -/
theorem grIsoPageXOfFirstQuadrant_def (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 = n) (s : ℤ)
    (hs : 2 ≤ s) (hps : max pq.1 (pq.2 + 1) < s) :
    V.grIsoPageXOfFirstQuadrant hE hn pq hpq s hs hps =
      (FilteredObject.gr pq.1).mapIso (eqToIso (by
          rw [TauCeti.BidegreeAssignment.cohomological_deg, hpq])) ≪≫
        V.grIsoPageXOfStabilisesAt pq
          (by rwa [TauCeti.BidegreeAssignment.cohomological_deg, hpq])
          s hs (E.stabilisesAt_of_firstQuadrant hE pq s hs hps) :=
  (rfl)

/-- In a first-quadrant spectral sequence converging weakly in degree `n`, the graded piece
`gr^p H^n` vanishes unless `0 ≤ p ≤ n`. -/
lemma isZero_gr_of_firstQuadrant (p : ℤ) (hp : p < 0 ∨ n < p) :
    IsZero ((FilteredObject.gr p).obj (H n)) :=
  (E.isZero_page_X_of_le le_rfl (hE (p, n - p) (by simp only; lia))
    (max 2 (max p (n - p + 1) + 1)) (le_max_left _ _)).of_iso
    (V.grIsoPageXOfFirstQuadrant hE hn (p, n - p) (by simp) _ (le_max_left _ _)
      ((lt_add_one _).trans_le (le_max_right _ _)))

end WeakConvergence

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H)

section Steps

variable {n : ℤ} (hn : n ∈ I)

include V hn

/-- In a first-quadrant spectral sequence converging in degree `n`, the step `F^0 H^n` is the whole
abutment. -/
lemma step_zero_eq_top_of_firstQuadrant : (H n).step (op 0) = ⊤ :=
  (V.isExhaustive _ hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_firstQuadrant hE hn p (Or.inl hp)

/-- In a first-quadrant spectral sequence converging in degree `n`, the step `F^{n+1} H^n` is
zero. -/
lemma step_add_one_eq_bot_of_firstQuadrant : (H n).step (op (n + 1)) = ⊥ :=
  (V.isSeparated _ hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_firstQuadrant hE hn p (Or.inr (by lia))

end Steps

section DegreeOne

variable (h₁ : 1 ∈ I)

include V h₁

/-- The identification `E_2^{1,0} ≅ F^1 H^1` in a first-quadrant spectral sequence converging in
degree `1`: the position `(1, 0)` stabilises from the page `2`, and `F^2 H^1 = 0`. -/
noncomputable def pageTwoIsoStepOne :
    (E.page 2 le_rfl).X (1, 0) ≅ (H 1).filtration.obj (op 1) :=
  (V.grIsoPageXOfFirstQuadrant hE h₁ (1, 0) (by norm_num) 2 le_rfl
      (max_lt (by norm_num) (by norm_num))).symm ≪≫
    (H 1).grIsoOfStepEqBot 1 (V.step_add_one_eq_bot_of_firstQuadrant hE h₁)

/-- `pageTwoIsoStepOne` is the inverse of `WeakConvergence.grIsoPageXOfFirstQuadrant` at `(1, 0)`
followed by `FilteredObject.grIsoOfStepEqBot`. -/
theorem pageTwoIsoStepOne_def :
    V.pageTwoIsoStepOne hE h₁ =
      (V.grIsoPageXOfFirstQuadrant hE h₁ (1, 0) (by norm_num) 2 le_rfl
          (max_lt (by norm_num) (by norm_num))).symm ≪≫
        (H 1).grIsoOfStepEqBot 1 (V.step_add_one_eq_bot_of_firstQuadrant hE h₁) :=
  (rfl)

/-- The identification `H^1 / F^1 H^1 ≅ E_3^{0,1}` in a first-quadrant spectral sequence
converging in degree `1`: `F^0 H^1 = H^1`, and the position `(0, 1)` stabilises from the
page `3`. -/
noncomputable def cokernelStepOneIsoPageThree :
    cokernel ((H 1).stepι (op 1)) ≅ (E.page 3).X (0, 1) :=
  ((H 1).grIsoOfStepEqTop 0 (V.step_zero_eq_top_of_firstQuadrant hE h₁)).symm ≪≫
    V.grIsoPageXOfFirstQuadrant hE h₁ (0, 1) (by norm_num) 3 (by norm_num)
      (max_lt (by norm_num) (by norm_num))

/-- `cokernelStepOneIsoPageThree` is the inverse of `FilteredObject.grIsoOfStepEqTop` followed by
`WeakConvergence.grIsoPageXOfFirstQuadrant` at `(0, 1)`. -/
theorem cokernelStepOneIsoPageThree_def :
    V.cokernelStepOneIsoPageThree hE h₁ =
      ((H 1).grIsoOfStepEqTop 0 (V.step_zero_eq_top_of_firstQuadrant hE h₁)).symm ≪≫
        V.grIsoPageXOfFirstQuadrant hE h₁ (0, 1) (by norm_num) 3 (by norm_num)
          (max_lt (by norm_num) (by norm_num)) :=
  (rfl)

/-- **The edge map `E_2^{1,0} ⟶ H^1`.** In a first-quadrant spectral sequence converging in
degree `1`, the composite `E_2^{1,0} ≅ F^1 H^1 ↪ H^1`. -/
noncomputable def fiveTermToAbutmentOne : (E.page 2 le_rfl).X (1, 0) ⟶ (H 1).X :=
  (V.pageTwoIsoStepOne hE h₁).hom ≫ (H 1).stepι (op 1)

/-- `fiveTermToAbutmentOne` is `pageTwoIsoStepOne` followed by the inclusion of `F^1 H^1`. -/
theorem fiveTermToAbutmentOne_def :
    V.fiveTermToAbutmentOne hE h₁ = (V.pageTwoIsoStepOne hE h₁).hom ≫ (H 1).stepι (op 1) :=
  (rfl)

instance mono_fiveTermToAbutmentOne : Mono (V.fiveTermToAbutmentOne hE h₁) := by
  rw [fiveTermToAbutmentOne_def]
  infer_instance

/-- **The edge map `H^1 ⟶ E_2^{0,1}`.** In a first-quadrant spectral sequence converging in
degree `1`, the composite `H^1 ↠ H^1 / F^1 H^1 ≅ E_3^{0,1} ↪ E_2^{0,1}`. -/
noncomputable def fiveTermFromAbutmentOne : (H 1).X ⟶ (E.page 2 le_rfl).X (0, 1) :=
  cokernel.π ((H 1).stepι (op 1)) ≫ (V.cokernelStepOneIsoPageThree hE h₁).hom ≫
    E.nextPageXToPageX 2 3 (by lia) le_rfl (pq₀ := (-2, 2)) (pq := (0, 1))
      (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE (-2, 2) (Or.inl (by norm_num))).eq_of_src _ _)

/-- `fiveTermFromAbutmentOne` is the projection onto `H^1 / F^1 H^1` followed by
`cokernelStepOneIsoPageThree` and `nextPageXToPageX` from the page `3` to the page `2`. -/
theorem fiveTermFromAbutmentOne_def :
    V.fiveTermFromAbutmentOne hE h₁ =
      cokernel.π ((H 1).stepι (op 1)) ≫ (V.cokernelStepOneIsoPageThree hE h₁).hom ≫
        E.nextPageXToPageX 2 3 (by lia) le_rfl (pq₀ := (-2, 2)) (pq := (0, 1))
          (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
          ((hE (-2, 2) (Or.inl (by norm_num))).eq_of_src _ _) :=
  (rfl)

/-- `fiveTermToAbutmentOne` followed by `fiveTermFromAbutmentOne` is zero. -/
@[reassoc (attr := simp)]
lemma fiveTermToAbutmentOne_fiveTermFromAbutmentOne :
    V.fiveTermToAbutmentOne hE h₁ ≫ V.fiveTermFromAbutmentOne hE h₁ = 0 := by
  simp [fiveTermToAbutmentOne_def, fiveTermFromAbutmentOne_def]

/-- `fiveTermFromAbutmentOne`, followed by a differential of the page `2` leaving `(0, 1)`, is
zero. -/
@[reassoc (attr := simp)]
lemma fiveTermFromAbutmentOne_d (pq : ℤ × ℤ) :
    V.fiveTermFromAbutmentOne hE h₁ ≫ (E.page 2 le_rfl).d (0, 1) pq = 0 := by
  simp [fiveTermFromAbutmentOne_def]

end DegreeOne

section DegreeTwo

variable (h₂ : 2 ∈ I)

include V h₂

/-- The identification `E_3^{2,0} ≅ F^2 H^2` in a first-quadrant spectral sequence converging in
degree `2`: the position `(2, 0)` stabilises from the page `3`, and `F^3 H^2 = 0`. -/
noncomputable def pageThreeIsoStepTwo :
    (E.page 3).X (2, 0) ≅ (H 2).filtration.obj (op 2) :=
  (V.grIsoPageXOfFirstQuadrant hE h₂ (2, 0) (by norm_num) 3 (by norm_num)
      (max_lt (by norm_num) (by norm_num))).symm ≪≫
    (H 2).grIsoOfStepEqBot 2 (V.step_add_one_eq_bot_of_firstQuadrant hE h₂)

/-- `pageThreeIsoStepTwo` is the inverse of `WeakConvergence.grIsoPageXOfFirstQuadrant` at
`(2, 0)` followed by `FilteredObject.grIsoOfStepEqBot`. -/
theorem pageThreeIsoStepTwo_def :
    V.pageThreeIsoStepTwo hE h₂ =
      (V.grIsoPageXOfFirstQuadrant hE h₂ (2, 0) (by norm_num) 3 (by norm_num)
          (max_lt (by norm_num) (by norm_num))).symm ≪≫
        (H 2).grIsoOfStepEqBot 2 (V.step_add_one_eq_bot_of_firstQuadrant hE h₂) :=
  (rfl)

/-- **The edge map `E_2^{2,0} ⟶ H^2`.** In a first-quadrant spectral sequence converging in
degree `2`, the composite `E_2^{2,0} ↠ E_3^{2,0} ≅ F^2 H^2 ↪ H^2`. -/
noncomputable def fiveTermToAbutmentTwo : (E.page 2 le_rfl).X (2, 0) ⟶ (H 2).X :=
  E.pageXToNextPageX 2 3 (by lia) le_rfl (pq := (2, 0)) (pq' := (4, -1))
      (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
      ((hE (4, -1) (Or.inr (by norm_num))).eq_of_tgt _ _) ≫
    (V.pageThreeIsoStepTwo hE h₂).hom ≫ (H 2).stepι (op 2)

/-- `fiveTermToAbutmentTwo` is `pageXToNextPageX` from the page `2` to the page `3`, followed by
`pageThreeIsoStepTwo` and the inclusion of `F^2 H^2`. -/
theorem fiveTermToAbutmentTwo_def :
    V.fiveTermToAbutmentTwo hE h₂ =
      E.pageXToNextPageX 2 3 (by lia) le_rfl (pq := (2, 0)) (pq' := (4, -1))
          (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
          ((hE (4, -1) (Or.inr (by norm_num))).eq_of_tgt _ _) ≫
        (V.pageThreeIsoStepTwo hE h₂).hom ≫ (H 2).stepι (op 2) :=
  (rfl)

/-- A differential of the page `2` arriving at `(2, 0)`, followed by `fiveTermToAbutmentTwo`, is
zero. -/
@[reassoc (attr := simp)]
lemma d_fiveTermToAbutmentTwo (pq : ℤ × ℤ) :
    (E.page 2 le_rfl).d pq (2, 0) ≫ V.fiveTermToAbutmentTwo hE h₂ = 0 := by
  simp [fiveTermToAbutmentTwo_def]

end DegreeTwo

/-- **The five-term exact sequence.** In a cohomological spectral sequence whose page `2` vanishes
unless `p ≥ 0` and `q ≥ 0`, converging in degrees `1` and `2`, the sequence
`E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2` of the edge maps and `d_2` is exact. Its first map
is a monomorphism (`mono_fiveTermToAbutmentOne`), so
`0 ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2` is exact. -/
theorem fiveTerm_exact (h₁ : 1 ∈ I) (h₂ : 2 ∈ I) :
    (ComposableArrows.mk₄ (V.fiveTermToAbutmentOne hE h₁) (V.fiveTermFromAbutmentOne hE h₁)
      ((E.page 2 le_rfl).d (0, 1) (2, 0)) (V.fiveTermToAbutmentTwo hE h₂)).Exact := by
  have h₃ := E.exact_nextPageXToPageX_d 2 3 (by lia) le_rfl (pq₀ := (-2, 2)) (pq := (0, 1))
    (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
    ((hE (-2, 2) (Or.inl (by norm_num))).eq_of_src _ _)
    (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (p' := 2) (q' := 0) (by lia) (by lia)))
  have h₄ := E.exact_d_pageXToNextPageX 2 3 (by lia) le_rfl (pq := (2, 0)) (pq' := (4, -1))
    (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (by lia) (by lia)))
    ((hE (4, -1) (Or.inr (by norm_num))).eq_of_tgt _ _)
    (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (p := 0) (q := 1) (by lia) (by lia)))
  exact ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
    (V.fiveTermToAbutmentOne_fiveTermFromAbutmentOne hE h₁)
    (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ _
      (V.fiveTermToAbutmentOne_def hE h₁)
      (V.fiveTermFromAbutmentOne_def hE h₁) _ (ShortComplex.cokernelSequence_exact _)))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.fiveTermFromAbutmentOne_d hE h₁ _)
      (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _)
        ((V.fiveTermFromAbutmentOne_def hE h₁).trans (Category.assoc _ _ _).symm)
        (Category.comp_id _).symm _ h₃))
      (ComposableArrows.exact₂_mk _ (V.d_fiveTermToAbutmentTwo hE h₂ _)
        (ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _
          (Category.id_comp _).symm (V.fiveTermToAbutmentTwo_def hE h₂) _ h₄)))

end Convergence

end CategoryTheory.SpectralSequence
