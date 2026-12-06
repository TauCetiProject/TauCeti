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

In every degree `n`, no differential leaves the bottom row or enters the left column, so the
limit page is a quotient of `E_2^{n,0}` and a subobject of `E_2^{0,n}`. This gives the edge
morphisms `E_2^{n,0} ↠ E_∞^{n,0} ≅ F^n H^n ↪ H^n`
(`CategoryTheory.SpectralSequence.Convergence.toAbutmentOfFirstQuadrant`) and
`H^n ↠ H^n / F^1 H^n ≅ E_∞^{0,n} ↪ E_2^{0,n}`
(`CategoryTheory.SpectralSequence.Convergence.fromAbutmentOfFirstQuadrant`), through the
identifications `E_∞^{n,0} ≅ F^n H^n`
(`CategoryTheory.SpectralSequence.Convergence.limitPageIsoStepOfFirstQuadrant`) and
`H^n / F^1 H^n ≅ E_∞^{0,n}`
(`CategoryTheory.SpectralSequence.Convergence.cokernelStepOneIsoLimitPageOfFirstQuadrant`).

In low degrees only the page `2` matters. The position `(1, 0)` stabilises from the page `2`, so
`E_2^{1,0} ≅ F^1 H^1`; the position `(0, 1)` stabilises from the page `3`, and `E_3^{0,1}` is the
kernel of `d_2 : E_2^{0,1} ⟶ E_2^{2,0}`, so `H^1 / F^1 H^1 ≅ E_3^{0,1} ↪ E_2^{0,1}`; and the
position `(2, 0)` stabilises from the page `3`, where `E_3^{2,0}` is the cokernel of the same
`d_2`, so `E_2^{2,0} ↠ E_3^{2,0} ≅ F^2 H^2 ↪ H^2`. Splicing these gives the five-term exact
sequence `0 ⟶ E_2^{1,0} ⟶ H^1 ⟶ E_2^{0,1} ⟶ E_2^{2,0} ⟶ H^2`
(`CategoryTheory.SpectralSequence.Convergence.fiveTerm_exact` and
`CategoryTheory.SpectralSequence.Convergence.mono_fiveTermToAbutmentOne`). Its edge maps are
the edge morphisms above, taken in degrees `1` and `2`
(`Convergence.toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentOne`,
`Convergence.toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentTwo`,
`Convergence.fromAbutmentOfFirstQuadrant_eq_fiveTermFromAbutmentOne`).

## Main declarations

* `CategoryTheory.SpectralSequence.WeakConvergence.grIsoPageXOfFirstQuadrant`: `gr^p H^n` is the
  object at `(p, n - p)` of every page `s > max p (n - p + 1)`.
* `CategoryTheory.SpectralSequence.Convergence.step_zero_eq_top_of_firstQuadrant`,
  `CategoryTheory.SpectralSequence.Convergence.step_add_one_eq_bot_of_firstQuadrant`: the abutment
  filtration in degree `n` is `H^n = F^0 ⊇ F^{n+1} = 0`.
* `CategoryTheory.SpectralSequence.Convergence.toAbutmentOfFirstQuadrant`,
  `CategoryTheory.SpectralSequence.Convergence.fromAbutmentOfFirstQuadrant`: the edge morphisms
  `E_2^{n,0} ⟶ H^n` with image `F^n H^n` and `H^n ⟶ E_2^{0,n}` with kernel `F^1 H^n`, in every
  degree `n`; in degrees `1` and `2` they are the five-term edge maps below.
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

section Edges

variable {n : ℤ} (hn : n ∈ I)

include V hn

/-- The identification `E_∞^{n,0} ≅ F^n H^n` in a first-quadrant spectral sequence converging in
degree `n`: the comparison isomorphism `E_∞^{n,0} ≅ gr^n H^n` of the convergence, and
`F^{n+1} H^n = 0`. -/
noncomputable def limitPageIsoStepOfFirstQuadrant :
    letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
    E.limitPage (n, 0) ≅ (H n).filtration.obj (op n) :=
  letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
  V.comparison (n, 0) (by simpa using hn) ≪≫ (FilteredObject.gr n).mapIso (eqToIso (by simp)) ≪≫
    (H n).grIsoOfStepEqBot n (V.step_add_one_eq_bot_of_firstQuadrant hE hn)

/-- `limitPageIsoStepOfFirstQuadrant` is the comparison isomorphism of the convergence, followed by
`FilteredObject.grIsoOfStepEqBot`. -/
theorem limitPageIsoStepOfFirstQuadrant_def :
    letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
    V.limitPageIsoStepOfFirstQuadrant hE hn =
      V.comparison (n, 0) (by simpa using hn) ≪≫
        (FilteredObject.gr n).mapIso (eqToIso (by simp)) ≪≫
        (H n).grIsoOfStepEqBot n (V.step_add_one_eq_bot_of_firstQuadrant hE hn) :=
  (rfl)

/-- **The edge map from the bottom row.** In a first-quadrant spectral sequence converging in
degree `n`, the composite `E_2^{n,0} ↠ E_∞^{n,0} ≅ F^n H^n ↪ H^n`: no differential leaves
`(n, 0)` (`pageXToLimitPage`), and `limitPageIsoStepOfFirstQuadrant`. -/
noncomputable def toAbutmentOfFirstQuadrant : (E.page 2 le_rfl).X (n, 0) ⟶ (H n).X :=
  letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
  E.pageXToLimitPage (n, 0) (fun r hr ↦ E.page_dFrom_eq_zero_of_firstQuadrant hE n r hr) ≫
    (V.limitPageIsoStepOfFirstQuadrant hE hn).hom ≫ (H n).stepι (op n)

/-- `toAbutmentOfFirstQuadrant` is `pageXToLimitPage`, followed by
`limitPageIsoStepOfFirstQuadrant` and the inclusion of `F^n H^n`. -/
theorem toAbutmentOfFirstQuadrant_def :
    letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
    V.toAbutmentOfFirstQuadrant hE hn =
      E.pageXToLimitPage (n, 0) (fun r hr ↦ E.page_dFrom_eq_zero_of_firstQuadrant hE n r hr) ≫
        (V.limitPageIsoStepOfFirstQuadrant hE hn).hom ≫ (H n).stepι (op n) :=
  (rfl)

/-- `toAbutmentOfFirstQuadrant` lands in `F^n H^n`: followed by the projection onto
`H^n / F^n H^n`, it is zero. -/
@[reassoc (attr := simp)]
lemma toAbutmentOfFirstQuadrant_cokernel_π :
    V.toAbutmentOfFirstQuadrant hE hn ≫ cokernel.π ((H n).stepι (op n)) = 0 := by
  simp [toAbutmentOfFirstQuadrant_def]

/-- A differential of the page `2` arriving at `(n, 0)`, followed by `toAbutmentOfFirstQuadrant`,
is zero. -/
@[reassoc (attr := simp)]
lemma d_toAbutmentOfFirstQuadrant (pq : ℤ × ℤ) :
    (E.page 2 le_rfl).d pq (n, 0) ≫ V.toAbutmentOfFirstQuadrant hE hn = 0 := by
  simp [toAbutmentOfFirstQuadrant_def]

/-- The image of `toAbutmentOfFirstQuadrant` is `F^n H^n`: the sequence
`E_2^{n,0} ⟶ H^n ⟶ H^n / F^n H^n` is exact. -/
theorem exact_toAbutmentOfFirstQuadrant :
    (ShortComplex.mk (V.toAbutmentOfFirstQuadrant hE hn) (cokernel.π ((H n).stepι (op n)))
      (V.toAbutmentOfFirstQuadrant_cokernel_π hE hn)).Exact :=
  letI := V.hasLimitPageAt (n, 0) (by simpa using hn)
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _
    (E.pageXToLimitPage (n, 0) (fun r hr ↦ E.page_dFrom_eq_zero_of_firstQuadrant hE n r hr) ≫
      (V.limitPageIsoStepOfFirstQuadrant hE hn).hom) _ _ (𝟙 _)
    ((V.toAbutmentOfFirstQuadrant_def hE hn).trans (Category.assoc _ _ _).symm)
    (Category.comp_id _).symm _ (ShortComplex.cokernelSequence_exact _)

/-- The identification `H^n / F^1 H^n ≅ E_∞^{0,n}` in a first-quadrant spectral sequence
converging in degree `n`: `F^0 H^n = H^n`, and the comparison isomorphism `E_∞^{0,n} ≅ gr^0 H^n`
of the convergence. -/
noncomputable def cokernelStepOneIsoLimitPageOfFirstQuadrant :
    letI := V.hasLimitPageAt (0, n) (by simpa using hn)
    cokernel ((H n).stepι (op 1)) ≅ E.limitPage (0, n) :=
  letI := V.hasLimitPageAt (0, n) (by simpa using hn)
  ((H n).grIsoOfStepEqTop 0 (V.step_zero_eq_top_of_firstQuadrant hE hn)).symm ≪≫
    (FilteredObject.gr 0).mapIso (eqToIso (by simp)) ≪≫
    (V.comparison (0, n) (by simpa using hn)).symm

/-- `cokernelStepOneIsoLimitPageOfFirstQuadrant` is the inverse of
`FilteredObject.grIsoOfStepEqTop`, followed by the inverse of the comparison isomorphism of the
convergence. -/
theorem cokernelStepOneIsoLimitPageOfFirstQuadrant_def :
    letI := V.hasLimitPageAt (0, n) (by simpa using hn)
    V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hn =
      ((H n).grIsoOfStepEqTop 0 (V.step_zero_eq_top_of_firstQuadrant hE hn)).symm ≪≫
        (FilteredObject.gr 0).mapIso (eqToIso (by simp)) ≪≫
        (V.comparison (0, n) (by simpa using hn)).symm :=
  (rfl)

/-- **The edge map to the left column.** In a first-quadrant spectral sequence converging in
degree `n`, the composite `H^n ↠ H^n / F^1 H^n ≅ E_∞^{0,n} ↪ E_2^{0,n}`:
`cokernelStepOneIsoLimitPageOfFirstQuadrant`, and no differential enters `(0, n)`
(`limitPageToPageX`). -/
noncomputable def fromAbutmentOfFirstQuadrant : (H n).X ⟶ (E.page 2 le_rfl).X (0, n) :=
  letI := V.hasLimitPageAt (0, n) (by simpa using hn)
  cokernel.π ((H n).stepι (op 1)) ≫ (V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hn).hom ≫
    E.limitPageToPageX (0, n) (fun r hr ↦ E.page_dTo_eq_zero_of_firstQuadrant hE n r hr)

/-- `fromAbutmentOfFirstQuadrant` is the projection onto `H^n / F^1 H^n`, followed by
`cokernelStepOneIsoLimitPageOfFirstQuadrant` and `limitPageToPageX`. -/
theorem fromAbutmentOfFirstQuadrant_def :
    letI := V.hasLimitPageAt (0, n) (by simpa using hn)
    V.fromAbutmentOfFirstQuadrant hE hn =
      cokernel.π ((H n).stepι (op 1)) ≫ (V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hn).hom ≫
        E.limitPageToPageX (0, n) (fun r hr ↦ E.page_dTo_eq_zero_of_firstQuadrant hE n r hr) :=
  (rfl)

/-- `fromAbutmentOfFirstQuadrant` vanishes on `F^1 H^n`. -/
@[reassoc (attr := simp)]
lemma stepι_fromAbutmentOfFirstQuadrant :
    (H n).stepι (op 1) ≫ V.fromAbutmentOfFirstQuadrant hE hn = 0 := by
  simp [fromAbutmentOfFirstQuadrant_def]

/-- `fromAbutmentOfFirstQuadrant`, followed by a differential of the page `2` leaving `(0, n)`, is
zero. -/
@[reassoc (attr := simp)]
lemma fromAbutmentOfFirstQuadrant_d (pq : ℤ × ℤ) :
    V.fromAbutmentOfFirstQuadrant hE hn ≫ (E.page 2 le_rfl).d (0, n) pq = 0 := by
  simp [fromAbutmentOfFirstQuadrant_def]

/-- The kernel of `fromAbutmentOfFirstQuadrant` is `F^1 H^n`: the sequence
`F^1 H^n ⟶ H^n ⟶ E_2^{0,n}` is exact. -/
theorem exact_fromAbutmentOfFirstQuadrant :
    (ShortComplex.mk ((H n).stepι (op 1)) (V.fromAbutmentOfFirstQuadrant hE hn)
      (V.stepι_fromAbutmentOfFirstQuadrant hE hn)).Exact :=
  letI := V.hasLimitPageAt (0, n) (by simpa using hn)
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _
    ((V.cokernelStepOneIsoLimitPageOfFirstQuadrant hE hn).hom ≫
      E.limitPageToPageX (0, n) (fun r hr ↦ E.page_dTo_eq_zero_of_firstQuadrant hE n r hr))
    (Category.id_comp _).symm (V.fromAbutmentOfFirstQuadrant_def hE hn) _
    (ShortComplex.cokernelSequence_exact _)

/-- In a positive degree `n`, `toAbutmentOfFirstQuadrant` followed by `fromAbutmentOfFirstQuadrant`
is zero: the image `F^n H^n` of the first lies in the kernel `F^1 H^n` of the second. -/
@[reassoc (attr := simp)]
lemma toAbutmentOfFirstQuadrant_fromAbutmentOfFirstQuadrant (hn₁ : 1 ≤ n) :
    V.toAbutmentOfFirstQuadrant hE hn ≫ V.fromAbutmentOfFirstQuadrant hE hn = 0 := by
  rw [toAbutmentOfFirstQuadrant_def, ← (H n).stepMap_stepι (homOfLE hn₁).op]
  simp only [Category.assoc, stepι_fromAbutmentOfFirstQuadrant, comp_zero]

end Edges

section EdgesInLowDegrees

include V

/-- In degree `1`, `toAbutmentOfFirstQuadrant` is the five-term edge map
`fiveTermToAbutmentOne`. -/
theorem toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentOne (h₁ : 1 ∈ I) :
    V.toAbutmentOfFirstQuadrant hE h₁ = V.fiveTermToAbutmentOne hE h₁ := by
  let := V.hasLimitPageAt (1, 0) (by simpa using h₁)
  rw [toAbutmentOfFirstQuadrant_def, E.pageXToLimitPage_eq_limitPageIsoPageX_inv (1, 0) _
    (E.stabilisesAt_of_firstQuadrant hE (1, 0) 2 le_rfl (max_lt (by norm_num) (by norm_num))),
    fiveTermToAbutmentOne_def, pageTwoIsoStepOne_def,
    WeakConvergence.grIsoPageXOfFirstQuadrant_def, WeakConvergence.grIsoPageXOfStabilisesAt_def,
    limitPageIsoStepOfFirstQuadrant_def]
  -- Both sides are the same composite of isomorphisms, bracketed differently. Its objects agree
  -- only after unfolding the bidegree assignment, so `simp` and `rw` cannot rebracket it.
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))

/-- In degree `2`, `toAbutmentOfFirstQuadrant` is the five-term edge map
`fiveTermToAbutmentTwo`. -/
theorem toAbutmentOfFirstQuadrant_eq_fiveTermToAbutmentTwo (h₂ : 2 ∈ I) :
    V.toAbutmentOfFirstQuadrant hE h₂ = V.fiveTermToAbutmentTwo hE h₂ := by
  let := V.hasLimitPageAt (2, 0) (by simpa using h₂)
  rw [toAbutmentOfFirstQuadrant_def,
    E.pageXToLimitPage_eq_pageXToNextPageX_limitPageIsoPageX_inv (2, 0) _ 3 (by norm_num)
      (E.stabilisesAt_of_firstQuadrant hE (2, 0) 3 (by norm_num)
        (max_lt (by norm_num) (by norm_num)))
      (ComplexShape.next_eq' _ (ComplexShape.up'_rel_two (p' := 4) (q' := -1) (by lia) (by lia))),
    fiveTermToAbutmentTwo_def, pageThreeIsoStepTwo_def,
    WeakConvergence.grIsoPageXOfFirstQuadrant_def, WeakConvergence.grIsoPageXOfStabilisesAt_def,
    limitPageIsoStepOfFirstQuadrant_def]
  -- Both sides are the same composite of isomorphisms, bracketed differently. Its objects agree
  -- only after unfolding the bidegree assignment, so `simp` and `rw` cannot rebracket it.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))))

/-- In degree `1`, `fromAbutmentOfFirstQuadrant` is the five-term edge map
`fiveTermFromAbutmentOne`. -/
theorem fromAbutmentOfFirstQuadrant_eq_fiveTermFromAbutmentOne (h₁ : 1 ∈ I) :
    V.fromAbutmentOfFirstQuadrant hE h₁ = V.fiveTermFromAbutmentOne hE h₁ := by
  let := V.hasLimitPageAt (0, 1) (by simpa using h₁)
  rw [fromAbutmentOfFirstQuadrant_def,
    E.limitPageToPageX_eq_limitPageIsoPageX_hom_nextPageXToPageX (0, 1) _ 3 (by norm_num)
      (E.stabilisesAt_of_firstQuadrant hE (0, 1) 3 (by norm_num)
        (max_lt (by norm_num) (by norm_num)))
      (ComplexShape.prev_eq' _ (ComplexShape.up'_rel_two (p := -2) (q := 2) (by lia) (by lia))),
    fiveTermFromAbutmentOne_def, cokernelStepOneIsoPageThree_def,
    WeakConvergence.grIsoPageXOfFirstQuadrant_def, WeakConvergence.grIsoPageXOfStabilisesAt_def,
    cokernelStepOneIsoLimitPageOfFirstQuadrant_def]
  -- Both sides are the same composite of isomorphisms, bracketed differently. Its objects agree
  -- only after unfolding the bidegree assignment, so `simp` and `rw` cannot rebracket it.
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

end EdgesInLowDegrees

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
