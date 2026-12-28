/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic

/-!
# A finite obstruction invisible over `ℝ`

The ternary form `q = ⟨1, 1, -3⟩` over `ℚ`, that is `x² + y² - 3z²`, is indefinite: it is
isotropic over `ℝ`, where `(√3, 0, 1)` is a zero. It is anisotropic over `ℚ_3`, because
`3` is not a sum of two squares in `ℚ_3`: the Hilbert symbol `(-1, 3)_3` is `-1`, the residue
`-1` being a nonsquare modulo `3`. Since an isotropic vector over `ℚ` would remain isotropic over
`ℚ_3`, the form is anisotropic over `ℚ`.

At every real place `q` is isometric to `⟨1, 1, -1⟩`, which is isotropic over `ℚ`. So the two
forms have the same rank and the same signature at every real place but are not isometric over
`ℚ`: real signatures alone do not classify forms over a number field, and isotropy at the real
places does not imply global isotropy. The obstruction is visible at the finite place `3`.

More precisely, `⟨1, 1, -3⟩` is anisotropic at exactly two finite places of `ℚ`, those above `2`
and `3`. These are the finite places at which the Hilbert symbol `(-1, 3)` is `-1`; at every other
prime both `-1` and `3` are units of odd residue characteristic, and the form is isotropic there.

## Main results

All in the namespace `TauCeti.NumberField.QuadraticForm`:

* `not_anisotropic_sumTwoSquaresSubThreeSq_atRealPlace`: `⟨1, 1, -3⟩` is isotropic at every real
  place of `ℚ`.
* `anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff`: `⟨1, 1, -3⟩` is anisotropic at the
  finite place above `p` exactly when `p` is `2` or `3`.
* `anisotropic_sumTwoSquaresSubThreeSq`: `⟨1, 1, -3⟩` is anisotropic over `ℚ`.
* `equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace`,
  `not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq`: `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` are
  isometric at every real place but not over `ℚ`.
* `not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atFinitePlace`: they are not
  isometric at the finite places above `2` and `3`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1 and Chapter IV, §3.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §66.
-/

public section
noncomputable section

open IsDedekindDomain NumberField QuadraticMap

namespace TauCeti.NumberField.QuadraticForm

/-- The ternary form `⟨1, 1, -3⟩` over `ℚ`, isotropic over `ℝ` and anisotropic over `ℚ_3`. -/
def sumTwoSquaresSubThreeSq : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
  weightedSumSquares ℚ ![1, 1, -3]

/-- The value of `⟨1, 1, -3⟩` at `(x, y, z)` is `x² + y² - 3z²`. -/
@[simp]
theorem sumTwoSquaresSubThreeSq_apply (x : Fin 3 → ℚ) :
    sumTwoSquaresSubThreeSq x = x 0 ^ 2 + x 1 ^ 2 - 3 * x 2 ^ 2 := by
  simp [sumTwoSquaresSubThreeSq, weightedSumSquares_apply, Fin.sum_univ_three, pow_two]
  ring

/-- The ternary form `⟨1, 1, -1⟩` over `ℚ`, isotropic over `ℚ` and isometric to `⟨1, 1, -3⟩` at
every real place. -/
def sumTwoSquaresSubSq : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
  weightedSumSquares ℚ ![1, 1, -1]

/-- `sumTwoSquaresSubSq` is the diagonal form `⟨1, 1, -1⟩`. -/
theorem sumTwoSquaresSubSq_def : sumTwoSquaresSubSq = weightedSumSquares ℚ ![(1 : ℚ), 1, -1] := by
  ext x
  simp [sumTwoSquaresSubSq, weightedSumSquares_apply, Fin.sum_univ_three]

/-- The value of `⟨1, 1, -1⟩` at `(x, y, z)` is `x² + y² - z²`. -/
@[simp]
theorem sumTwoSquaresSubSq_apply (x : Fin 3 → ℚ) :
    sumTwoSquaresSubSq x = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
  simp [sumTwoSquaresSubSq, weightedSumSquares_apply, Fin.sum_univ_three, pow_two]
  ring

/-- `⟨1, 1, -1⟩` is nondegenerate. -/
theorem nondegenerate_sumTwoSquaresSubSq : sumTwoSquaresSubSq.Nondegenerate := by
  rw [sumTwoSquaresSubSq_def]
  exact nondegenerate_weightedSumSquares_iff.mpr fun i =>
    isRegular_iff_ne_zero.mpr (by fin_cases i <;> simp)

/-- The form `⟨1, 1, -1⟩` is isotropic over `ℚ`: `(1, 0, 1)` is a zero. -/
theorem not_anisotropic_sumTwoSquaresSubSq : ¬ sumTwoSquaresSubSq.Anisotropic := fun h => by
  simpa using congrFun (h ![1, 0, 1] (by simp)) 0

/-- `⟨1, 1, -3⟩` is nondegenerate. -/
theorem nondegenerate_sumTwoSquaresSubThreeSq : sumTwoSquaresSubThreeSq.Nondegenerate :=
  nondegenerate_weightedSumSquares_iff.mpr fun i =>
    isRegular_iff_ne_zero.mpr (by fin_cases i <;> simp)

/-- The form `⟨1, 1, -3⟩` is isotropic at every real place of `ℚ`: `(√3, 0, 1)` is a zero. -/
theorem not_anisotropic_sumTwoSquaresSubThreeSq_atRealPlace
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
    ¬ (sumTwoSquaresSubThreeSq.atRealPlace w).Anisotropic := by
  intro _
  have he : (sumTwoSquaresSubThreeSq.atRealPlace w).IsometryEquiv
      (weightedSumSquares ℝ fun i =>
        InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) :=
    _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -3]
  have hcoeff : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) = ![(1 : ℝ), 1, -3] := by
    funext i
    fin_cases i <;> simp
  rw [(QuadraticMap.Equivalent.anisotropic_iff ⟨he⟩), hcoeff]
  intro h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := h ![Real.sqrt 3, 0, 1] (by
    simp [weightedSumSquares_apply, Fin.sum_univ_three, ← pow_two, h3])
  simpa using congrFun h0 2

open _root_.QuadraticForm in
/-- **The anisotropic finite places of `⟨1, 1, -3⟩`.** The form `⟨1, 1, -3⟩` is anisotropic at the
finite place of `ℚ` above a prime `p` exactly when `p` is `2` or `3`: these are the places where
the Hilbert symbol `(-1, 3)` is `-1`. -/
theorem anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    (sumTwoSquaresSubThreeSq.atFinitePlace v).Anisotropic ↔
      (Rat.HeightOneSpectrum.primesEquiv v).val = 2 ∨
        (Rat.HeightOneSpectrum.primesEquiv v).val = 3 := by
  have hq : sumTwoSquaresSubThreeSq = weightedSumSquares ℚ ![1, -((-1 : ℚˣ) : ℚ),
      -((Units.mk0 ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.2 three_ne_zero) : ℚˣ) : ℚ)] := by
    ext x
    simp [sumTwoSquaresSubThreeSq, weightedSumSquares_apply, Fin.sum_univ_three]
  rw [← hilbertSymbol_unitAtFinitePlace_neg_one_natCast_eq_neg_one_iff Nat.prime_three rfl,
    ← Int.units_ne_iff_eq_neg, hq, ← not_iff_not, not_not,
    not_anisotropic_atFinitePlace_weightedSumSquares_one_neg_neg_iff_hilbertSymbol_eq_one]

/-- The form `⟨1, 1, -3⟩` is anisotropic over `ℚ`: an isotropic vector would remain isotropic in
the completion at `3`. -/
theorem anisotropic_sumTwoSquaresSubThreeSq : sumTwoSquaresSubThreeSq.Anisotropic := by
  by_contra h
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
  have hv : Rat.HeightOneSpectrum.primesEquiv v = (⟨3, Nat.prime_three⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply _ _
  exact ((_root_.QuadraticForm.isLocallyIsotropic_iff _).mp
    (_root_.QuadraticForm.isLocallyIsotropic_of_not_anisotropic _ h)).1 v
    ((anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff v).mpr (Or.inr (by rw [hv])))

/-- At every real place, `⟨1, 1, -3⟩` is isometric to `⟨1, 1, -1⟩`. -/
theorem equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
    (sumTwoSquaresSubThreeSq.atRealPlace w).Equivalent (sumTwoSquaresSubSq.atRealPlace w) := by
  intro _
  have he₁ : (sumTwoSquaresSubThreeSq.atRealPlace w).IsometryEquiv
      (weightedSumSquares ℝ fun i =>
        InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) :=
    _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -3]
  have he₂ := _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -1]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hcoeff₁ : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) =
      fun i => ((![1, 1, -Units.mk0 3 h3] : Fin 3 → ℝˣ) i : ℝ) := by
    funext i
    fin_cases i <;> simp
  have hcoeff₂ : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -1] i)) =
      fun i => ((![1, 1, -1] : Fin 3 → ℝˣ) i : ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [hcoeff₁] at he₁
  rw [hcoeff₂] at he₂
  refine (Equivalent.trans ⟨he₁⟩ ?_).trans ⟨he₂.symm⟩
  rw [← weightedSumSquares_units, ← weightedSumSquares_units]
  refine equivalent_weightedSumSquares_of_isSquare_div fun i => ?_
  fin_cases i
  · simp
  · simp
  · refine ⟨Units.mk0 (Real.sqrt 3) (by positivity), Units.ext ?_⟩
    simp [← pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` are not isometric over `ℚ`, although they are isometric at every
real place: the second is isotropic and the first is not. -/
theorem not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq :
    ¬ sumTwoSquaresSubThreeSq.Equivalent sumTwoSquaresSubSq := fun h =>
  not_anisotropic_sumTwoSquaresSubSq (h.anisotropic_iff.mp anisotropic_sumTwoSquaresSubThreeSq)

/-- At the finite places of `ℚ` above `2` and `3`, the forms `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` are not
isometric: there the first is anisotropic and the second is not. -/
theorem not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atFinitePlace
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).val = 2 ∨
      (Rat.HeightOneSpectrum.primesEquiv v).val = 3) :
    ¬ (sumTwoSquaresSubThreeSq.atFinitePlace v).Equivalent (sumTwoSquaresSubSq.atFinitePlace v) :=
  fun h => ((_root_.QuadraticForm.isLocallyIsotropic_iff _).mp
    (_root_.QuadraticForm.isLocallyIsotropic_of_not_anisotropic _
      not_anisotropic_sumTwoSquaresSubSq)).1 v
    (h.anisotropic_iff.mp ((anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff v).mpr hv))

end TauCeti.NumberField.QuadraticForm
