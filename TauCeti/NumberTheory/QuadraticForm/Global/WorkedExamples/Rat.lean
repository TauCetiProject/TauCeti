/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.QuadraticForm.Global.FormInvariants
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.Quaternion.Ramification.Examples

/-!
# The negative-definite forms `⟨-1, …, -1⟩` over `ℚ`

The form `n⟨-1⟩ = ⟨-1, …, -1⟩` of rank `n` over `ℚ` has the system of local invariants
`(n, n · [-1], s, 0)`: its discriminant is `n` times the class of `-1`, its positive index at the
real place is `0`, and its Hasse sign at a finite place `v` is `(-1, -1)_v ^ C(n, 2)`, one symbol
for each pair of coefficients. The symbol `(-1, -1)_v` is `-1` exactly at the place above `2`,
since `-1` is a sum of two squares in `ℚ_p` for every odd prime `p` but not in `ℚ_2`: this is the
ramification of Hamilton's quaternions `ℍ[ℚ,-1,-1]`
(`TauCeti.QuaternionAlgebra.isRamifiedAtPrime_neg_one_neg_one_iff`). So the Hasse
sign is `(-1) ^ C(n, 2)` at the place above `2` and `1` at every other finite place.

The real Hasse sign of a form of negative index `n` is `(-1) ^ C(n, 2)` as well, so the two
potentially nontrivial signs cancel in the Hasse product, as the product formula requires. For
`n ≥ 1` the system is therefore admissible. In rank three it is `(3, [-1], s, 0)` with `s` equal
to `-1` exactly at `2`, which differs from the system `(3, [1], 1, 3)` of the sum of three squares
`⟨1, 1, 1⟩` (`QuadraticForm.globalInvariants_weightedSumSquares_one`) in every entry but the rank.

## Main results

* `TauCeti.NumberField.QuadraticForm.globalInvariants_weightedSumSquares_neg_one_rat`: the system
  of local invariants of `⟨-1, …, -1⟩` over `ℚ`.
* `TauCeti.NumberField.QuadraticForm.GlobalFormInvariants.isAdmissible_negativeDefinite_rat`: this
  system is admissible in every positive rank.

## References

* J.-P. Serre, *A Course in Arithmetic*, Springer (1973), Chapter III, §1.2, Theorem 1, and
  Chapter IV, §3.1.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 63:11 and 72:1.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap

namespace TauCeti.NumberField.QuadraticForm

/-- **The local invariants of `⟨-1, …, -1⟩` over `ℚ`.** The form `⟨-1, …, -1⟩` of rank `n` over
`ℚ` has discriminant `n` times the class of `-1`, Hasse sign `(-1) ^ C(n, 2)` at the place above
`2` and `1` at every other finite place, and positive index `0` at the real place. -/
theorem globalInvariants_weightedSumSquares_neg_one_rat (n : ℕ)
    (h : (weightedSumSquares ℚ fun _ : Fin n => (-1 : ℚ)).Nondegenerate) :
    _root_.QuadraticForm.globalInvariants (weightedSumSquares ℚ fun _ : Fin n => (-1 : ℚ)) h =
      { rank := n, discr := n • squareClass (-1),
        finiteHasse := fun v =>
          if (Rat.HeightOneSpectrum.primesEquiv v).val = 2 then (-1) ^ n.choose 2 else 1,
        realPositiveIndex := fun _ => 0 } := by
  have h' : (weightedSumSquares ℚ fun _ : Fin n => ((-1 : ℚˣ) : ℚ)).Nondegenerate := by
    simpa using h
  have hc := _root_.QuadraticForm.globalInvariants_weightedSumSquares_const n (-1) h'
  simp only [Units.val_neg, Units.val_one] at hc
  rw [hc]
  refine GlobalFormInvariants.ext rfl rfl ?_ ?_
  · funext v
    dsimp only
    -- `(-1, -1)_v = -1` exactly when `ℍ[ℚ,-1,-1]` is ramified at `v`, that is, at `2`.
    have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    have hram : QuaternionAlgebra.IsRamifiedAt (-1 : ℚˣ) (-1) v ↔
        (Rat.HeightOneSpectrum.primesEquiv v).val = 2 :=
      (QuaternionAlgebra.isRamifiedAtPrime_natGenerator_iff v).symm.trans
        ((QuaternionAlgebra.isRamifiedAtPrime_neg_one_neg_one_iff _).trans
          (by rw [Rat.HeightOneSpectrum.coe_primesEquiv]))
    split_ifs with hv
    · rw [QuaternionAlgebra.isRamifiedAt_def.mp (hram.mpr hv)]
    · rw [QuaternionAlgebra.not_isRamifiedAt_iff.mp (hram.not.mpr hv), one_pow]
  · funext w
    simp

namespace GlobalFormInvariants

/-- **The negative-definite systems over `ℚ` are admissible.** In every rank `n ≥ 1`, the system
over `ℚ` with discriminant `n` times the class of `-1`, Hasse sign `(-1) ^ C(n, 2)` at the place
above `2` and `1` at every other finite place, and positive index `0` at the real place is
admissible. It is the system of `⟨-1, …, -1⟩`. -/
theorem isAdmissible_negativeDefinite_rat {n : ℕ} (hn : 1 ≤ n) :
    (⟨n, n • squareClass (-1),
      fun v => if (Rat.HeightOneSpectrum.primesEquiv v).val = 2 then (-1) ^ n.choose 2 else 1,
      fun _ => 0⟩ : GlobalFormInvariants ℚ).IsAdmissible := by
  rw [← globalInvariants_weightedSumSquares_neg_one_rat n
    (nondegenerate_weightedSumSquares_iff.mpr fun _ => isRegular_iff_ne_zero.mpr (by norm_num))]
  exact _root_.QuadraticForm.isAdmissible_globalInvariants _ _ (by simpa using hn)

end GlobalFormInvariants

end TauCeti.NumberField.QuadraticForm
