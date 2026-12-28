/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Probability.RiffleShuffle.Basic
import TauCeti.Combinatorics.Enumerative.PPartition.Chain

/-!
# The Bayer–Diaconis formula

The `q`-shuffle of `n` cards gives a permutation `w` the mass `C(q + n - 1 - d, n) / qⁿ`, where `d`
is the number of descents of `w⁻¹` (`TauCeti.Probability.riffleShuffle_singleton` and its real
form `TauCeti.Probability.riffleShuffle_real_singleton`). The mass of `w` is the number of words
`i : Fin n → Fin q` with standardization `w`, divided by `qⁿ`, and that number is
`C(q + n - 1 - d, n)` by `Tuple.card_filter_standardize_eq`.

The formula depends on `w` only through the number of descents of `w⁻¹`, one less than the number
of rising sequences of the arrangement `w`. For instance, the `2`-shuffle of three cards gives the
identity the mass `C(4, 3) / 8 = 1 / 2`, each of the four permutations whose inverse has one descent
the mass `C(3, 3) / 8 = 1 / 8`, and the reversal the mass `0`. For `q = 0` and `n ≥ 1` both sides
vanish, the `0`-shuffle being the zero measure.

## Main results

* `TauCeti.Probability.riffleShuffle_singleton`: the Bayer–Diaconis formula, in `ℝ≥0∞`.
* `TauCeti.Probability.riffleShuffle_real_singleton`: the Bayer–Diaconis formula, in `ℝ`.

## References

* D. Bayer and P. Diaconis, *Trailing the dovetail shuffle to its lair*, Annals of Applied
  Probability 2 (1992), 294–313.
* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479–491, the display following
  Theorem 2.1.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- **The Bayer–Diaconis formula.** The `q`-shuffle of `n` cards gives a permutation `w` the mass
`C(q + n - 1 - d, n) / qⁿ`, where `d` is the number of descents of `w⁻¹`. -/
theorem riffleShuffle_singleton (q : ℕ) (w : Equiv.Perm (Fin n)) :
    riffleShuffle q n {w} =
      ((q + n - 1 - #(TauCeti.descentSet ⇑w⁻¹)).choose n : ℝ≥0∞) / (q : ℝ≥0∞) ^ n := by
  rw [riffleShuffle_apply q (measurableSet_singleton w)]
  simp only [Set.mem_singleton_iff]
  rw [Tuple.card_filter_standardize_eq (Fin q) w, Fintype.card_fin]

/-- **The Bayer–Diaconis formula**, for the real-valued mass: the `q`-shuffle of `n` cards gives a
permutation `w` the probability `C(q + n - 1 - d, n) / qⁿ`, where `d` is the number of descents of
`w⁻¹`. -/
theorem riffleShuffle_real_singleton (q : ℕ) (w : Equiv.Perm (Fin n)) :
    (riffleShuffle q n).real {w} =
      ((q + n - 1 - #(TauCeti.descentSet ⇑w⁻¹)).choose n : ℝ) / (q : ℝ) ^ n := by
  rw [measureReal_def, riffleShuffle_singleton, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end TauCeti.Probability
