/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.ResidueOverN

/-!
# The conjugate of the finite adele `y / N`

Let `E` be a CM field and `y / N` the finite adele `TauCeti.residueOverN P N y`, supported on a
finite set `P` of finite places. Its conjugate vanishes at every place whose conjugate is not in
`P`, and at the conjugate of a place `w` of `P` it is `y_w / N`, since `y_w / N` is rational.

## Main results

* `TauCeti.star_residueOverN_apply_of_notMem`: the conjugate vanishes off the conjugates of `P`.
* `TauCeti.star_residueOverN_apply_conjPlace`: its value at the conjugate of a place of `P`.

## Provenance

Adapted from `New.residueOverN` in
`grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

/-- The conjugate of `y / N` vanishes at every place whose conjugate is not in `P`. -/
@[simp]
theorem star_residueOverN_apply_of_notMem (y : P → ZMod N) {v : HeightOneSpectrum (𝓞 E)}
    (hv : HeightOneSpectrum.conjPlace v ∉ P) : star (residueOverN P N y) v = 0 := by
  rw [star_apply_eq_adicCompletionCongr (w := HeightOneSpectrum.conjPlace v)
    (HeightOneSpectrum.valuation_complexConj v), residueOverN_apply_of_notMem _ hv, map_zero]

/-- At the conjugate of a place `w` of `P`, the conjugate of `y / N` is `y_w / N`. -/
@[simp]
theorem star_residueOverN_apply_conjPlace (y : P → ZMod N) (w : P) :
    star (residueOverN P N y) (w : HeightOneSpectrum (𝓞 E)).conjPlace =
      algebraMap E ((w : HeightOneSpectrum (𝓞 E)).conjPlace.adicCompletion E)
        (((y w).val : E) / N) := by
  rw [star_apply_conjPlace, residueOverN_apply_of_mem,
    HeightOneSpectrum.adicCompletionCongr_algebraMap]
  simp

/-- Multiplying `star (y / N)` by `star (indicatorOne P)` leaves it unchanged, as it is supported
on the conjugates of `P`. -/
theorem star_indicatorOne_mul_star_residueOverN (y : P → ZMod N) :
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) *
        star (residueOverN P N y) =
      star (residueOverN P N y) := by
  rw [star_indicatorOne]
  exact indicatorOne_mul_eq_of_forall fun _ hw ↦ star_residueOverN_apply_of_notMem y hw

end TauCeti
