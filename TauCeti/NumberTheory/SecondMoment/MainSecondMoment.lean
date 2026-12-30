/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.BesselFunction
public import TauCeti.NumberTheory.SecondMoment.LevelForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient.ClassSum

/-!
# The source dimension and the main second moment of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` of cardinality `k = #κ`, `f` infinite places, and a Bessel system
at each infinite place of degree `deg_v`.

This file defines two numerical constants attached to filling data. They are the quantities that
will appear, elsewhere, as the dimension of the forms of the level and as the main term of the
second-moment bound; this file only introduces them and records that they are positive, and
proves none of those downstream statements.

* `TauCeti.SecondMoment.Filling.sourceDim`: the natural number `D_X = #Classes · #BesselCoord`,
  the product of the number of rational classes `S.Classes` of the level and the number
  `#BesselCoord` of index tuples of the local Bessel systems. By `finrank_levelForms`, this is the
  dimension of the forms of the level `S.levelForms ρ` once the coefficient space `W` has
  dimension `#BesselCoord` (the weight carried by the Bessel systems).
* `TauCeti.SecondMoment.Filling.mainSecondMoment`: the real number
  `D_X² / (deg · mass_r)`, with `deg = S.besselDegree` the product of the local Bessel degrees and
  `mass_r = TauCeti.standardGenusMass E r` the mass of the genus of the standard hermitian lattice
  `𝒪_E^r` of rank `r = #(BesselIndex ϱ κ) = 2ϱ + k + 1`.

## Main results

* `TauCeti.SecondMoment.Filling.sourceDim_pos`: `0 < D_X`.
* `TauCeti.SecondMoment.Filling.mainSecondMoment_pos`: `0 < D_X² / (deg · mass_r)`.

## Mathematical context

These constants are the inputs to a second-moment estimate proved elsewhere, not in this file.
In that estimate, under the admissible and Weil data carried by `S` and for the scaled Poincaré
map `P` built from the unitary representation with its amplitude blocks, the Hilbert–Schmidt
second moment `∑ ‖P* s P‖²` over the finite group of the level is bounded above by
`(1 + 9 · S.b⁻⁴) · S.mainSecondMoment`, where `S.b` is the bound of the chosen places. The
constant `S.mainSecondMoment = D_X² / (deg · mass_r)` is the main term of that bound and
`D_X = S.sourceDim` is the dimension of the forms of the level. Only the definitions and their
positivity are established here.

## References

* Adapted from `New.Filling.sourceDim`, `New.Filling.mainSecondMoment` and
  `New.Filling.besselDegree` in `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic PBC), revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/Setup.lean`. The mass of the standard genus is
  `TauCeti.standardGenusMass`, defined and credited in its own module.
-/

public section

open Matrix NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-- The **source dimension** `D_X = #Classes · #BesselCoord` of filling data: the number of
rational classes `S.Classes` of the level times the number `#BesselCoord` of index tuples of the
local Bessel systems. By `finrank_levelForms`, it equals the dimension of the forms of the level
`S.levelForms ρ` whenever the coefficient space `W` has dimension `#BesselCoord` (not proved
here). -/
noncomputable def sourceDim : ℕ := Nat.card S.Classes * Nat.card S.BesselCoord

/-- Unfolds `sourceDim` as the product `#Classes · #BesselCoord`. -/
theorem sourceDim_def : S.sourceDim = Nat.card S.Classes * Nat.card S.BesselCoord :=
  (rfl)

/-- The source dimension is positive: there is at least one class and at least one index tuple. -/
theorem sourceDim_pos : 0 < S.sourceDim :=
  Nat.mul_pos Nat.card_pos Nat.card_pos

/-- The **main second moment** `D_X² / (deg · mass_r)` of filling data: the square of the source
dimension `D_X = S.sourceDim` over the product of the Bessel degree `deg = S.besselDegree` and the
mass `mass_r = TauCeti.standardGenusMass E r` of the genus of the standard hermitian lattice
`𝒪_E^r` of rank `r = #(BesselIndex ϱ κ)`. It is the intended main term of the upper bound
`(1 + 9 · S.b⁻⁴) · S.mainSecondMoment` for the second moment of the scaled Poincaré map over the
finite group, a bound established elsewhere and not in this file. -/
noncomputable def mainSecondMoment : ℝ :=
  (S.sourceDim : ℝ) ^ 2 / (S.besselDegree * (standardGenusMass E (Fintype.card (BesselIndex ϱ κ))))

/-- Unfolds `mainSecondMoment` as `D_X² / (deg · mass_r)`. -/
theorem mainSecondMoment_def :
    S.mainSecondMoment = (S.sourceDim : ℝ) ^ 2 /
      (S.besselDegree * (standardGenusMass E (Fintype.card (BesselIndex ϱ κ)))) :=
  (rfl)

/-- The main second moment is positive. -/
theorem mainSecondMoment_pos : 0 < S.mainSecondMoment := by
  have hdim : (0 : ℝ) < S.sourceDim := by exact_mod_cast S.sourceDim_pos
  have hmass : (0 : ℝ) < standardGenusMass E (Fintype.card (BesselIndex ϱ κ)) := by
    exact_mod_cast standardGenusMass_pos E _
  rw [mainSecondMoment_def]
  exact div_pos (pow_pos hdim 2) (mul_pos S.besselDegree_pos hmass)

end TauCeti.SecondMoment.Filling
