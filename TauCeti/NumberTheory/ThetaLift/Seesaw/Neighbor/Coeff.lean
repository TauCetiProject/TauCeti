/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice

/-!
# The isotropic coefficient of a neighbour-matrix column

Over a commutative ring `R` with involution `star`, fix two distinct indices `e` and `e''` of a type
`ι`, an idempotent `j` with `j * conj j = 0`, an element `η` of norm `-1` (`conj η * η = -1`) and a
unit `π`. These are the data of the neighbour matrix `γ = neighborMatrix e e'' j η π` of
`TauCeti.ThetaLift.neighborMatrix`: in the application `ι` is `PairIndex X X''`, `e` and `e''` are
its two marked indices `PairIndex.lastSource` and `PairIndex.lastTarget`, `R` is the finite adeles
of a CM field, `j` is the indicator of a set `P` of places above a split prime `N`, `η` has norm
`-1` and `π` is a uniformiser on `P` with `N = π * conj π`.

In the seesaw application, each column `x = γ_{·,m}` of `γ` is paired with a scalar `c` — its
*isotropic coefficient*, the parameter determining, up to a fixed scalar, the coordinate along the
isotropic part `I` of the splitting of the ambient hermitian space when `x` is lifted from `I^⊥/I`
to `I^⊥` — to form a *neighbour vector* `(c, x)`. Here a neighbour vector (not to be confused with
`IsDedekindDomain.HeightOneSpectrum.IsNeighborVector`) is a pair `(c, x)` consisting of a scalar
`c` and a vector `x` such that `x_b` is integral for `b ≠ e, e''`, `conj π * x` is integral, `c`
satisfies an auxiliary invariance condition away from `N`, and the two marked-row congruences
`c - π⁻¹ x_e` and `conj η * c - π⁻¹ x_{e''}` are integral. The function `neighborCoeff e e'' j η π`
supplies this scalar `c` for each column: when `e ≠ e''`, it is `A π⁻¹ conj j` on the column of
`e`, `A π⁻¹ (η j)` on the column of `e''` and `0` on the others, where `A = neighborScale j π`.
The two identities below compute `neighborCoeff m - π⁻¹ γ_{e,m}`
(`neighborCoeff_sub_inv_mul_neighborMatrix_left`) and
`conj η * neighborCoeff m - π⁻¹ γ_{e'',m}`
(`star_mul_neighborCoeff_sub_inv_mul_neighborMatrix_right`), and find a single ring element
`-(j + (1 - j) π⁻¹)` — equal to `-1` on `j` and `-π⁻¹` off it — supported on the matching column
(`e` and `e''`, respectively). These identities are the algebraic core of the marked-row
congruences for the columns of `γ`.

## Main definitions

* `TauCeti.ThetaLift.neighborCoeff`: the isotropic coefficient, equal (when `e ≠ e''`) to
  `A π⁻¹ conj j` at `e`, `A π⁻¹ (η j)` at `e''`, and `0` elsewhere, `A = neighborScale j π`.

## Main results

* `TauCeti.ThetaLift.neighborCoeff_sub_inv_mul_neighborMatrix_left`:
  `neighborCoeff m - π⁻¹ γ_{e,m}` is `-(j + (1 - j) π⁻¹)` when `m = e` and `0` otherwise.
* `TauCeti.ThetaLift.star_mul_neighborCoeff_sub_inv_mul_neighborMatrix_right`:
  `conj η · neighborCoeff m - π⁻¹ γ_{e'',m}` is `-(j + (1 - j) π⁻¹)` when `m = e''` and `0`
  otherwise.

## Provenance

Adapted from grh-lean, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.neighbourCoeff`,
`New.Seesaw.neighbourCoeff_sub_lastSource` and
`New.Seesaw.star_normNegOne_mul_neighbourCoeff_sub_lastTarget`. There they are stated over the
finite adeles of a CM field for a split squarefree idele and for the index type `PairIndex X X''`;
here over any commutative star ring, for the idempotent `j` with `j * conj j = 0`, the element `η`
of norm `-1`
and the unit `π` that are the data of `TauCeti.ThetaLift.neighborMatrix`, and for any two distinct
indices of any index type.
-/

public section

namespace TauCeti.ThetaLift

open Matrix

variable {R ι : Type*} [CommRing R] [StarRing R] [DecidableEq ι]

/-- The isotropic coefficient `c` paired with each column `x = γ_{·,m}` of the neighbour matrix
`γ = neighborMatrix e e'' j η π` to form a neighbour vector `(c, x)` (in the seesaw sense
described in the module docstring). When `e ≠ e''`, it is `A π⁻¹ conj j` on the column of `e`,
`A π⁻¹ (η j)` on the column of `e''`, and `0` on the others, where `A = neighborScale j π`. -/
def neighborCoeff (e e'' : ι) (j η : R) (π : Rˣ) : ι → R :=
  Pi.single e (neighborScale j π * ↑π⁻¹ * star j) +
    Pi.single e'' (neighborScale j π * ↑π⁻¹ * (η * j))

/-- Unfolding lemma for `neighborCoeff`. -/
theorem neighborCoeff_def (e e'' : ι) (j η : R) (π : Rˣ) :
    neighborCoeff e e'' j η π =
      Pi.single e (neighborScale j π * ↑π⁻¹ * star j) +
        Pi.single e'' (neighborScale j π * ↑π⁻¹ * (η * j)) :=
  (rfl)

/-- The coefficient at the column of `e` is `A π⁻¹ conj j`, `A = neighborScale j π`. -/
@[simp]
theorem neighborCoeff_apply_left {e e'' : ι} (hne : e ≠ e'') (j η : R) (π : Rˣ) :
    neighborCoeff e e'' j η π e = neighborScale j π * ↑π⁻¹ * star j := by
  simp [neighborCoeff_def, hne]

/-- The coefficient at the column of `e''` is `A π⁻¹ (η j)`, `A = neighborScale j π`. -/
@[simp]
theorem neighborCoeff_apply_right {e e'' : ι} (hne : e ≠ e'') (j η : R) (π : Rˣ) :
    neighborCoeff e e'' j η π e'' = neighborScale j π * ↑π⁻¹ * (η * j) := by
  simp [neighborCoeff_def, hne.symm]

/-- The coefficient vanishes on the columns other than those of `e` and `e''`. -/
@[simp]
theorem neighborCoeff_apply_of_ne {e e'' i : ι} (hi : i ≠ e) (hi'' : i ≠ e'') (j η : R) (π : Rˣ) :
    neighborCoeff e e'' j η π i = 0 := by
  simp [neighborCoeff_def, hi, hi'']

/-- Subtracting `π⁻¹` times the `e`-row entry of the column `m` of `γ = neighborMatrix e e'' j η π`
from the isotropic coefficient `neighborCoeff m` leaves `-(j + (1 - j) π⁻¹)` on the column of `e`
and `0` on the others. The element `j + (1 - j) π⁻¹` is `1` on `j` and `π⁻¹` off it. -/
theorem neighborCoeff_sub_inv_mul_neighborMatrix_left {e e'' : ι} (hne : e ≠ e'') {j : R}
    (hj : IsIdempotentElem j) (hjj : j * star j = 0) (η : R) (π : Rˣ) (m : ι) :
    neighborCoeff e e'' j η π m - (↑π⁻¹ : R) * neighborMatrix e e'' j η π e m =
      -((j : R) + (1 - j) * ↑π⁻¹) * (if e = m then 1 else 0) := by
  have h_corner : neighborScale j π * (↑π⁻¹ : R) * star j -
      (↑π⁻¹ : R) * (1 + neighborScale j π) = -((j : R) + (1 - j) * ↑π⁻¹) := by
    have hA_off : neighborScale j π * (1 - star j) = j * ((π : R) - 1) := by
      linear_combination mul_one_add_neighborScale hj hjj π +
        one_sub_sub_mul_one_add_neighborScale hj hjj π
    linear_combination -(↑π⁻¹ : R) * hA_off - (j : R) * π.mul_inv
  rcases eq_or_ne m e with rfl | hme
  · simp only [neighborCoeff_apply_left hne, neighborMatrix_apply, neighborAxis_apply_left hne,
      star_one, ite_true]
    linear_combination h_corner
  rcases eq_or_ne m e'' with rfl | hme''
  · simp only [neighborCoeff_apply_right hne, neighborMatrix_apply, neighborAxis_apply_left hne,
      neighborAxis_apply_right hne, star_star, ite_eq_right hne]
    ring
  · simp only [neighborCoeff_apply_of_ne hme hme'', neighborMatrix_apply,
      neighborAxis_apply_left hne, neighborAxis_apply_of_ne hme hme'', star_zero,
      ite_eq_right (Ne.symm hme)]
    ring

/-- Subtracting `π⁻¹` times the `e''`-row entry of the column `m` of
`γ = neighborMatrix e e'' j η π` from `conj η` times the isotropic coefficient `neighborCoeff m`
leaves `-(j + (1 - j) π⁻¹)` on the
column of `e''` and `0` on the others. Here `η` has norm `-1` (`conj η * η = -1`). The element
`j + (1 - j) π⁻¹` is `1` on `j` and `π⁻¹` off it. -/
theorem star_mul_neighborCoeff_sub_inv_mul_neighborMatrix_right {e e'' : ι} (hne : e ≠ e'')
    {j : R} (hj : IsIdempotentElem j) (hjj : j * star j = 0) {η : R} (hη : star η * η = -1)
    (π : Rˣ) (m : ι) :
    star η * neighborCoeff e e'' j η π m - (↑π⁻¹ : R) * neighborMatrix e e'' j η π e'' m =
      -((j : R) + (1 - j) * ↑π⁻¹) * (if e'' = m then 1 else 0) := by
  have h_corner : star η * (neighborScale j π * (↑π⁻¹ : R) * (η * j)) -
      (↑π⁻¹ : R) * (1 + neighborScale j π * (star (η * j) * (η * j))) =
      -((j : R) + (1 - j) * ↑π⁻¹) := by
    have hA_on : neighborScale j π * j = j * ((π : R) - 1) := by
      linear_combination mul_one_add_neighborScale hj hjj π
    rw [star_mul']
    linear_combination (neighborScale j π * (↑π⁻¹ : R) * j) * hη +
      (-(↑π⁻¹ : R) * neighborScale j π * (star η * η)) * hjj +
        (-(↑π⁻¹ : R)) * hA_on + (-(j : R)) * π.mul_inv
  rcases eq_or_ne m e'' with rfl | hme''
  · simp only [neighborCoeff_apply_right hne, neighborMatrix_apply, neighborAxis_apply_right hne,
      star_star, ite_true]
    linear_combination h_corner
  rcases eq_or_ne m e with rfl | hme
  · simp only [neighborCoeff_apply_left hne, neighborMatrix_apply, neighborAxis_apply_right hne,
      neighborAxis_apply_left hne, star_mul', star_one, ite_eq_right (Ne.symm hne)]
    ring
  · simp only [neighborCoeff_apply_of_ne hme hme'', neighborMatrix_apply,
      neighborAxis_apply_right hne, neighborAxis_apply_of_ne hme hme'', star_zero,
      ite_eq_right (Ne.symm hme'')]
    ring

end TauCeti.ThetaLift
