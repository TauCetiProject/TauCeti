/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialOrthogonal
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center

/-!
# The Gel'fand pair `(SO(n), K_η)`

Let `K_η` be the stabilizer in `SO(n)` of a vector `η ∈ ℝⁿ`. For every Haar measure on `SO(n)`,
`(SO(n), K_η)` is a Gel'fand pair: convolution of continuous compactly supported
bi-`K_η`-invariant functions on `SO(n)` is commutative. This is the setting for the zonal
spherical functions of `SO(n)` relative to `K_η`, which for `n ≥ 3` and a unit vector `η` are
classically `g ↦ ω_{n,l}(⟪η, g η⟫)`, with `ω_{n,l}` the normalized Gegenbauer polynomial
(`TauCeti.zonalPolynomial`); for `n = 2` and a unit vector `η` the stabilizer `K_η` is trivial
and they are the characters of `SO(2)`. The theorem is stated for `SO(ι)` over any finite index
type `ι`, with `n` the cardinality of `ι`.

For `n ≥ 3` this is Gel'fand's criterion
(`MeasureTheory.Measure.isGelfandPair_of_antiAut`) for the inversion, as every `g⁻¹` lies in the
double coset `K_η g K_η` (`TauCeti.exists_inv_eq_stabilizer_mul_mul`). For `n ≤ 2` the group
`SO(n)` is commutative (`Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two`), so every subgroup
gives a Gel'fand pair (`MeasureTheory.Measure.isGelfandPair_of_commGroup`), although `K_η` may be
trivial and `g⁻¹ ∉ K_η g K_η`.

## Main results

* `TauCeti.isGelfandPair_specialOrthogonalGroup_stabilizer`: `(SO(n), K_η)` is a Gel'fand pair
  for every Haar measure on `SO(ι)`, every finite index type `ι` and every `η`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Theorem 5.3.3,
  p. 225, and §9.1, p. 323.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §7, p. 22.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **`(SO(n), K_η)` is a Gel'fand pair.** For every Haar measure `μ` on `SO(n)` and every
`η ∈ ℝⁿ`, convolution of continuous compactly supported functions on `SO(n)` that are invariant
under left and right translation by the stabilizer `K_η` of `η` is commutative. -/
theorem isGelfandPair_specialOrthogonalGroup_stabilizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix.specialOrthogonalGroup ι ℝ)]
    [BorelSpace (Matrix.specialOrthogonalGroup ι ℝ)]
    (μ : Measure (Matrix.specialOrthogonalGroup ι ℝ)) [μ.IsHaarMeasure]
    (η : EuclideanSpace ℝ ι) :
    μ.IsGelfandPair (MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η) := by
  rcases le_or_gt 3 (Fintype.card ι) with hι | hι
  · exact Measure.isGelfandPair_of_antiAut μ _ continuous_inv mul_inv_rev inv_inv
      (exists_inv_eq_stabilizer_mul_mul hι η)
  · let _ : CommGroup (Matrix.specialOrthogonalGroup ι ℝ) :=
      { mul_comm := Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two (by omega) }
    exact Measure.isGelfandPair_of_commGroup μ _

end TauCeti
