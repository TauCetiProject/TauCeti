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
spherical functions of `SO(n)` relative to `K_η`, which for a unit vector `η` are classically the
normalized Gegenbauer polynomials `g ↦ ω_{n,l}(⟪η, g η⟫)`.

For `n ≥ 3` this is Gel'fand's criterion
(`MeasureTheory.Measure.isGelfandPair_of_antiAut`) for the inversion, as every `g⁻¹` lies in the
double coset `K_η g K_η` (`TauCeti.exists_inv_eq_stabilizer_mul_mul`). For `n ≤ 2` the group
`SO(n)` is commutative (`Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two`) and the criterion
holds for the identity, although `K_η` may be trivial and `g⁻¹ ∉ K_η g K_η`.

## Main results

* `TauCeti.isGelfandPair_specialOrthogonalGroup_stabilizer`: `(SO(n), K_η)` is a Gel'fand pair
  for every Haar measure on `SO(n)`, every `n` and every `η`.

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
theorem isGelfandPair_specialOrthogonalGroup_stabilizer {n : ℕ}
    [MeasurableSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.specialOrthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (η : EuclideanSpace ℝ (Fin n)) :
    μ.IsGelfandPair (MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η) := by
  rcases le_or_gt 3 n with hn | hn
  · exact Measure.isGelfandPair_of_antiAut μ _ continuous_inv mul_inv_rev inv_inv
      (exists_inv_eq_stabilizer_mul_mul (by rwa [Fintype.card_fin]) η)
  · -- `SO(n)` is commutative, so the identity is an anti-automorphism fixing each double coset
    exact Measure.isGelfandPair_of_antiAut μ _ continuous_id
      (Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two (by omega)) (fun _ ↦ rfl)
      fun x ↦ ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one, id]⟩

end TauCeti
