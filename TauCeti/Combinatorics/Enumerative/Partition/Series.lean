/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# The partition series

The ordinary partition series `Π = ∑ₙ p(n) Xⁿ`, where `p(n)` is the number of partitions of `n`,
is the specialization of Mathlib's weighted generating function `Nat.Partition.genFun` at the
constant weight `1`. Over a commutative ring it is the inverse of the Euler product
`∏_{n ≥ 1} (1 - Xⁿ)`, which Mathlib writes as `PowerSeries.pentagonalSeries`.

## Main definitions and results

* `TauCeti.partitionSeries R`: the series `Nat.Partition.genFun (fun _ _ ↦ 1)` over a commutative
  semiring `R`.
* `TauCeti.coeff_partitionSeries`: its coefficient of `Xⁿ` is `p(n)`.
* `TauCeti.map_partitionSeries`: semiring homomorphisms preserve it.
* `TauCeti.partitionSeries_mul_pentagonalSeries`: `Π · ∏_{n ≥ 1} (1 - Xⁿ) = 1`.

## References

* I. Pak, *Partition bijections, a survey*, §2.2.1.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

variable (R : Type*) [CommSemiring R]

/-- The partition series `∑ₙ p(n) Xⁿ`: Mathlib's partition generating function with every weight
equal to `1`. -/
noncomputable def partitionSeries : R⟦X⟧ :=
  Nat.Partition.genFun fun _ _ ↦ (1 : R)

/-- The coefficient of `Xⁿ` in the partition series is the number of partitions of `n`. -/
@[simp]
theorem coeff_partitionSeries (n : ℕ) :
    coeff n (partitionSeries R) = Fintype.card n.Partition := by
  simp [partitionSeries]

variable {R} in
/-- A semiring homomorphism maps the partition series to the partition series. -/
@[simp]
theorem map_partitionSeries {S : Type*} [CommSemiring S] (f : R →+* S) :
    (partitionSeries R).map f = partitionSeries S := by
  ext n
  simp

/-- The partition series is the inverse of the Euler product `∏_{n ≥ 1} (1 - Xⁿ)`. -/
theorem partitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partitionSeries R * pentagonalSeries R = 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h := (Nat.Partition.hasProd_powerSeriesMk_card_restricted R fun _ ↦ True).mul
    (WithPiTopology.hasProd_one_sub_X_pow R)
  have hone : (fun i : ℕ ↦ (if True then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
      (1 - X ^ (i + 1))) = fun _ ↦ 1 := by
    funext i
    simp only [ite_true, pow_mul]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hone] at h
  convert h.unique hasProd_one using 2
  ext n
  simp [Nat.Partition.restricted]

end TauCeti
