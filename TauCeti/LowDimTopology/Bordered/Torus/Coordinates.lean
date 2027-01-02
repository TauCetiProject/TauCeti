/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.PointedMatchedCircle
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.OneStrand

/-!
# Coordinates on the torus algebra

The torus algebra is the algebra of the genus-one pointed matched circle with points `0, 1, 2, 3`
matched as `{0, 2}` and `{1, 3}`. It is free with basis the two idempotents `ι₀ = I({0, 2})` and
`ι₁ = I({1, 3})` and the six chords `ρ₁ = (0 < 1)`, `ρ₂ = (1 < 2)`, `ρ₃ = (2 < 3)`, `ρ₁₂ = (0 < 2)`,
`ρ₂₃ = (1 < 3)` and `ρ₁₂₃ = (0 < 3)`.

Operations of modules and bimodules over the torus algebra are multilinear in these eight
coordinates, so their structure relations are polynomial identities in the coordinates of the
inputs once the coordinates of a product are known. This file names the basis and the coordinates,
gives the coordinates of a product, and expands an element in the basis.

## Main definitions

* `TauCeti.StrandsAlgebra.torusPair`: the two matched pairs, which index the idempotents.
* `TauCeti.StrandsAlgebra.torusIdem`, `TauCeti.StrandsAlgebra.torusChord`: the basis.
* `TauCeti.StrandsAlgebra.torusIdemCoord`, `TauCeti.StrandsAlgebra.torusChordCoord`: the
  coordinates.

## Main results

* `TauCeti.StrandsAlgebra.torusChordCoord_zero_one_mul` and its five companions: the chord
  coordinates of a product.
* `TauCeti.StrandsAlgebra.torus_eq_sum`: the expansion of an element in the basis.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  §11.1 (the torus algebra).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle

variable (R : Type*) [CommSemiring R]

/-- The matched pair of the point `i` of the torus: `{0, 2}` for `i = 0, 2` and `{1, 3}` for
`i = 1, 3`. It indexes the idempotents of the torus algebra. -/
abbrev torusPair (i : Fin 4) : Set.range genusOne.pair :=
  Set.rangeFactorization genusOne.pair i

/-- The idempotent of the torus algebra at the pair of the point `i`: `ι₀` for `i = 0, 2` and `ι₁`
for `i = 1, 3`. -/
abbrev torusIdem (i : Fin 4) : matchedSummand R genusOne.pair 1 :=
  oneStrandIdem R genusOne.pair (torusPair i)

/-- The chord of the torus algebra from `i` to `j`. -/
abbrev torusChord (i j : Fin 4) (h : i < j := by decide) : matchedSummand R genusOne.pair 1 :=
  oneStrandChord R genusOne.pair h

/-- The coordinate of the idempotent at the pair of the point `i` on the torus algebra. -/
abbrev torusIdemCoord (i : Fin 4) : Module.Dual R (matchedSummand R genusOne.pair 1) :=
  oneStrandIdemCoord R genusOne.pair (torusPair i)

/-- The coordinate of the chord from `i` to `j` on the torus algebra. -/
abbrev torusChordCoord (i j : Fin 4) (h : i < j := by decide) :
    Module.Dual R (matchedSummand R genusOne.pair 1) :=
  oneStrandChordCoord R genusOne.pair h

/-! ### The two pairs -/

/-- The points `0` and `2` are matched. -/
theorem rangeFactorization_genusOne_pair_two :
    Set.rangeFactorization genusOne.pair 2 = Set.rangeFactorization genusOne.pair 0 :=
  Subtype.ext (genusOne_pair_two.trans genusOne_pair_zero.symm)

/-- The points `1` and `3` are matched. -/
theorem rangeFactorization_genusOne_pair_three :
    Set.rangeFactorization genusOne.pair 3 = Set.rangeFactorization genusOne.pair 1 :=
  Subtype.ext (genusOne_pair_three.trans genusOne_pair_one.symm)

/-- Every matched pair is that of `0` or that of `1`. -/
theorem eq_rangeFactorization_genusOne_pair_zero_or_one (s : Set.range genusOne.pair) :
    s = Set.rangeFactorization genusOne.pair 0 ∨ s = Set.rangeFactorization genusOne.pair 1 := by
  obtain ⟨i, rfl⟩ := Set.rangeFactorization_surjective s
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rangeFactorization_genusOne_pair_two
  · exact .inr rangeFactorization_genusOne_pair_three

/-! ### Coordinates of products -/

section Mul

variable {R} (a b : matchedSummand R genusOne.pair 1)

/-- The points `0` and `2` carry the same idempotent coordinate. -/
theorem torusIdemCoord_two : torusIdemCoord R 2 = torusIdemCoord R 0 :=
  congrArg (oneStrandIdemCoord R genusOne.pair) rangeFactorization_genusOne_pair_two

/-- The points `1` and `3` carry the same idempotent coordinate. -/
theorem torusIdemCoord_three : torusIdemCoord R 3 = torusIdemCoord R 1 :=
  congrArg (oneStrandIdemCoord R genusOne.pair) rangeFactorization_genusOne_pair_three

/-- The chord coordinates of a product, with the sum over the intermediate points written as a sum
over all four points. -/
private theorem torusChordCoord_mul {i j : Fin 4} (h : i < j) :
    torusChordCoord R i j h (a * b) = torusIdemCoord R i a * torusChordCoord R i j h b +
      torusChordCoord R i j h a * torusIdemCoord R j b +
      ∑ m : Fin 4, if hm : i < m ∧ m < j then
        torusChordCoord R i m hm.1 a * torusChordCoord R m j hm.2 b else 0 := by
  rw [torusChordCoord, oneStrandChordCoord_mul,
    ← Fintype.sum_subtype_add_sum_subtype (fun m ↦ i < m ∧ m < j)
      fun m ↦ if hm : i < m ∧ m < j then
        torusChordCoord R i m hm.1 a * torusChordCoord R m j hm.2 b else 0,
    Fintype.sum_eq_zero _ fun m : {m // ¬(i < m ∧ m < j)} ↦ dite_eq_right m.property, add_zero]
  exact congrArg _ (Fintype.sum_congr _ _ fun m ↦ by rw [dite_eq_left m.property])

/-- The coordinate of `ρ₁` on a product. -/
@[simp]
theorem torusChordCoord_zero_one_mul : torusChordCoord R 0 1 (by decide) (a * b) =
    torusIdemCoord R 0 a * torusChordCoord R 0 1 (by decide) b +
      torusChordCoord R 0 1 (by decide) a * torusIdemCoord R 1 b := by
  simp [torusChordCoord_mul, Fin.sum_univ_four]

/-- The coordinate of `ρ₂` on a product. -/
@[simp]
theorem torusChordCoord_one_two_mul : torusChordCoord R 1 2 (by decide) (a * b) =
    torusIdemCoord R 1 a * torusChordCoord R 1 2 (by decide) b +
      torusChordCoord R 1 2 (by decide) a * torusIdemCoord R 0 b := by
  simp [torusChordCoord_mul, Fin.sum_univ_four, torusIdemCoord_two]

/-- The coordinate of `ρ₃` on a product. -/
@[simp]
theorem torusChordCoord_two_three_mul : torusChordCoord R 2 3 (by decide) (a * b) =
    torusIdemCoord R 0 a * torusChordCoord R 2 3 (by decide) b +
      torusChordCoord R 2 3 (by decide) a * torusIdemCoord R 1 b := by
  simp [torusChordCoord_mul, Fin.sum_univ_four, torusIdemCoord_two, torusIdemCoord_three]

/-- The coordinate of `ρ₁₂` on a product. -/
@[simp]
theorem torusChordCoord_zero_two_mul : torusChordCoord R 0 2 (by decide) (a * b) =
    torusIdemCoord R 0 a * torusChordCoord R 0 2 (by decide) b +
      torusChordCoord R 0 2 (by decide) a * torusIdemCoord R 0 b +
      torusChordCoord R 0 1 (by decide) a * torusChordCoord R 1 2 (by decide) b := by
  simp [torusChordCoord_mul, Fin.sum_univ_four, torusIdemCoord_two]

/-- The coordinate of `ρ₂₃` on a product. -/
@[simp]
theorem torusChordCoord_one_three_mul : torusChordCoord R 1 3 (by decide) (a * b) =
    torusIdemCoord R 1 a * torusChordCoord R 1 3 (by decide) b +
      torusChordCoord R 1 3 (by decide) a * torusIdemCoord R 1 b +
      torusChordCoord R 1 2 (by decide) a * torusChordCoord R 2 3 (by decide) b := by
  simp [torusChordCoord_mul, Fin.sum_univ_four, torusIdemCoord_three]

/-- The coordinate of `ρ₁₂₃` on a product. -/
@[simp]
theorem torusChordCoord_zero_three_mul : torusChordCoord R 0 3 (by decide) (a * b) =
    torusIdemCoord R 0 a * torusChordCoord R 0 3 (by decide) b +
      torusChordCoord R 0 3 (by decide) a * torusIdemCoord R 1 b +
      (torusChordCoord R 0 1 (by decide) a * torusChordCoord R 1 3 (by decide) b +
        torusChordCoord R 0 2 (by decide) a * torusChordCoord R 2 3 (by decide) b) := by
  simp [torusChordCoord_mul, Fin.sum_univ_four, torusIdemCoord_three]

end Mul

/-! ### Expansion in the basis -/

variable {R} in
/-- **The expansion of an element of the torus algebra in the basis** of idempotents and chords. -/
theorem torus_eq_sum (a : matchedSummand R genusOne.pair 1) :
    a = torusIdemCoord R 0 a • torusIdem R 0 + torusIdemCoord R 1 a • torusIdem R 1 +
      torusChordCoord R 0 1 (by decide) a • torusChord R 0 1 +
      torusChordCoord R 1 2 (by decide) a • torusChord R 1 2 +
      torusChordCoord R 2 3 (by decide) a • torusChord R 2 3 +
      torusChordCoord R 0 2 (by decide) a • torusChord R 0 2 +
      torusChordCoord R 1 3 (by decide) a • torusChord R 1 3 +
      torusChordCoord R 0 3 (by decide) a • torusChord R 0 3 := by
  have hp : (Finset.univ : Finset (Set.range genusOne.pair)) =
      {Set.rangeFactorization genusOne.pair 0, Set.rangeFactorization genusOne.pair 1} := by
    ext x
    rcases eq_rangeFactorization_genusOne_pair_zero_or_one x with rfl | rfl <;> simp
  have hc : (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 2), by decide⟩,
        ⟨(1, 3), by decide⟩, ⟨(0, 3), by decide⟩} := by decide
  conv_lhs => rw [← (oneStrandSummandBasis R genusOne.pair).sum_repr a]
  rw [Fintype.sum_sum_type, hp, hc]
  simp [Finset.sum_insert, oneStrandChordCoord_eq_coord, oneStrandIdemCoord_eq_coord,
    Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  abel

end StrandsAlgebra

end TauCeti
