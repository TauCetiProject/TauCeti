/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.InformationTheory.Coding.Binary.Subword
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The minimal vectors of the Leech lattice

The Leech lattice `Λ ⊆ ℚ^(Fin 24)` has minimum `4`. This file lists all of its vectors of norm `4`
and counts them. In the congruence coordinates `x = a / 2` of
`TauCeti.mem_leechLattice_carrier_iff_exists`, where the norm is `∑ aᵢ² / 8`, a minimal vector
is an integer vector `a` with `∑ aᵢ² = 32`, and there are three exhaustive, pairwise disjoint
families of them:

* `TauCeti.leechPairVector`: two coordinates `±4`, the others `0`. There are
  `(24 choose 2) · 2² = 1104` of them.
* `TauCeti.leechOctadVector`: the coordinates `±2` on an octad, a Golay codeword of weight eight,
  with an even number of minus signs, and `0` off it. There are `759 · 2⁷ = 97152` of them.
* `TauCeti.leechOddVector`: one coordinate `±3` and the others `±1`. Such a vector is determined
  by an arbitrary Golay codeword `c` and the distinguished coordinate `j`: off `j`, the
  coordinate is `-1` on the support of `c` and `1` off it, while the coordinate at `j` is `3` if
  `j` lies in the support and `-3` otherwise. There are `4096 · 24 = 98304` of them.

Together the Leech lattice has `1104 + 97152 + 98304 = 196560` minimal vectors, which is its
kissing number. The first family alone spans the rational ambient space: adding two vectors
with opposite signs at the second coordinate isolates a nonzero multiple of any coordinate vector.

The classification reads the congruence model coordinatewise. A vector `a = 2b` of the even class
has `∑ bᵢ² = 8`. If `b` reduces to the zero codeword then `b = 2w` with `∑ wᵢ² = 2`, giving the
first family. Otherwise `b` reduces to a codeword of weight at least eight, each of whose odd
coordinates contributes at least one to `∑ bᵢ²`; equality forces the codeword to be an octad
and `b` to be `±1` on it and `0` off it, and the sum congruence becomes the parity of the minus
signs. A vector `a = 2b + 𝟙` of the odd class has `∑ (aᵢ² - 1) = 8` with every
`aᵢ² - 1 = 4 bᵢ (bᵢ + 1)` divisible by eight, so exactly one coordinate is `±3`. Here the sum
congruence holds automatically, because Golay weights are divisible by four. The counts use the
`759` octads and `4096` codewords of the Golay code, from
`TauCeti.BinaryGolay.weightDistribution_code` and `TauCeti.BinaryGolay.natCard_code`.

## Main definitions

* `TauCeti.leechPairVector`, `TauCeti.leechOctadVector`, `TauCeti.leechOddVector`: the three
  shapes of minimal vectors, in congruence coordinates.
* `TauCeti.leechPairVectors`, `TauCeti.leechOctadVectors`, `TauCeti.leechOddVectors`: the three
  families, as sets of integer vectors.

## Main results

* `TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add` and
  `TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_one_add_four_mul`: the
  vectors `leechOctadVector c d + 4w` of the even class and `(1 + 4uₖ) (1 - 2cₖ)` of the odd
  class lie in the Leech lattice, with their sums of squares.
* `TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff`: the classification of the
  minimal vectors in congruence coordinates.
* `TauCeti.mem_vectorsOfNorm_four_leechLattice_iff`: the same classification for vectors of the
  lattice.
* `TauCeti.leechPairVector_inj`, `TauCeti.leechOctadVector_add_inj`: a vector of the first shape
  determines its coordinates and signs, and a vector `leechOctadVector c d + e` with `e` divisible
  by four and vanishing on the support of `c` determines `c`, `d` and `e`.
* `TauCeti.ncard_leechPairVectors`, `TauCeti.ncard_leechOctadVectors`,
  `TauCeti.ncard_leechOddVectors`: the three counts `1104`, `97152` and `98304`.
* `TauCeti.ncard_vectorsOfNorm_leechLattice_eq`: a norm shell of the Leech lattice whose vectors
  are the halves of the integer vectors of a set `S` has as many vectors as `S` has elements.
* `TauCeti.ncard_vectorsOfNorm_four_leechLattice` and `TauCeti.kissingNumber_leechLattice`: the
  Leech lattice has `196560` minimal vectors.
* `TauCeti.span_vectorsOfNorm_four_leechLattice`: the minimal vectors span the rational space.
* `TauCeti.leechLattice_form_leechPairVector_div_two` and `TauCeti.eq_leechPairVector_div_two`:
  the pairing of a vector with the minimal vector `2s eᵢ + 2t eⱼ` is `s vᵢ + t vⱼ`, and a vector
  of norm `4` with the coordinates `2s` at `i` and `2t` at `j` is this minimal vector.
* `TauCeti.leechPairVector_eq_zero_or`, `TauCeti.leechOctadVector_eq_zero_or`,
  `TauCeti.exists_units_leechOctadVector_eq`, `TauCeti.exists_units_leechOddVector_eq` and
  `TauCeti.exists_units_leechOddVector_self_eq`: the values of the coordinates of the three
  shapes.
* `TauCeti.mem_leechOddVectors_of_odd`,
  `TauCeti.mem_leechOctadVectors_of_even_of_not_four_dvd` and
  `TauCeti.mem_leechPairVectors_of_four_dvd_of_ne_zero`: the shape of a minimal vector can be
  read off from the residue modulo four of a single nonzero coordinate.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §11.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

open Finset

namespace TauCeti

open BinaryGolay IntegralLattice

/-! ### The three shapes -/

/-- **The first shape of Leech minimal vectors**, in congruence coordinates: the integer vector
equal to `4s` at `i`, to `4t` at `j` (unless `j = i`) and to `0` elsewhere, for signs
`s t : ℤˣ`. For `i ≠ j`, halved, it is the Leech lattice vector `2s eᵢ + 2t eⱼ` of norm `4`
(`TauCeti.leechPairVector_mem`). -/
def leechPairVector (i j : Fin 24) (s t : ℤˣ) : Fin 24 → ℤ :=
  fun k ↦ if k = i then 4 * (s : ℤ) else if k = j then 4 * (t : ℤ) else 0

/-- The coordinates of a vector of the first shape. -/
@[simp]
theorem leechPairVector_apply (i j : Fin 24) (s t : ℤˣ) (k : Fin 24) :
    leechPairVector i j s t k = if k = i then 4 * (s : ℤ) else if k = j then 4 * (t : ℤ) else 0 :=
  (rfl)

/-- **The second shape of Leech minimal vectors**, in congruence coordinates: for binary words
`c` and `d`, the integer vector equal to `2` where `c` is `1` and `d` is `0`, to `-2` where both
are `1`, and to `0` where `c` is `0`. For `c` an octad and `d` an even subword of `c`, this is the
vector `±2` on the octad with minus signs on `d`. -/
def leechOctadVector (c d : Fin 24 → ZMod 2) : Fin 24 → ℤ :=
  fun k ↦ 2 * (c k).val * (1 - 2 * (d k).val)

/-- The coordinates of a vector of the second shape. -/
@[simp]
theorem leechOctadVector_apply (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    leechOctadVector c d k = 2 * (c k).val * (1 - 2 * (d k).val) :=
  (rfl)

/-- The coordinates of a vector of the second shape have absolute value `2` where `c` is `1` and
vanish where `c` is `0`. -/
theorem abs_leechOctadVector (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    |leechOctadVector c d k| = 2 * ((c k).val : ℤ) := by
  rw [leechOctadVector_apply]
  generalize c k = x, d k = y
  revert x y
  decide

/-- A coordinate of a vector of the second shape vanishes exactly where `c` is `0`. -/
theorem leechOctadVector_eq_zero_iff {c d : Fin 24 → ZMod 2} {k : Fin 24} :
    leechOctadVector c d k = 0 ↔ c k = 0 := by
  rw [leechOctadVector_apply]
  generalize c k = x, d k = y
  revert x y
  decide

/-- The coordinates of a vector of the second shape have absolute value `2` where `c` is not
`0`. -/
theorem abs_leechOctadVector_of_ne_zero {c : Fin 24 → ZMod 2} (d : Fin 24 → ZMod 2) {k : Fin 24}
    (h : c k ≠ 0) : |leechOctadVector c d k| = 2 := by
  rw [leechOctadVector_apply]
  generalize c k = x, d k = y at h ⊢
  revert x y
  decide

/-- **The third shape of Leech minimal vectors**, in congruence coordinates: for a binary word `c`
and a coordinate `j`, the integer vector whose coordinate `k ≠ j` is `-1` where `c` is `1` and
`1` where `c` is `0`, and whose coordinate `j` is `3` where `c` is `1` and `-3` where `c` is
`0`. For `c` a Golay codeword, halved, it is a Leech lattice vector of norm `4`
(`TauCeti.leechOddVector_mem`). -/
def leechOddVector (c : Fin 24 → ZMod 2) (j : Fin 24) : Fin 24 → ℤ :=
  fun k ↦ (if k = j then -3 else 1) * (1 - 2 * (c k).val)

/-- The coordinates of a vector of the third shape. -/
@[simp]
theorem leechOddVector_apply (c : Fin 24 → ZMod 2) (j k : Fin 24) :
    leechOddVector c j k = (if k = j then -3 else 1) * (1 - 2 * (c k).val) :=
  (rfl)

/-- The Leech minimal vectors of the first shape, `(±4², 0²²)`, in congruence coordinates. -/
def leechPairVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ i j, i < j ∧ ∃ s t, leechPairVector i j s t = a}

/-- The Leech minimal vectors of the second shape, `(±2⁸, 0¹⁶)` on an octad with an even number
of minus signs, in congruence coordinates. -/
def leechOctadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 8 ∧
    ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧
    Even (hammingNorm d) ∧ leechOctadVector c d = a}

/-- The Leech minimal vectors of the third shape, `(∓3, ±1²³)`, in congruence coordinates. -/
def leechOddVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, ∃ j, leechOddVector c j = a}

/-- Membership in the first family. -/
@[simp]
theorem mem_leechPairVectors {a : Fin 24 → ℤ} :
    a ∈ leechPairVectors ↔ ∃ i j, i < j ∧ ∃ s t, leechPairVector i j s t = a :=
  Iff.rfl

/-- Membership in the second family. -/
@[simp]
theorem mem_leechOctadVectors {a : Fin 24 → ℤ} :
    a ∈ leechOctadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code,
      hammingNorm c = 8 ∧ ∃ d : Fin 24 → ZMod 2,
      (∀ k, c k = 0 → d k = 0) ∧ Even (hammingNorm d) ∧ leechOctadVector c d = a :=
  Iff.rfl

/-- Membership in the third family. -/
@[simp]
theorem mem_leechOddVectors {a : Fin 24 → ℤ} :
    a ∈ leechOddVectors ↔ ∃ c ∈ BinaryGolay.code, ∃ j, leechOddVector c j = a :=
  Iff.rfl

/-! ### The two classes of the congruence model -/

/-- **The even class of the congruence model.** Let `c` be a Golay codeword, `d` a binary word
vanishing off the support of `c`, and `w` an integer vector whose coordinate sum has the parity of
the weight of `d`. Then an integer vector `a = leechOctadVector c d + 4w` halves into the Leech
lattice, and `∑ aᵢ² = 4 wt(c) + 8 ∑ wₖ (leechOctadVector c d k + 2wₖ)`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    {c d : Fin 24 → ZMod 2} (hc : c ∈ TauCeti.BinaryGolay.code) (hdc : ∀ k, c k = 0 → d k = 0)
    {a w : Fin 24 → ℤ} (ha : ∀ k, a k = leechOctadVector c d k + 4 * w k)
    (hpar : Even ((hammingNorm d : ℤ) + ∑ k, w k)) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 =
      4 * (hammingNorm c : ℤ) + 8 * ∑ k, w k * (leechOctadVector c d k + 2 * w k) := by
  set b : Fin 24 → ℤ := fun k ↦ ((c k).val : ℤ) * (1 - 2 * ((d k).val : ℤ)) + 2 * w k
  -- Coordinatewise: `b` reduces to `c`, `bₖ = cₖ - 2dₖ + 2wₖ`, and the square of a coordinate of
  -- `leechOctadVector c d` is `4cₖ`.
  have hcoord : ∀ k, ((b k : ZMod 2) = c k ∧
      b k = ((c k).val : ℤ) - 2 * ((d k).val : ℤ) + 2 * w k) ∧
      leechOctadVector c d k ^ 2 = 4 * ((c k).val : ℤ) := by
    intro k
    have key : ∀ x y : ZMod 2, (x = 0 → y = 0) →
        ((((x.val : ℤ) * (1 - 2 * (y.val : ℤ)) : ℤ) : ZMod 2) = x ∧
          (x.val : ℤ) * (1 - 2 * (y.val : ℤ)) = (x.val : ℤ) - 2 * (y.val : ℤ)) ∧
        (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ))) ^ 2 = 4 * (x.val : ℤ) := by
      decide
    obtain ⟨⟨h1, h2⟩, h3⟩ := key _ _ (hdc k)
    refine ⟨⟨?_, by simp only [b, h2]⟩, (leechOctadVector_apply c d k).symm ▸ h3⟩
    simp only [b]
    rw [Int.cast_add, h1, Int.cast_mul, Int.cast_ofNat, CharTwo.two_eq_zero (R := ZMod 2), zero_mul,
      add_zero]
  refine ⟨(intCast_div_two_mem_leechLattice_carrier_iff a).2 ⟨0, Or.inl rfl, b,
    (funext fun k ↦ (hcoord k).1.1 : (fun k ↦ (b k : ZMod 2)) = c) ▸ hc, ?_, ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := BinaryCode.isDoublyEven_iff.mp isDoublyEven_code c hc
    obtain ⟨q, hq⟩ := hpar
    have hsum : ∑ k, (2 * b k + 0) =
        2 * (hammingNorm c : ℤ) - 4 * (hammingNorm d : ℤ) + 4 * ∑ k, w k :=
      calc ∑ k, (2 * b k + 0)
          = ∑ k, (2 * ((c k).val : ℤ) - 4 * ((d k).val : ℤ) + 4 * w k) :=
            sum_congr rfl fun k _ ↦ by rw [(hcoord k).1.2]; ring
        _ = _ := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum,
              sum_val_eq_hammingNorm]
    rw [hsum, Int.ModEq]
    omega
  · funext k
    rw [ha, leechOctadVector_apply]
    simp only [b]
    ring
  · calc ∑ k, a k ^ 2
        = ∑ k, (4 * ((c k).val : ℤ) + 8 * (w k * (leechOctadVector c d k + 2 * w k))) :=
          sum_congr rfl fun k _ ↦ by rw [ha, ← (hcoord k).2]; ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, sum_val_eq_hammingNorm]

/-- **The odd class of the congruence model.** Let `c` be a Golay codeword and `u` an integer
vector of odd coordinate sum. Then an integer vector `a` with coordinates
`(1 + 4uₖ) (1 - 2cₖ)` halves into the Leech lattice, and `∑ aᵢ² = 24 + 8 ∑ uₖ (2uₖ + 1)`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_one_add_four_mul
    {c : Fin 24 → ZMod 2} (hc : c ∈ TauCeti.BinaryGolay.code) {a u : Fin 24 → ℤ}
    (ha : ∀ k, a k = (1 + 4 * u k) * (1 - 2 * ((c k).val : ℤ))) (hpar : Odd (∑ k, u k)) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧
      ∑ k, a k ^ 2 = 24 + 8 * ∑ k, u k * (2 * u k + 1) := by
  set b : Fin 24 → ℤ := fun k ↦ -((c k).val : ℤ) + 2 * (u k * (1 - 2 * ((c k).val : ℤ)))
  have hcoord : ∀ k, (b k : ZMod 2) = c k ∧ (1 - 2 * ((c k).val : ℤ)) ^ 2 = 1 := by
    intro k
    have key : ∀ x : ZMod 2, ((-(x.val : ℤ) : ℤ) : ZMod 2) = x ∧
        (1 - 2 * (x.val : ℤ)) ^ 2 = 1 := by
      decide
    refine ⟨?_, (key _).2⟩
    simp only [b]
    rw [Int.cast_add, (key _).1, Int.cast_mul, Int.cast_ofNat, CharTwo.two_eq_zero (R := ZMod 2),
      zero_mul, add_zero]
  refine ⟨(intCast_div_two_mem_leechLattice_carrier_iff a).2 ⟨1, Or.inr rfl, b,
    (funext fun k ↦ (hcoord k).1 : (fun k ↦ (b k : ZMod 2)) = c) ▸ hc, ?_, ?_⟩, ?_⟩
  · obtain ⟨r, hr⟩ := BinaryCode.isDoublyEven_iff.mp isDoublyEven_code c hc
    obtain ⟨q, hq⟩ := hpar
    have hsum : ∑ k, (2 * b k + 1) = 24 - 2 * (hammingNorm c : ℤ) + 4 * ∑ k, u k -
        8 * ∑ k, u k * ((c k).val : ℤ) :=
      calc ∑ k, (2 * b k + 1)
          = ∑ k, (1 - 2 * ((c k).val : ℤ) + 4 * u k - 8 * (u k * ((c k).val : ℤ))) :=
            sum_congr rfl fun k _ ↦ by simp only [b]; ring
        _ = _ := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum,
              sum_val_eq_hammingNorm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, Nat.cast_ofNat]
    rw [hsum, Int.ModEq]
    omega
  · funext k
    rw [ha]
    simp only [b]
    ring
  · calc ∑ k, a k ^ 2 = ∑ k, (1 + 8 * (u k * (2 * u k + 1))) :=
          sum_congr rfl fun k _ ↦ by rw [ha, mul_pow, (hcoord k).2]; ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          simp

/-! ### The three shapes are minimal vectors -/

/-- A vector of the first shape, with `i ≠ j`, halves into the Leech lattice and has
`∑ aᵢ² = 32`. -/
theorem leechPairVector_mem {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    (fun k ↦ (leechPairVector i j s t k : ℚ) / 2) ∈ leechLattice.carrier ∧
      ∑ k, leechPairVector i j s t k ^ 2 = 32 := by
  have hs := Int.units_coe_mul_self s
  have ht := Int.units_coe_mul_self t
  -- The first shape is `leechOctadVector 0 0 + 4w` with `w = s eᵢ + t eⱼ`.
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (c := 0) (d := 0) (w := fun k ↦ if k = i then (s : ℤ) else if k = j then (t : ℤ) else 0)
    (zero_mem _) (fun _ _ ↦ rfl) (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [leechPairVector_apply, leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero,
      Nat.cast_zero, mul_zero, zero_mul, zero_add]
    split_ifs <;> ring
  · rw [hammingNorm_zero, Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
    simp only [hij.symm, ↓reduceIte]
    -- The signs are odd: `omega` reads this off `natAbs s = 1` and `natAbs t = 1`.
    have hs' := Int.units_natAbs s
    have ht' := Int.units_natAbs t
    rw [Int.even_iff]
    omega
  · rw [Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
    simp only [hij.symm, ↓reduceIte, leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero,
      Nat.cast_zero, mul_zero, zero_mul, zero_add, hammingNorm_zero]
    linear_combination 16 * hs + 16 * ht

/-- A first-shape vector with distinct coordinate positions, halved into rational coordinates,
occurs in the norm-four shell of the Leech lattice. -/
theorem leechPairVector_mem_image_vectorsOfNorm {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    (fun k ↦ (leechPairVector i j s t k : ℚ) / 2) ∈
      Subtype.val '' leechLattice.vectorsOfNorm 4 := by
  obtain ⟨hmem, hnorm⟩ := leechPairVector_mem hij s t
  refine ⟨⟨_, hmem⟩, ?_, rfl⟩
  rw [mem_vectorsOfNorm, leechLattice_norm_intCast_div_two, hnorm]
  norm_num

/-- **The pairing with a minimal vector of the first shape**: the Leech lattice form of
`2s eᵢ + 2t eⱼ`, the half of `leechPairVector i j s t`, and a vector `v` is `s vᵢ + t vⱼ`. -/
theorem leechLattice_form_leechPairVector_div_two {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ)
    (v : Fin 24 → ℚ) :
    leechLattice.form (fun k ↦ (leechPairVector i j s t k : ℚ) / 2) v =
      ((s : ℤ) : ℚ) * v i + ((t : ℤ) : ℚ) * v j := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct,
    Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
  simp only [leechPairVector_apply, hij.symm, ↓reduceIte]
  push_cast
  ring

/-- The squared coordinates of a vector of norm `4` sum to `8`; here two of them are split
off. -/
private theorem mul_self_add_mul_self_add_sum_eq {v : Fin 24 → ℚ}
    (hv : leechLattice.norm v = 4) {i j : Fin 24} (hij : i ≠ j) :
    v i * v i + v j * v j + ∑ k ∈ (univ.erase i).erase j, v k * v k = 8 := by
  rw [norm_apply, leechLattice_form, ConstructionA.form_apply, dotProduct] at hv
  have h1 := add_sum_erase univ (fun k ↦ v k * v k) (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) (fun k ↦ v k * v k)
    (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
  linarith

/-- **A vector of norm `4` with the coordinates `2s` at `i` and `2t` at `j` is
`2s eᵢ + 2t eⱼ`**, the half of `leechPairVector i j s t`: these two coordinates exhaust the
norm, so the remaining ones vanish. -/
theorem eq_leechPairVector_div_two {v : Fin 24 → ℚ} (hv : leechLattice.norm v = 4)
    {i j : Fin 24} (hij : i ≠ j) {s t : ℤˣ} (hi : v i = 2 * ((s : ℤ) : ℚ))
    (hj : v j = 2 * ((t : ℤ) : ℚ)) :
    v = fun k ↦ (leechPairVector i j s t k : ℚ) / 2 := by
  have hsum : ∑ k ∈ (univ.erase i).erase j, v k * v k = 0 := by
    have h := mul_self_add_mul_self_add_sum_eq hv hij
    rw [hi, hj] at h
    linear_combination h - 4 * Int.cast_units_mul_self (R := ℚ) s -
      4 * Int.cast_units_mul_self (R := ℚ) t
  have hzero := (sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (v k)).mp hsum
  funext k
  by_cases hki : k = i
  · rw [hki, hi]
    simp only [leechPairVector_apply, ↓reduceIte]
    push_cast
    ring
  by_cases hkj : k = j
  · rw [hkj, hj]
    simp only [leechPairVector_apply, hij.symm, ↓reduceIte]
    push_cast
    ring
  · have hk := hzero k (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ k⟩⟩)
    simp [hki, hkj, mul_self_eq_zero.mp hk]

private theorem pair_mem_minimalSpan {i j : Fin 24} (hij : i ≠ j) (s t : ℤˣ) :
    (fun k ↦ (leechPairVector i j s t k : ℚ) / 2) ∈
      Submodule.span ℚ (Subtype.val '' leechLattice.vectorsOfNorm 4 : Set (Fin 24 → ℚ)) :=
  Submodule.subset_span (leechPairVector_mem_image_vectorsOfNorm hij s t)

/-- The Leech minimal vectors span the entire rational coordinate space. This is a rational
span assertion; it does not assert that the first family alone generates the integral lattice. -/
theorem span_vectorsOfNorm_four_leechLattice :
    Submodule.span ℚ (Subtype.val '' leechLattice.vectorsOfNorm 4 : Set (Fin 24 → ℚ)) = ⊤ := by
  let S := Submodule.span ℚ
    (Subtype.val '' leechLattice.vectorsOfNorm 4 : Set (Fin 24 → ℚ))
  have hsingle (i : Fin 24) : Pi.single i (1 : ℚ) ∈ S := by
    obtain ⟨j, hji⟩ := exists_ne i
    have h := S.smul_mem (1 / 4 : ℚ)
      (S.add_mem (pair_mem_minimalSpan hji.symm 1 1) (pair_mem_minimalSpan hji.symm 1 (-1)))
    have heq : (1 / 4 : ℚ) •
        ((fun k ↦ (leechPairVector i j 1 1 k : ℚ) / 2) +
          (fun k ↦ (leechPairVector i j 1 (-1) k : ℚ) / 2)) = Pi.single i 1 := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [leechPairVector_apply]
      · by_cases hkj : k = j
        · subst k
          norm_num [leechPairVector_apply, hji]
        · simp [leechPairVector_apply, hki, hkj]
    exact heq ▸ h
  apply top_unique
  intro x _
  rw [pi_eq_sum_univ' x]
  exact S.sum_mem fun i _ ↦ S.smul_mem (x i) (hsingle i)

/-- A vector of the second shape, on an octad `c` with signs `d` of even weight inside it,
halves into the Leech lattice and has `∑ aᵢ² = 32`. -/
theorem leechOctadVector_mem {c d : Fin 24 → ZMod 2} (hc : c ∈ TauCeti.BinaryGolay.code)
    (hc8 : hammingNorm c = 8) (hdc : ∀ k, c k = 0 → d k = 0) (hd : Even (hammingNorm d)) :
    (fun k ↦ (leechOctadVector c d k : ℚ) / 2) ∈ leechLattice.carrier ∧
      ∑ k, leechOctadVector c d k ^ 2 = 32 := by
  obtain ⟨hmem, hsq⟩ :=
    intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
      (a := leechOctadVector c d) (w := 0) hc hdc (fun k ↦ by simp) (by simpa using hd)
  refine ⟨hmem, hsq.trans ?_⟩
  simp [hc8]

/-- A vector of the third shape, attached to a Golay codeword `c` and a coordinate `j`, halves
into the Leech lattice and has `∑ aᵢ² = 32`. -/
theorem leechOddVector_mem {c : Fin 24 → ZMod 2} (hc : c ∈ TauCeti.BinaryGolay.code) (j : Fin 24) :
    (fun k ↦ (leechOddVector c j k : ℚ) / 2) ∈ leechLattice.carrier ∧
      ∑ k, leechOddVector c j k ^ 2 = 32 := by
  -- The third shape is `(1 + 4uₖ) (1 - 2cₖ)` with `u = -eⱼ`.
  obtain ⟨hmem, hsq⟩ :=
    intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_one_add_four_mul
      (a := leechOddVector c j) (u := fun k ↦ if k = j then -1 else 0) hc
      (fun k ↦ by rw [leechOddVector_apply]; split_ifs <;> ring) (by simp)
  refine ⟨hmem, hsq.trans ?_⟩
  rw [sum_congr rfl (g := fun k ↦ if k = j then (1 : ℤ) else 0) fun k _ ↦ by
    split_ifs <;> norm_num]
  simp

/-! ### Every minimal vector has one of the three shapes -/

/-- **The even class with zero reduction**: if `b = 2w` has `∑ bᵢ² = 8`, then `2b` is a vector of
the first shape. -/
private theorem two_mul_mem_leechPairVectors {b : Fin 24 → ℤ}
    (hc : (fun i ↦ (b i : ZMod 2)) = 0) (hsq : ∑ i, b i ^ 2 = 8) :
    (fun i ↦ 2 * b i) ∈ leechPairVectors := by
  choose w hw using fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun hc i)
  have hw2 : ∑ i, w i ^ 2 = 2 := by
    simp_rw [hw, mul_pow, ← mul_sum] at hsq
    omega
  have hnonneg : ∀ i ∈ (univ : Finset (Fin 24)), 0 ≤ w i ^ 2 := fun i _ ↦ sq_nonneg _
  -- A first nonzero coordinate `i`, which is a sign.
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun i ↦ w i ^ 2)
    (by rw [hw2]; norm_num)
  have hi0 : w i ≠ 0 := fun h ↦ hi (by rw [h]; ring)
  have hile : w i ^ 2 ≤ 2 := hw2 ▸ single_le_sum hnonneg (mem_univ i)
  obtain ⟨s, hs⟩ := Int.isUnit_iff.2 <|
    sq_eq_one_iff.1 (Int.sq_eq_one_of_sq_le_three (by linarith) hi0)
  have hrest : ∑ k ∈ univ.erase i, w k ^ 2 = 1 := by
    have := add_sum_erase univ (fun k ↦ w k ^ 2) (mem_univ i)
    rw [hw2, ← hs, ← Units.val_pow_eq_pow_val, Int.units_sq] at this
    push_cast at this
    omega
  -- A second nonzero coordinate `j`, which is a sign.
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (s := univ.erase i)
    (f := fun k ↦ w k ^ 2) (by rw [hrest]; norm_num)
  have hj0 : w j ≠ 0 := fun h ↦ hj' (by rw [h]; ring)
  have hjle : w j ^ 2 ≤ 1 := hrest ▸ single_le_sum (fun k _ ↦ sq_nonneg (w k)) hj
  obtain ⟨t, ht⟩ := Int.isUnit_iff.2 <|
    sq_eq_one_iff.1 (Int.sq_eq_one_of_sq_le_three (by linarith) hj0)
  have hji : j ≠ i := ne_of_mem_erase hj
  have hrest' : ∑ k ∈ (univ.erase i).erase j, w k ^ 2 = 0 := by
    have := add_sum_erase (univ.erase i) (fun k ↦ w k ^ 2) hj
    rw [hrest, ← ht, ← Units.val_pow_eq_pow_val, Int.units_sq] at this
    push_cast at this
    omega
  -- Every other coordinate vanishes.
  have hzero : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k hki hkj ↦
    pow_eq_zero_iff (n := 2) two_ne_zero |>.mp <|
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k)).mp hrest' k
        (mem_erase.2 ⟨hkj, mem_erase.2 ⟨hki, mem_univ k⟩⟩)
  have hval : ∀ k, 2 * b k = leechPairVector i j s t k := fun k ↦ by
    rw [leechPairVector_apply, hw]
    split_ifs with hki hkj
    · rw [hki, hs]
      ring
    · rw [hkj, ht]
      ring
    · rw [hzero k hki hkj]
      ring
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · refine ⟨j, i, hlt, t, s, funext fun k ↦ ?_⟩
    rw [hval k, leechPairVector_apply, leechPairVector_apply]
    split_ifs <;> simp_all
  · exact ⟨i, j, hlt, s, t, funext fun k ↦ (hval k).symm⟩

/-- **The even class with nonzero reduction**: if `b` reduces to a nonzero Golay codeword, has
`∑ bᵢ² = 8`, and `∑ 2bᵢ ≡ 0 (mod 8)`, then `2b` is a vector of the second shape. -/
private theorem two_mul_mem_leechOctadVectors {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code) (hc : (fun i ↦ (b i : ZMod 2)) ≠ 0)
    (hsq : ∑ i, b i ^ 2 = 8) (hsum : ∑ i, 2 * b i ≡ 0 [ZMOD 8]) :
    (fun i ↦ 2 * b i) ∈ leechOctadVectors := by
  set c : Fin 24 → ZMod 2 := fun i ↦ (b i : ZMod 2)
  have h8 := eight_le_hammingNorm hb hc
  -- Each odd coordinate contributes at least one to `∑ bᵢ² = 8`, and there are at least eight of
  -- them, so each contributes exactly one and the even coordinates vanish.
  have hle : ∀ k ∈ (univ : Finset (Fin 24)), 0 ≤ b k ^ 2 - if c k ≠ 0 then (1 : ℤ) else 0 := by
    intro k _
    split_ifs with h
    · have : b k ≠ 0 := fun h' ↦ h (by simp [c, h'])
      have := sq_pos_of_ne_zero this
      omega
    · simpa using sq_nonneg (b k)
  have hwt : ∑ k, (if c k ≠ 0 then (1 : ℤ) else 0) = hammingNorm c := by
    simp only [sum_boole, hammingNorm]
  have hsum0 : ∑ k, (b k ^ 2 - if c k ≠ 0 then (1 : ℤ) else 0) = 8 - (hammingNorm c : ℤ) := by
    rw [sum_sub_distrib, hsq, hwt]
  have hc8 : hammingNorm c = 8 := by
    have := sum_nonneg hle
    omega
  have hsq1 : ∀ k, b k ^ 2 = if c k ≠ 0 then 1 else 0 := fun k ↦ by
    have := (sum_eq_zero_iff_of_nonneg hle).mp (by rw [hsum0, hc8]; norm_num) k (mem_univ k)
    omega
  -- The signs: `dₖ = 1` exactly where `bₖ = -1`.
  set d : Fin 24 → ZMod 2 := fun k ↦ if b k = -1 then 1 else 0
  have hcoord : ∀ k, (c k = 0 → d k = 0) ∧ leechOctadVector c d k = 2 * b k ∧
      b k = ((c k).val : ℤ) - 2 * ((d k).val : ℤ) := by
    intro k
    have hk := hsq1 k
    simp only [leechOctadVector_apply, c, d] at hk ⊢
    split_ifs at hk with h
    · rcases sq_eq_one_iff.mp hk with h' | h' <;> rw [h'] <;> decide
    · have h' : b k = 0 := pow_eq_zero_iff two_ne_zero |>.mp hk
      rw [h']
      decide
  have hdsum : ∑ k, b k = 8 - 2 * (hammingNorm d : ℤ) := by
    simp only [fun k ↦ (hcoord k).2.2, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum,
      sum_val_eq_hammingNorm, hc8]
    push_cast
    ring
  refine ⟨c, hb, hc8, d, fun k ↦ (hcoord k).1, ?_, funext fun k ↦ (hcoord k).2.1⟩
  rw [← mul_sum, hdsum, Int.ModEq] at hsum
  rw [Nat.even_iff]
  omega

/-- **The odd class**: if `b` reduces to a Golay codeword and `∑ (2bᵢ + 1)² = 32`, then `2b + 𝟙`
is a vector of the third shape. -/
private theorem two_mul_add_one_mem_leechOddVectors {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code) (hsq : ∑ i, (2 * b i + 1) ^ 2 = 32) :
    (fun i ↦ 2 * b i + 1) ∈ leechOddVectors := by
  -- With `tₖ = bₖ (bₖ + 1) ≥ 0`, even, `(2bₖ + 1)² = 1 + 4tₖ`, so `∑ tₖ = 2`.
  have hnonneg : ∀ k ∈ (univ : Finset (Fin 24)), 0 ≤ b k * (b k + 1) := fun k _ ↦ by
    rcases le_or_gt 0 (b k) with h | h <;> nlinarith
  have ht : ∑ k, b k * (b k + 1) = 2 := by
    rw [ConstructionB.sum_two_mul_add_one_sq, Fintype.card_fin] at hsq
    omega
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun k ↦ b k * (b k + 1))
    (by rw [ht]; norm_num)
  have hjeven : Even (b j * (b j + 1)) := Int.even_mul_succ_self (b j)
  have hjle : b j * (b j + 1) ≤ 2 := ht ▸ single_le_sum hnonneg (mem_univ j)
  have hj2 : b j * (b j + 1) = 2 := by
    have := hnonneg j (mem_univ j)
    obtain ⟨r, hr⟩ := hjeven
    omega
  have hrest : ∑ k ∈ univ.erase j, b k * (b k + 1) = 0 := by
    have := add_sum_erase univ (fun k ↦ b k * (b k + 1)) (mem_univ j)
    omega
  -- Off `j`, `bₖ ∈ {0, -1}`; at `j`, `bⱼ ∈ {1, -2}`.
  have hoff : ∀ k, k ≠ j → b k = 0 ∨ b k = -1 := fun k hk ↦ by
    have := (sum_eq_zero_iff_of_nonneg fun k hk ↦ hnonneg k (mem_of_mem_erase hk)).mp hrest k
      (mem_erase.2 ⟨hk, mem_univ k⟩)
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hon : b j = 1 ∨ b j = -2 := by
    have h1 : b j ≤ 1 := by nlinarith
    have h2 : -2 ≤ b j := by nlinarith
    interval_cases h : b j <;> simp_all
  refine ⟨fun k ↦ (b k : ZMod 2), hb, j, funext fun k ↦ ?_⟩
  rw [leechOddVector_apply]
  by_cases hk : k = j
  · subst hk
    rcases hon with h | h <;> simp only [↓reduceIte, h] <;> decide
  · rcases hoff k hk with h | h <;> simp only [hk, ↓reduceIte, h] <;> decide

/-- **The classification of the minimal vectors of the Leech lattice**, in congruence coordinates:
an integer vector `a` halves into a Leech lattice vector of norm `4`, that is with `∑ aᵢ² = 32`,
exactly when it has one of the three shapes. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff (a : Fin 24 → ℤ) :
    (fun i ↦ (a i : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ i, a i ^ 2 = 32 ↔
      a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors := by
  constructor
  · rintro ⟨ha, hsq⟩
    obtain ⟨m, hm, b, hb, hsum, rfl⟩ := (intCast_div_two_mem_leechLattice_carrier_iff a).1 ha
    rcases hm with rfl | rfl
    · simp only [add_zero, mul_zero] at hsq hsum ⊢
      have hsq' : ∑ i, b i ^ 2 = 8 := by
        simp_rw [mul_pow, ← mul_sum] at hsq
        omega
      by_cases hc : (fun i ↦ (b i : ZMod 2)) = 0
      · exact Or.inl (Or.inl (two_mul_mem_leechPairVectors hc hsq'))
      · exact Or.inl (Or.inr (two_mul_mem_leechOctadVectors hb hc hsq' hsum))
    · exact Or.inr (two_mul_add_one_mem_leechOddVectors hb hsq)
  · rintro ((⟨i, j, hij, s, t, rfl⟩ | ⟨c, hc, hc8, d, hdc, hd, rfl⟩) | ⟨c, hc, j, rfl⟩)
    · exact leechPairVector_mem hij.ne s t
    · exact leechOctadVector_mem hc hc8 hdc hd
    · exact leechOddVector_mem hc j

/-- An integer vector of one of the three shapes, halved, has norm `4`. -/
theorem leechLattice_norm_intCast_div_two_eq_four {a : Fin 24 → ℤ}
    (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) :
    leechLattice.norm (fun i ↦ (a i : ℚ) / 2) = 4 := by
  rw [leechLattice_norm_intCast_div_two,
    ((intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff a).mpr ha).2]
  norm_num

/-- **The minimal vectors of the Leech lattice**: a lattice vector has norm `4` exactly when it is
half of an integer vector of one of the three shapes. -/
theorem mem_vectorsOfNorm_four_leechLattice_iff (x : leechLattice) :
    x ∈ leechLattice.vectorsOfNorm 4 ↔
      ∃ a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors,
        (x : Fin 24 → ℚ) = fun i ↦ (a i : ℚ) / 2 := by
  -- In congruence coordinates the norm `4` is `32 / 8`.
  have h4 : (4 : ℚ) = ((32 : ℤ) : ℚ) / 8 := by norm_num
  rw [h4, mem_vectorsOfNorm_leechLattice_iff]
  refine exists_congr fun a ↦ and_congr_left fun hxa ↦ ?_
  rw [← intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff a,
    and_iff_right (hxa ▸ x.property)]

/-! ### Coordinates of the shapes -/

/-- The support of a vector of the first shape is `{i, j}`. -/
theorem leechPairVector_ne_zero_iff (i j : Fin 24) (s t : ℤˣ) (k : Fin 24) :
    leechPairVector i j s t k ≠ 0 ↔ k = i ∨ k = j := by
  rw [leechPairVector_apply]
  split_ifs with hki hkj
  · simp [hki, s.ne_zero]
  · simp [hkj, t.ne_zero]
  · simp [hki, hkj]

/-- The coordinates of a vector of the first shape are `0` or `±4`. -/
theorem leechPairVector_eq_zero_or (i j : Fin 24) (s t : ℤˣ) (k : Fin 24) :
    leechPairVector i j s t k = 0 ∨ leechPairVector i j s t k = 4 ∨
      leechPairVector i j s t k = -4 := by
  have hs := Int.units_natAbs s
  have ht := Int.units_natAbs t
  rw [leechPairVector_apply]
  split_ifs <;> omega

/-- **A vector of the first shape determines its coordinates and signs**, once the two
coordinates are listed in increasing order. -/
theorem leechPairVector_inj {i j i' j' : Fin 24} {s t s' t' : ℤˣ} (hij : i < j) (hij' : i' < j') :
    leechPairVector i j s t = leechPairVector i' j' s' t' ↔ i = i' ∧ j = j' ∧ s = s' ∧ t = t' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  have hsupp : ∀ k, (k = i ∨ k = j) ↔ (k = i' ∨ k = j') := fun k ↦ by
    rw [← leechPairVector_ne_zero_iff i j s t, ← leechPairVector_ne_zero_iff i' j' s' t', h]
  have h1 := (hsupp i).1 (Or.inl rfl)
  have h2 := (hsupp j).1 (Or.inr rfl)
  have h3 := (hsupp i').2 (Or.inl rfl)
  have hlt' : i'.val < j'.val := hij'
  simp only [Fin.ext_iff] at h1 h2 h3
  have hi : i = i' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  subst hi hj
  have hs := congrFun h i
  have ht := congrFun h j
  simp only [leechPairVector_apply, hij.ne', ↓reduceIte] at hs ht
  exact ⟨rfl, rfl, Units.ext (by omega), Units.ext (by omega)⟩

/-- A coordinate of `leechOctadVector c d` is divisible by four exactly off the support of `c`:
on the support it is `±2`. -/
theorem four_dvd_leechOctadVector_iff (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    4 ∣ leechOctadVector c d k ↔ c k = 0 := by
  rw [leechOctadVector_apply]
  generalize c k = x
  generalize d k = y
  revert x y
  decide

/-- The squared coordinates of `leechOctadVector c d`: `4` on the support of `c` and `0` off
it. -/
theorem leechOctadVector_sq (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    leechOctadVector c d k ^ 2 = 4 * ((c k).val : ℤ) := by
  rw [leechOctadVector_apply]
  generalize c k = x
  generalize d k = y
  revert x y
  decide

/-- The coordinates of a vector of the second shape are `0` or `±2`. -/
theorem leechOctadVector_eq_zero_or (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    leechOctadVector c d k = 0 ∨ leechOctadVector c d k = 2 ∨ leechOctadVector c d k = -2 := by
  rw [leechOctadVector_apply]
  generalize c k = x
  generalize d k = y
  revert x y
  decide

/-- A vector of the second shape has the coordinates `±2` on the support of its octad. -/
theorem exists_units_leechOctadVector_eq {c : Fin 24 → ZMod 2} (d : Fin 24 → ZMod 2)
    {k : Fin 24} (hk : c k ≠ 0) : ∃ ε : ℤˣ, leechOctadVector c d k = 2 * (ε : ℤ) := by
  have hck : c k = 1 := (c k).eq_zero_or_eq_one.resolve_left hk
  rcases (d k).eq_zero_or_eq_one with h | h
  · exact ⟨1, by simp [hck, h, ZMod.val_one]⟩
  · exact ⟨-1, by simp [hck, h, ZMod.val_one]⟩

/-- A vector of the third shape has the coordinates `±1` away from its distinguished
coordinate. -/
theorem exists_units_leechOddVector_eq (c : Fin 24 → ZMod 2) {j k : Fin 24} (hk : k ≠ j) :
    ∃ ε : ℤˣ, leechOddVector c j k = (ε : ℤ) := by
  rcases (c k).eq_zero_or_eq_one with h | h
  · exact ⟨1, by simp [hk, h]⟩
  · exact ⟨-1, by simp [hk, h, ZMod.val_one]⟩

/-- A vector of the third shape has the coordinate `±3` at its distinguished coordinate. -/
theorem exists_units_leechOddVector_self_eq (c : Fin 24 → ZMod 2) (j : Fin 24) :
    ∃ ε : ℤˣ, leechOddVector c j j = 3 * (ε : ℤ) := by
  rcases (c j).eq_zero_or_eq_one with h | h
  · exact ⟨-1, by simp [h]⟩
  · exact ⟨1, by simp [h, ZMod.val_one]⟩

/-- **A vector `leechOctadVector c d + e` determines `c`, `d` and `e`**, when `d` is a subword of
`c` and `e` is divisible by four and vanishes on the support of `c`. The support of `c` is the set
of coordinates not divisible by four; on it the vector is `leechOctadVector c d`, and off it the
vector is `e`. -/
theorem leechOctadVector_add_inj {c d c' d' : Fin 24 → ZMod 2} {e e' : Fin 24 → ℤ}
    (hd : ∀ k, c k = 0 → d k = 0) (hd' : ∀ k, c' k = 0 → d' k = 0)
    (he : ∀ k, 4 ∣ e k) (he' : ∀ k, 4 ∣ e' k)
    (hce : ∀ k, c k ≠ 0 → e k = 0) (hce' : ∀ k, c' k ≠ 0 → e' k = 0) :
    leechOctadVector c d + e = leechOctadVector c' d' + e' ↔ c = c' ∧ d = d' ∧ e = e' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h' : ∀ k, leechOctadVector c d k + e k = leechOctadVector c' d' k + e' k := congrFun h
  have hc : c = c' := funext fun k ↦ by
    have h4 : c k = 0 ↔ c' k = 0 :=
      calc c k = 0 ↔ 4 ∣ leechOctadVector c d k + e k := by
            rw [dvd_add_left (he k), four_dvd_leechOctadVector_iff]
        _ ↔ 4 ∣ leechOctadVector c' d' k + e' k := by rw [h' k]
        _ ↔ c' k = 0 := by rw [dvd_add_left (he' k), four_dvd_leechOctadVector_iff]
    have key : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
    exact key _ _ h4
  subst hc
  have hk : ∀ k, d k = d' k ∧ e k = e' k := fun k ↦ by
    have hk := h' k
    by_cases hck : c k = 0
    · have hL : ∀ d, leechOctadVector c d k = 0 := fun d ↦ by simp [hck]
      rw [hL d, hL d', zero_add, zero_add] at hk
      exact ⟨(hd k hck).trans (hd' k hck).symm, hk⟩
    · rw [hce k hck, hce' k hck, add_zero, add_zero, leechOctadVector_apply,
        leechOctadVector_apply] at hk
      have key : ∀ x y y' : ZMod 2, x ≠ 0 →
          2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ)) = 2 * (x.val : ℤ) * (1 - 2 * (y'.val : ℤ)) →
            y = y' := by
        decide
      exact ⟨key _ _ _ hck hk, (hce k hck).trans (hce' k hck).symm⟩
  exact ⟨rfl, funext fun k ↦ (hk k).1, funext fun k ↦ (hk k).2⟩

/-- **A vector of the second shape determines its two words**, when `d` is a subword of `c`. -/
theorem leechOctadVector_inj {c d c' d' : Fin 24 → ZMod 2} (hd : ∀ k, c k = 0 → d k = 0)
    (hd' : ∀ k, c' k = 0 → d' k = 0) :
    leechOctadVector c d = leechOctadVector c' d' ↔ c = c' ∧ d = d' := by
  simpa using leechOctadVector_add_inj (e := 0) (e' := 0) hd hd' (fun _ ↦ dvd_zero _)
    (fun _ ↦ dvd_zero _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-! ### Counting the three families -/

/-- The parametrization of the first family by ordered pairs of coordinates and two signs. -/
private def pairParam : {p : Fin 24 × Fin 24 // p.1 < p.2} × ℤˣ × ℤˣ → Fin 24 → ℤ :=
  fun p ↦ leechPairVector p.1.val.1 p.1.val.2 p.2.1 p.2.2

private theorem pairParam_injective : Function.Injective pairParam := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, s, t⟩ ⟨⟨⟨i', j'⟩, hij'⟩, s', t'⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (leechPairVector_inj hij hij').1 h
  rfl

private theorem leechPairVectors_eq_range : leechPairVectors = Set.range pairParam := by
  ext a
  constructor
  · rintro ⟨i, j, hij, s, t, rfl⟩
    exact ⟨⟨⟨(i, j), hij⟩, s, t⟩, rfl⟩
  · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, s, t⟩, rfl⟩
    exact ⟨i, j, hij, s, t, rfl⟩

private theorem card_lt_pairs : Fintype.card {p : Fin 24 × Fin 24 // p.1 < p.2} = 276 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  rfl

/-- **There are `1104` minimal vectors of the first shape**: `(24 choose 2) = 276` pairs of
coordinates, each with four choices of signs. -/
theorem ncard_leechPairVectors : leechPairVectors.ncard = 1104 := by
  rw [leechPairVectors_eq_range, Set.ncard_range_of_injective pairParam_injective, Nat.card_prod,
    Nat.card_prod, Nat.card_eq_fintype_card, card_lt_pairs, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- The parametrization of the second family by octads, the Golay codewords of weight eight, and
their sign patterns, the subwords of even weight. -/
private def octadParam :
    (Σ c : {c : Fin 24 → ZMod 2 //
        c ∈ (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) ∧ hammingNorm c = 8},
      {d : Fin 24 → ZMod 2 // (∀ k, c.val k = 0 → d k = 0) ∧ Even (hammingNorm d)}) →
      Fin 24 → ℤ :=
  fun p ↦ leechOctadVector p.1.val p.2.val

private theorem octadParam_injective : Function.Injective octadParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ h
  obtain ⟨rfl, rfl⟩ := (leechOctadVector_inj hd.1 hd'.1).1 h
  rfl

private theorem leechOctadVectors_eq_range : leechOctadVectors = Set.range octadParam := by
  ext a
  constructor
  · rintro ⟨c, hc, hc8, d, hdc, hd, rfl⟩
    exact ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩⟩, rfl⟩
    exact ⟨c, hc, hc8, d, hdc, hd, rfl⟩

/-- **There are `97152` minimal vectors of the second shape**: `759` octads, each with `2⁷`
sign patterns having an even number of minus signs. -/
theorem ncard_leechOctadVectors : leechOctadVectors.ncard = 97152 := by
  rw [leechOctadVectors_eq_range, Set.ncard_range_of_injective octadParam_injective,
    Nat.card_sigma_of_forall_card_eq (d := 2 ^ (8 - 1)) fun c ↦ by
      rw [natCard_binarySubword_even, c.property.2],
    ← Set.weightDistribution_def, weightDistribution_code]
  norm_num

/-- The parametrization of the third family by Golay codewords and a coordinate. -/
private def oddParam : TauCeti.BinaryGolay.code × Fin 24 → Fin 24 → ℤ :=
  fun p ↦ leechOddVector p.1 p.2

/-- The squared coordinates of a vector of the third shape: `9` at the distinguished coordinate
and `1` elsewhere. -/
theorem leechOddVector_sq (c : Fin 24 → ZMod 2) (j k : Fin 24) :
    leechOddVector c j k ^ 2 = if k = j then 9 else 1 := by
  by_cases hk : k = j
  · subst hk
    simp only [leechOddVector_apply, ↓reduceIte]
    generalize c k = x
    revert x
    decide
  · simp only [leechOddVector_apply, hk, ↓reduceIte]
    generalize c k = x
    revert x
    decide

private theorem oddParam_injective : Function.Injective oddParam := by
  rintro ⟨c, j⟩ ⟨c', j'⟩ h
  simp only [oddParam] at h
  -- The distinguished coordinate is the one where the square is `9`.
  have hj : j = j' := by
    by_contra hne
    have := congrArg (· ^ 2) (congrFun h j)
    simp only [leechOddVector_sq] at this
    simp [hne] at this
  subst hj
  refine Prod.ext (Subtype.ext (funext fun k ↦ ?_)) rfl
  have hk := congrFun h k
  simp only [leechOddVector_apply] at hk
  have hval : (c.val k).val = (c'.val k).val := by
    split_ifs at hk <;> omega
  exact ZMod.val_injective _ hval

private theorem leechOddVectors_eq_range : leechOddVectors = Set.range oddParam := by
  ext a
  constructor
  · rintro ⟨c, hc, j, rfl⟩
    exact ⟨(⟨c, hc⟩, j), rfl⟩
  · rintro ⟨⟨⟨c, hc⟩, j⟩, rfl⟩
    exact ⟨c, hc, j, rfl⟩

/-- **There are `98304` minimal vectors of the third shape**: one for each of the `4096` Golay
codewords and each of the `24` coordinates. -/
theorem ncard_leechOddVectors : leechOddVectors.ncard = 98304 := by
  rw [leechOddVectors_eq_range, Set.ncard_range_of_injective oddParam_injective, Nat.card_prod,
    natCard_code, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The three families are disjoint -/

/-- No vector has both of the first two shapes: the second has a coordinate `±2`, while the
coordinates of the first are `0` and `±4`. -/
theorem disjoint_leechPairVectors_leechOctadVectors :
    Disjoint leechPairVectors leechOctadVectors := by
  rw [Set.disjoint_left]
  rintro a ⟨i, j, -, s, t, rfl⟩ ⟨c, -, hc8, d, -, -, h⟩
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra! h0
    have : c = 0 := funext h0
    simp [this] at hc8
  obtain ⟨ε, hε⟩ := exists_units_leechOctadVector_eq d hk
  have hε' := Int.units_natAbs ε
  have h4 := leechPairVector_eq_zero_or i j s t k
  rw [← h] at h4
  omega

/-- The coordinates of a vector of the third shape are odd. -/
theorem odd_leechOddVector (c : Fin 24 → ZMod 2) (j k : Fin 24) :
    Odd (leechOddVector c j k) := by
  by_cases hk : k = j
  · subst hk
    simp only [leechOddVector_apply, ↓reduceIte]
    generalize c k = x
    revert x
    decide
  · simp only [leechOddVector_apply, hk, ↓reduceIte]
    generalize c k = x
    revert x
    decide

/-- The coordinates of a vector of the first shape are divisible by four. -/
theorem four_dvd_leechPairVector (i j : Fin 24) (s t : ℤˣ) (k : Fin 24) :
    4 ∣ leechPairVector i j s t k := by
  rw [leechPairVector_apply]
  split_ifs
  exacts [dvd_mul_right 4 _, dvd_mul_right 4 _, dvd_zero 4]

/-- The coordinates of a vector of the second shape are even. -/
theorem even_leechOctadVector (c d : Fin 24 → ZMod 2) (k : Fin 24) :
    Even (leechOctadVector c d k) := by
  rw [leechOctadVector_apply, mul_assoc]
  exact even_two_mul _

/-- **A minimal vector with an odd coordinate has the third shape**, in congruence coordinates:
the coordinates of the other two shapes are even. -/
theorem mem_leechOddVectors_of_odd {a : Fin 24 → ℤ}
    (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) {k : Fin 24}
    (hk : Odd (a k)) : a ∈ leechOddVectors := by
  rcases ha with (⟨i, j, -, s, t, rfl⟩ | ⟨c, -, -, d, -, -, rfl⟩) | ha
  · have h4 := four_dvd_leechPairVector i j s t k
    rw [Int.odd_iff] at hk
    omega
  · exact absurd (even_leechOctadVector c d k) (Int.not_even_iff_odd.mpr hk)
  · exact ha

/-- **A minimal vector with an even coordinate not divisible by four has the second shape**, in
congruence coordinates: the coordinates of the first shape are divisible by four, and those of the
third are odd. -/
theorem mem_leechOctadVectors_of_even_of_not_four_dvd {a : Fin 24 → ℤ}
    (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) {k : Fin 24}
    (hk : Even (a k)) (hk4 : ¬4 ∣ a k) : a ∈ leechOctadVectors := by
  rcases ha with (⟨i, j, -, s, t, rfl⟩ | ha) | ⟨c, -, j, rfl⟩
  · exact absurd (four_dvd_leechPairVector i j s t k) hk4
  · exact ha
  · exact absurd hk (Int.not_even_iff_odd.mpr (odd_leechOddVector c j k))

/-- **A minimal vector with a nonzero coordinate divisible by four has the first shape**, in
congruence coordinates: the coordinates of the second shape are `0` and `±2`, and those of the
third are odd. -/
theorem mem_leechPairVectors_of_four_dvd_of_ne_zero {a : Fin 24 → ℤ}
    (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) {k : Fin 24}
    (hk4 : 4 ∣ a k) (hk : a k ≠ 0) : a ∈ leechPairVectors := by
  rcases ha with (ha | ⟨c, -, -, d, -, -, rfl⟩) | ⟨c, -, j, rfl⟩
  · exact ha
  · have h := leechOctadVector_eq_zero_or c d k
    omega
  · have h := odd_leechOddVector c j k
    rw [Int.odd_iff] at h
    omega

/-- No vector has both the first and the third shape: the first is even, the third odd. -/
theorem disjoint_leechPairVectors_leechOddVectors :
    Disjoint leechPairVectors leechOddVectors := by
  rw [Set.disjoint_left]
  rintro a ⟨i, j, -, s, t, rfl⟩ ⟨c, -, j', h⟩
  have hodd := h ▸ odd_leechOddVector c j' 0
  rw [leechPairVector_apply] at hodd
  split_ifs at hodd <;> simp [Int.odd_iff] at hodd <;> omega

/-- No vector has both the second and the third shape: the second is even, the third odd. -/
theorem disjoint_leechOctadVectors_leechOddVectors :
    Disjoint leechOctadVectors leechOddVectors := by
  rw [Set.disjoint_left]
  rintro a ⟨c, -, -, d, -, -, rfl⟩ ⟨c', -, j, h⟩
  have hodd := h ▸ odd_leechOddVector c' j 0
  rw [leechOctadVector_apply, mul_assoc] at hodd
  exact Int.not_even_iff_odd.2 hodd (even_two_mul _)

/-! ### The kissing number -/

/-- The three families of minimal vectors have `196560` members altogether. -/
private theorem ncard_union_leechVectors :
    (leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors).ncard = 196560 := by
  have hP : leechPairVectors.Finite := leechPairVectors_eq_range ▸ Set.finite_range _
  have hO : leechOctadVectors.Finite := leechOctadVectors_eq_range ▸ Set.finite_range _
  have hD : leechOddVectors.Finite := leechOddVectors_eq_range ▸ Set.finite_range _
  rw [Set.ncard_union_eq _ (hP.union hO) hD, Set.ncard_union_eq _ hP hO, ncard_leechPairVectors,
    ncard_leechOctadVectors, ncard_leechOddVectors]
  · exact disjoint_leechPairVectors_leechOctadVectors
  · exact Disjoint.union_left disjoint_leechPairVectors_leechOddVectors
      disjoint_leechOctadVectors_leechOddVectors

/-- **Counting a norm shell of the Leech lattice in congruence coordinates.** If the lattice
vectors of norm `n` are exactly the halves `a / 2` of the integer vectors `a` of a set `S`, then
there are as many of them as elements of `S`, because halving is injective. -/
theorem ncard_vectorsOfNorm_leechLattice_eq {n : ℚ} {S : Set (Fin 24 → ℤ)}
    (hS : ∀ a ∈ S, (fun i ↦ (a i : ℚ) / 2) ∈ leechLattice.carrier)
    (h : ∀ x : leechLattice, x ∈ leechLattice.vectorsOfNorm n ↔
      ∃ a ∈ S, (x : Fin 24 → ℚ) = fun i ↦ (a i : ℚ) / 2) :
    (leechLattice.vectorsOfNorm n).ncard = S.ncard := by
  symm
  refine Set.ncard_congr (fun a ha ↦ ⟨fun i ↦ (a i : ℚ) / 2, hS a ha⟩)
    (fun a ha ↦ (h _).2 ⟨a, ha, rfl⟩) ?_ fun x hx ↦ ?_
  · intro a a' _ _ haa'
    funext i
    have := congrFun (congrArg Subtype.val haa') i
    simp only at this
    exact_mod_cast (div_left_inj₀ two_ne_zero).mp this
  · obtain ⟨a, ha, hxa⟩ := (h x).1 hx
    exact ⟨a, ha, Subtype.ext hxa.symm⟩

/-- **The Leech lattice has `196560` vectors of norm four.** -/
theorem ncard_vectorsOfNorm_four_leechLattice :
    (leechLattice.vectorsOfNorm 4).ncard = 196560 := by
  rw [ncard_vectorsOfNorm_leechLattice_eq
    (fun a ha ↦ ((intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff a).2 ha).1)
    mem_vectorsOfNorm_four_leechLattice_iff, ncard_union_leechVectors]

/-- The norm-four shell of the Leech lattice is finite. -/
instance instFiniteVectorsOfNormFourLeechLattice : Finite (leechLattice.vectorsOfNorm 4) :=
  (isPosDef_leechLattice.finite_vectorsOfNorm 4).to_subtype

/-- **The kissing number of the Leech lattice is `196560`.** -/
@[simp]
theorem kissingNumber_leechLattice : leechLattice.kissingNumber = 196560 := by
  rw [kissingNumber_eq_representationNumber (by simp), representationNumber_def,
    minimum_leechLattice, Nat.cast_ofNat, ncard_vectorsOfNorm_four_leechLattice]

end TauCeti
