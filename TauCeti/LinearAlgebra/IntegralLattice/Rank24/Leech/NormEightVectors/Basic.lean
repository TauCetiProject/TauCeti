/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors

/-!
# The vectors of norm eight of the Leech lattice

The Leech lattice `Λ ⊆ ℚ^(Fin 24)` has minimum `4`. Its shortest vectors on the coordinate axes
are the `48` vectors `±4 eᵢ`, of norm `8`. This file lists all the vectors of norm `8`. In the
congruence coordinates `x = a / 2` of `TauCeti.mem_leechLattice_carrier_iff_exists`, where the
norm is `∑ aᵢ² / 8`, such a vector is an integer vector `a` with `∑ aᵢ² = 64`, and there are eight
exhaustive families of them. The families are pairwise disjoint and are counted in
`TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors.Count`. Six lie in the even
class, where every coordinate of `a` is even:

* `TauCeti.leechAxisVectors`: one coordinate `±8`, the others `0`.
* `TauCeti.leechTetradVectors`: four coordinates `±4`, the others `0`.
* `TauCeti.leechOctadPairVectors`: the coordinates `±2` on an octad with an even number of minus
  signs, two coordinates `±4` off it, and `0` elsewhere.
* `TauCeti.leechTripledOctadVectors`: the coordinates `±2` on an octad with an odd number of minus
  signs, one of them tripled to `±6`, and `0` off it.
* `TauCeti.leechDodecadVectors`: the coordinates `±2` on a dodecad, a Golay codeword of weight
  twelve, with an odd number of minus signs, one coordinate `±4` off it, and `0` elsewhere.
* `TauCeti.leechHexadecadVectors`: the coordinates `±2` on a Golay codeword of weight sixteen
  with an even number of minus signs, and `0` off it.

Two lie in the odd class, where every coordinate of `a` is odd. Both start from the vector that is
`-1` on the support of a Golay codeword and `1` off it:

* `TauCeti.leechOddPentadVectors`: five coordinates are multiplied by `-3`.
* `TauCeti.leechOddTriadVectors`: one coordinate is multiplied by `5` and two others by `-3`.

The classification reads the congruence model coordinatewise. A vector `a = 2b` of the even class
has `∑ bᵢ² = 16`. If `b` reduces to the zero codeword then `b = 2w` with `∑ wᵢ² = 4`, which is
either one coordinate `±2` or four coordinates `±1`. Otherwise `b` reduces to a codeword `c` of
weight `8`, `12` or `16`, each of whose odd coordinates contributes at least one to `∑ bᵢ²`. The
excess `16 - wt c` is made up of the even coordinates `±2`, each contributing four, and the odd
coordinates `±3`, each contributing eight. This leaves four cases, and in each of them the sum
congruence becomes the stated parity of the minus signs. A vector `a = 2b + 𝟙` of the odd class
has `∑ bᵢ (bᵢ + 1) = 10`, where the summands are `0` for `aᵢ = ±1`, `2` for `aᵢ = ±3` and `6` for
`aᵢ = ±5`, so either five coordinates are `±3`, or one is `±5` and two are `±3`. Here the sum
congruence holds automatically, because Golay weights are divisible by four.

## Main definitions

* `TauCeti.leechAxisVectors`, `TauCeti.leechTetradVectors`, `TauCeti.leechOctadPairVectors`,
  `TauCeti.leechTripledOctadVectors`, `TauCeti.leechDodecadVectors`,
  `TauCeti.leechHexadecadVectors`, `TauCeti.leechOddPentadVectors`,
  `TauCeti.leechOddTriadVectors`: the eight families, as sets of integer vectors.
* `TauCeti.leechNormEightVectors`: their union.

## Main results

* `TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechAxisVectors` and
  its seven analogues, one for each family: a vector of the family halves into the Leech lattice
  and has `∑ aᵢ² = 64`.
* `TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff`: the
  classification of the vectors of norm `8` in congruence coordinates.
* `TauCeti.mem_vectorsOfNorm_eight_leechLattice_iff`: the same classification for vectors of the
  lattice.
* `TauCeti.abs_apply_mem_of_mem_leechAxisVectors` and its seven analogues: the absolute values
  that the coordinates of a vector of each family take.
* `TauCeti.mem_leechOddPentadVectors_union_leechOddTriadVectors_of_abs_apply_eq_three`,
  `TauCeti.mem_leechOddTriadVectors_of_abs_apply_eq_five` and
  `TauCeti.mem_leechTripledOctadVectors_of_abs_apply_eq_six`: a single coordinate `±3`, `±5` or
  `±6` of a vector of norm `8` restricts its family.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §11, and
  Chapter 10, §3.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

open Finset

namespace TauCeti

open BinaryGolay IntegralLattice

/-! ### The eight shapes -/

/-- The Leech vectors of norm `8` of shape `(±8, 0²³)`, in congruence coordinates. Halved, they
are the `48` vectors `±4 eᵢ`. -/
def leechAxisVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ i, ∃ s : ℤˣ, Pi.single i (8 * (s : ℤ)) = a}

/-- The Leech vectors of norm `8` of shape `(±4⁴, 0²⁰)`, in congruence coordinates: the
coordinates are `4` where `c` is `1` and `d` is `0`, `-4` where both are `1`, and `0` where `c` is
`0`, for a binary word `c` of weight four. -/
def leechTetradVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c d : Fin 24 → ZMod 2, hammingNorm c = 4 ∧ (∀ k, c k = 0 → d k = 0) ∧
    (fun k ↦ 2 * leechOctadVector c d k) = a}

/-- The Leech vectors of norm `8` of shape `(±2⁸, ±4², 0¹⁴)`, in congruence coordinates: `±2` on
an octad `c` with an even number of minus signs `d`, and `±4` at two coordinates off the octad. -/
def leechOctadPairVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 8 ∧
    ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Even (hammingNorm d) ∧
    ∃ i j, i < j ∧ c i = 0 ∧ c j = 0 ∧
    ∃ s t, leechOctadVector c d + leechPairVector i j s t = a}

/-- The Leech vectors of norm `8` of shape `(±6, ±2⁷, 0¹⁶)`, in congruence coordinates: `±2` on
an octad `c` with an odd number of minus signs `d`, tripled at one coordinate `j` of the octad. -/
def leechTripledOctadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 8 ∧
    ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
    ∃ j, c j ≠ 0 ∧ (fun k ↦ (if k = j then 3 else 1) * leechOctadVector c d k) = a}

/-- The Leech vectors of norm `8` of shape `(±2¹², ±4, 0¹¹)`, in congruence coordinates: `±2` on
a dodecad `c` with an odd number of minus signs `d`, and `±4` at one coordinate `j` off the
dodecad. -/
def leechDodecadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 12 ∧
    ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
    ∃ j, c j = 0 ∧ ∃ s : ℤˣ, leechOctadVector c d + Pi.single j (4 * (s : ℤ)) = a}

/-- The Leech vectors of norm `8` of shape `(±2¹⁶, 0⁸)`, in congruence coordinates: `±2` on a
Golay codeword `c` of weight sixteen with an even number of minus signs `d`. -/
def leechHexadecadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 16 ∧
    ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧
    Even (hammingNorm d) ∧ leechOctadVector c d = a}

/-- The Leech vectors of norm `8` of shape `(∓3⁵, ±1¹⁹)`, in congruence coordinates: the vector
that is `-1` where the Golay codeword `c` is `1` and `1` where it is `0`, multiplied by `-3` at
the five coordinates in `T`. -/
def leechOddPentadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, ∃ T : Finset (Fin 24), #T = 5 ∧
    (fun k ↦ (if k ∈ T then -3 else 1) * (1 - 2 * ((c k).val : ℤ))) = a}

/-- The Leech vectors of norm `8` of shape `(±5, ∓3², ±1²¹)`, in congruence coordinates: the
vector that is `-1` where the Golay codeword `c` is `1` and `1` where it is `0`, multiplied by `5`
at the coordinate `j` and by `-3` at the two coordinates in `T`. -/
def leechOddTriadVectors : Set (Fin 24 → ℤ) :=
  {a | ∃ c ∈ TauCeti.BinaryGolay.code, ∃ j, ∃ T : Finset (Fin 24), #T = 2 ∧ j ∉ T ∧
    (fun k ↦ (if k = j then 5 else if k ∈ T then -3 else 1) * (1 - 2 * ((c k).val : ℤ))) = a}

/-- Membership in the family of shape `(±8, 0²³)`. -/
@[simp]
theorem mem_leechAxisVectors {a : Fin 24 → ℤ} :
    a ∈ leechAxisVectors ↔ ∃ i, ∃ s : ℤˣ, Pi.single i (8 * (s : ℤ)) = a :=
  Iff.rfl

/-- Membership in the family of shape `(±4⁴, 0²⁰)`. -/
@[simp]
theorem mem_leechTetradVectors {a : Fin 24 → ℤ} :
    a ∈ leechTetradVectors ↔ ∃ c d : Fin 24 → ZMod 2, hammingNorm c = 4 ∧
      (∀ k, c k = 0 → d k = 0) ∧ (fun k ↦ 2 * leechOctadVector c d k) = a :=
  Iff.rfl

/-- Membership in the family of shape `(±2⁸, ±4², 0¹⁴)`. -/
@[simp]
theorem mem_leechOctadPairVectors {a : Fin 24 → ℤ} :
    a ∈ leechOctadPairVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 8 ∧
      ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Even (hammingNorm d) ∧
      ∃ i j, i < j ∧ c i = 0 ∧ c j = 0 ∧
      ∃ s t, leechOctadVector c d + leechPairVector i j s t = a :=
  Iff.rfl

/-- Membership in the family of shape `(±6, ±2⁷, 0¹⁶)`. -/
@[simp]
theorem mem_leechTripledOctadVectors {a : Fin 24 → ℤ} :
    a ∈ leechTripledOctadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 8 ∧
      ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
      ∃ j, c j ≠ 0 ∧ (fun k ↦ (if k = j then 3 else 1) * leechOctadVector c d k) = a :=
  Iff.rfl

/-- Membership in the family of shape `(±2¹², ±4, 0¹¹)`. -/
@[simp]
theorem mem_leechDodecadVectors {a : Fin 24 → ℤ} :
    a ∈ leechDodecadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 12 ∧
      ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d) ∧
      ∃ j, c j = 0 ∧ ∃ s : ℤˣ, leechOctadVector c d + Pi.single j (4 * (s : ℤ)) = a :=
  Iff.rfl

/-- Membership in the family of shape `(±2¹⁶, 0⁸)`. -/
@[simp]
theorem mem_leechHexadecadVectors {a : Fin 24 → ℤ} :
    a ∈ leechHexadecadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, hammingNorm c = 16 ∧
      ∃ d : Fin 24 → ZMod 2, (∀ k, c k = 0 → d k = 0) ∧
      Even (hammingNorm d) ∧ leechOctadVector c d = a :=
  Iff.rfl

/-- Membership in the family of shape `(∓3⁵, ±1¹⁹)`. -/
@[simp]
theorem mem_leechOddPentadVectors {a : Fin 24 → ℤ} :
    a ∈ leechOddPentadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, ∃ T : Finset (Fin 24), #T = 5 ∧
      (fun k ↦ (if k ∈ T then -3 else 1) * (1 - 2 * ((c k).val : ℤ))) = a :=
  Iff.rfl

/-- Membership in the family of shape `(±5, ∓3², ±1²¹)`. -/
@[simp]
theorem mem_leechOddTriadVectors {a : Fin 24 → ℤ} :
    a ∈ leechOddTriadVectors ↔ ∃ c ∈ TauCeti.BinaryGolay.code, ∃ j, ∃ T : Finset (Fin 24),
      #T = 2 ∧ j ∉ T ∧
      (fun k ↦ (if k = j then 5 else if k ∈ T then -3 else 1) * (1 - 2 * ((c k).val : ℤ))) = a :=
  Iff.rfl

/-! ### The union of the eight shapes -/

/-- The Leech vectors of norm `8`, in congruence coordinates: the union of the eight shapes. By
`TauCeti.intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff` these are exactly
the integer vectors `a` with `∑ aᵢ² = 64` that halve into the Leech lattice. -/
def leechNormEightVectors : Set (Fin 24 → ℤ) :=
  leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪ leechTripledOctadVectors ∪
    leechDodecadVectors ∪ leechHexadecadVectors ∪ leechOddPentadVectors ∪ leechOddTriadVectors

/-- A Leech vector of norm `8`, in congruence coordinates, has one of the eight shapes. -/
theorem mem_leechNormEightVectors {a : Fin 24 → ℤ} :
    a ∈ leechNormEightVectors ↔ a ∈ leechAxisVectors ∨ a ∈ leechTetradVectors ∨
      a ∈ leechOctadPairVectors ∨ a ∈ leechTripledOctadVectors ∨ a ∈ leechDodecadVectors ∨
      a ∈ leechHexadecadVectors ∨ a ∈ leechOddPentadVectors ∨ a ∈ leechOddTriadVectors := by
  simp only [leechNormEightVectors, Set.mem_union, or_assoc]

/-- The vectors of shape `(±8, 0²³)` are Leech vectors of norm `8`. -/
theorem leechAxisVectors_subset_leechNormEightVectors :
    leechAxisVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±4⁴, 0²⁰)` are Leech vectors of norm `8`. -/
theorem leechTetradVectors_subset_leechNormEightVectors :
    leechTetradVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±2⁸, ±4², 0¹⁴)` are Leech vectors of norm `8`. -/
theorem leechOctadPairVectors_subset_leechNormEightVectors :
    leechOctadPairVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±6, ±2⁷, 0¹⁶)` are Leech vectors of norm `8`. -/
theorem leechTripledOctadVectors_subset_leechNormEightVectors :
    leechTripledOctadVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±2¹², ±4, 0¹¹)` are Leech vectors of norm `8`. -/
theorem leechDodecadVectors_subset_leechNormEightVectors :
    leechDodecadVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±2¹⁶, 0⁸)` are Leech vectors of norm `8`. -/
theorem leechHexadecadVectors_subset_leechNormEightVectors :
    leechHexadecadVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(∓3⁵, ±1¹⁹)` are Leech vectors of norm `8`. -/
theorem leechOddPentadVectors_subset_leechNormEightVectors :
    leechOddPentadVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-- The vectors of shape `(±5, ∓3², ±1²¹)` are Leech vectors of norm `8`. -/
theorem leechOddTriadVectors_subset_leechNormEightVectors :
    leechOddTriadVectors ⊆ leechNormEightVectors :=
  fun _ h ↦ mem_leechNormEightVectors.mpr (by tauto)

/-! ### The eight shapes are vectors of norm eight -/

/-- A vector of shape `(±8, 0²³)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechAxisVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechAxisVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨i, s, rfl⟩ := h
  have hs := Int.units_coe_mul_self s
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (c := 0) (d := 0) (w := Pi.single i (2 * (s : ℤ))) (zero_mem _) (fun _ _ ↦ rfl) (fun k ↦ ?_)
    ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
      zero_mul, zero_add, Pi.single_apply]
    split_ifs <;> ring
  · rw [hammingNorm_zero, Fintype.sum_pi_single']
    exact ⟨s, by push_cast; ring⟩
  · simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add,
      hammingNorm_zero]
    linear_combination 64 * hs

/-- A vector of shape `(±4⁴, 0²⁰)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechTetradVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechTetradVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, d, h4, hdc, rfl⟩ := h
  have key : ∀ x y : ZMod 2, (x = 0 → y = 0) →
      (x.val : ℤ) * (1 - 2 * (y.val : ℤ)) = (x.val : ℤ) - 2 * (y.val : ℤ) ∧
      ((x.val : ℤ) * (1 - 2 * (y.val : ℤ))) ^ 2 = (x.val : ℤ) := by
    decide
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (c := 0) (d := 0) (w := fun k ↦ ((c k).val : ℤ) * (1 - 2 * ((d k).val : ℤ)))
    (zero_mem _) (fun _ _ ↦ rfl) (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
    ring
  · rw [hammingNorm_zero, sum_congr rfl fun k _ ↦ (key _ _ (hdc k)).1, sum_sub_distrib,
      ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_val_eq_hammingNorm, sum_val_eq_hammingNorm,
      h4, Int.even_iff]
    omega
  · rw [sum_congr rfl (g := fun k ↦ 2 * ((c k).val : ℤ)) fun k _ ↦ by
        simp only [leechOctadVector_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
        linear_combination 2 * (key _ _ (hdc k)).2,
      ← mul_sum, ← Nat.cast_sum, sum_val_eq_hammingNorm, hammingNorm_zero, h4]
    norm_num

/-- A vector of shape `(±2⁸, ±4², 0¹⁴)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOctadPairVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechOctadPairVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, h8, d, hdc, hd, i, j, hij, hi, hj, s, t, rfl⟩ := h
  have hs := Int.units_coe_mul_self s
  have ht := Int.units_coe_mul_self t
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (w := fun k ↦ if k = i then (s : ℤ) else if k = j then (t : ℤ) else 0)
    hc hdc (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [Pi.add_apply, leechPairVector_apply]
    split_ifs <;> ring
  · rw [Fintype.sum_eq_add i j hij.ne fun k hk ↦ by simp [hk.1, hk.2]]
    simp only [hij.ne', ↓reduceIte]
    -- The signs are odd: `omega` reads this off `natAbs s = 1` and `natAbs t = 1`.
    have hs' := Int.units_natAbs s
    have ht' := Int.units_natAbs t
    rw [Nat.even_iff] at hd
    rw [Int.even_iff]
    omega
  · rw [Fintype.sum_eq_add i j hij.ne fun k hk ↦ by simp [hk.1, hk.2]]
    simp only [hij.ne', ↓reduceIte, leechOctadVector_apply, hi, hj, ZMod.val_zero, Nat.cast_zero,
      mul_zero, zero_mul, zero_add, h8]
    linear_combination 16 * hs + 16 * ht

/-- A vector of shape `(±6, ±2⁷, 0¹⁶)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechTripledOctadVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechTripledOctadVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, h8, d, hdc, hd, j, hj, rfl⟩ := h
  have hcj : c j = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (c j))).resolve_left hj
  -- The sign `1 - 2dⱼ` at the tripled coordinate is odd and squares to one.
  have key : ∀ y : ZMod 2, (1 - 2 * (y.val : ℤ)) % 2 = 1 ∧
      (1 - 2 * (y.val : ℤ)) * (2 * ((1 : ZMod 2).val : ℤ) * (1 - 2 * (y.val : ℤ)) +
        2 * (1 - 2 * (y.val : ℤ))) = 4 := by
    decide
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (w := Pi.single j (1 - 2 * ((d j).val : ℤ))) hc hdc (fun k ↦ ?_) ?_).imp_right
    fun hsq ↦ hsq.trans ?_
  · simp only [Pi.single_apply]
    split_ifs with hk
    · rw [hk, leechOctadVector_apply, hcj, ZMod.val_one, Nat.cast_one]
      ring
    · ring
  · rw [Fintype.sum_pi_single', Int.even_iff]
    rw [Nat.odd_iff] at hd
    have := (key (d j)).1
    omega
  · simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      leechOctadVector_apply, hcj, (key (d j)).2, h8]
    norm_num

/-- A vector of shape `(±2¹², ±4, 0¹¹)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechDodecadVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechDodecadVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, h12, d, hdc, hd, j, hj, s, rfl⟩ := h
  have hs := Int.units_coe_mul_self s
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (w := Pi.single j (s : ℤ)) hc hdc (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  · rw [Fintype.sum_pi_single', Int.even_iff]
    -- The sign is odd: `omega` reads this off `natAbs s = 1`.
    have hs' := Int.units_natAbs s
    rw [Nat.odd_iff] at hd
    omega
  · simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      leechOctadVector_apply, hj, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add, h12]
    linear_combination 16 * hs

/-- A vector of shape `(±2¹⁶, 0⁸)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechHexadecadVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechHexadecadVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, h16, d, hdc, hd, rfl⟩ := h
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_leechOctadVector_add
    (w := 0) hc hdc (fun k ↦ by simp) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simpa using hd
  · simp [h16]

/-- A vector of shape `(∓3⁵, ±1¹⁹)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOddPentadVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechOddPentadVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, T, hT, rfl⟩ := h
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_one_add_four_mul
    (u := fun k ↦ if k ∈ T then -1 else 0) hc (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · split_ifs <;> ring
  · rw [Fintype.sum_ite_mem, sum_const, hT]
    decide
  · rw [sum_congr rfl (g := fun k ↦ if k ∈ T then (1 : ℤ) else 0) fun k _ ↦ by
        split_ifs <;> norm_num,
      Fintype.sum_ite_mem, sum_const, hT]
    norm_num

/-- A vector of shape `(±5, ∓3², ±1²¹)` halves into the Leech lattice and has `∑ aᵢ² = 64`. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOddTriadVectors
    {a : Fin 24 → ℤ} (h : a ∈ leechOddTriadVectors) :
    (fun k ↦ (a k : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ k, a k ^ 2 = 64 := by
  obtain ⟨c, hc, j, T, hT, hjT, rfl⟩ := h
  set u : Fin 24 → ℤ := fun k ↦ if k = j then 1 else if k ∈ T then -1 else 0
  -- Coordinatewise, `u` is the indicator of `j` minus that of `T`.
  have hu : ∀ k, u k = (if k = j then 1 else 0) - (if k ∈ T then 1 else 0) ∧
      u k * (2 * u k + 1) = 3 * (if k = j then 1 else 0) + (if k ∈ T then 1 else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp [u, hjT]
    · by_cases hkT : k ∈ T <;> simp [u, hk, hkT]
  refine (intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_eq_one_add_four_mul
    (u := u) hc (fun k ↦ ?_) ?_).imp_right fun hsq ↦ hsq.trans ?_
  · simp only [u]
    split_ifs <;> ring
  · rw [sum_congr rfl fun k _ ↦ (hu k).1]
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Fintype.sum_ite_mem, sum_const,
      hT]
    decide
  · rw [sum_congr rfl fun k _ ↦ (hu k).2]
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, Fintype.sum_ite_mem,
      sum_const, hT]
    norm_num

/-! ### Every vector of norm eight has one of the eight shapes -/

/-- The sign digit of an integer coordinate: `1` at `-1` and at `-3`, and `0` otherwise. For a
coordinate `x` with `x ^ 2 ≤ 9` it records the minus signs of the odd coordinates. -/
private def signDigit (x : ℤ) : ZMod 2 :=
  if x = -1 ∨ x = -3 then 1 else 0

/-- **The coordinates of the even class.** The table of an integer coordinate `x` with reduction
`c` modulo two and sign digit `d`, as it enters the classification of the even class. It holds
for every `x` with `x ^ 2 ≤ 9` (`signDigit_spec`). -/
private structure SignDigitSpec (x : ℤ) : Prop where
  /-- The sign digit vanishes where the reduction does. -/
  signDigit_eq_zero : (x : ZMod 2) = 0 → signDigit x = 0
  /-- Unless `x` is `±2` or `±3`, `2x` is the coordinate `2c (1 - 2d)` of `leechOctadVector`. -/
  two_mul_eq : x ^ 2 ≠ 4 → x ^ 2 ≠ 9 →
    2 * ((x : ZMod 2).val : ℤ) * (1 - 2 * ((signDigit x).val : ℤ)) = 2 * x
  /-- At `x = ±2` the reduction vanishes and `x` is twice a sign. -/
  of_sq_eq_four : x ^ 2 = 4 → (x : ZMod 2) = 0 ∧ ∃ s : ℤˣ, x = 2 * (s : ℤ)
  /-- At `x = ±3` the reduction does not vanish and `2x` is three times the coordinate
  `2c (1 - 2d)` of `leechOctadVector`. -/
  of_sq_eq_nine : x ^ 2 = 9 → (x : ZMod 2) ≠ 0 ∧
    3 * (2 * ((x : ZMod 2).val : ℤ) * (1 - 2 * ((signDigit x).val : ℤ))) = 2 * x
  /-- The square `x ^ 2` exceeds `c` by `4` at `±2` and by `8` at `±3`. -/
  sq_eq : x ^ 2 = ((x : ZMod 2).val : ℤ) + 4 * (if x ^ 2 = 4 then 1 else 0) +
    8 * (if x ^ 2 = 9 then 1 else 0)
  /-- The coordinate `x` is `c - 2d`, corrected by `±2` at `±2` and `±3`. -/
  eq_sub : x = ((x : ZMod 2).val : ℤ) - 2 * ((signDigit x).val : ℤ) +
    2 * (if x ^ 2 = 4 then 1 else 0) + 2 * (if x ^ 2 = 9 then 1 else 0) -
    4 * (if x = -2 ∨ x = -3 then 1 else 0)

/-- The table `SignDigitSpec` holds at every integer `x` with `x ^ 2 ≤ 9`, by inspection of the
seven values of `x`. -/
private theorem signDigit_spec {x : ℤ} (hx : x ^ 2 ≤ 9) : SignDigitSpec x := by
  obtain ⟨h1, h2⟩ :=
    abs_le_of_sq_le_sq' (hx.trans_eq (by norm_num : (9 : ℤ) = 3 ^ 2)) (by norm_num)
  interval_cases x <;> constructor <;> decide

/-- An integer vector with coordinates in `[-3, 3]` has `∑ bₖ² = wt(c) + 4P + 8Q`, where `c` is
its reduction modulo two, `P` counts the coordinates `±2` and `Q` the coordinates `±3`. -/
private theorem sum_sq_eq_of_sq_le_nine {b : Fin 24 → ℤ} (hx : ∀ k, b k ^ 2 ≤ 9) :
    ∑ k, b k ^ 2 = (hammingNorm fun k ↦ (b k : ZMod 2) : ℤ) +
      4 * (#{k | b k ^ 2 = 4} : ℤ) + 8 * (#{k | b k ^ 2 = 9} : ℤ) := by
  rw [sum_congr rfl fun k _ ↦ (signDigit_spec (hx k)).sq_eq]
  simp only [sum_add_distrib, ← mul_sum, sum_boole, ← Nat.cast_sum, sum_val_eq_hammingNorm]

/-- An integer vector with coordinates in `[-3, 3]` has `∑ bₖ = wt(c) - 2 wt(d) + 2P + 2Q - 4M`,
where `c` is its reduction modulo two, `d` its sign digits, `P` counts the coordinates `±2`, `Q`
the coordinates `±3` and `M` the coordinates `-2` and `-3`. -/
private theorem sum_eq_of_sq_le_nine {b : Fin 24 → ℤ} (hx : ∀ k, b k ^ 2 ≤ 9) :
    ∑ k, b k = (hammingNorm fun k ↦ (b k : ZMod 2) : ℤ) -
      2 * (hammingNorm fun k ↦ signDigit (b k) : ℤ) + 2 * (#{k | b k ^ 2 = 4} : ℤ) +
      2 * (#{k | b k ^ 2 = 9} : ℤ) - 4 * (#{k | b k = -2 ∨ b k = -3} : ℤ) := by
  rw [sum_congr rfl fun k _ ↦ (signDigit_spec (hx k)).eq_sub]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, ← Nat.cast_sum,
    sum_val_eq_hammingNorm]

/-- **The even class with zero reduction**: if `b = 2w` has `∑ bᵢ² = 16`, then `2b` has shape
`(±8, 0²³)` or `(±4⁴, 0²⁰)`. -/
private theorem two_mul_mem_of_reduction_eq_zero {b : Fin 24 → ℤ}
    (hc : (fun i ↦ (b i : ZMod 2)) = 0) (hsq : ∑ i, b i ^ 2 = 16) :
    (fun i ↦ 2 * b i) ∈ leechAxisVectors ∪ leechTetradVectors := by
  choose w hw using fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun hc i)
  have hw4 : ∑ i, w i ^ 2 = 4 := by
    simp_rw [hw, mul_pow, ← mul_sum] at hsq
    omega
  have hle : ∀ k, w k ^ 2 ≤ 4 := fun k ↦
    hw4 ▸ single_le_sum (f := fun i ↦ w i ^ 2) (fun i _ ↦ sq_nonneg (w i)) (mem_univ k)
  have hx : ∀ k, w k ^ 2 ≤ 9 := fun k ↦ (hle k).trans (by norm_num)
  by_cases h : ∃ j, w j ^ 2 = 4
  · -- One coordinate of `w` is `±2`, and the others vanish.
    obtain ⟨j, hj⟩ := h
    obtain ⟨-, s, hs⟩ := (signDigit_spec (hx j)).of_sq_eq_four hj
    have hrest : ∑ k ∈ univ.erase j, w k ^ 2 = 0 := by
      have := add_sum_erase univ (fun k ↦ w k ^ 2) (mem_univ j)
      omega
    have hzero : ∀ k, k ≠ j → w k = 0 := fun k hk ↦
      pow_eq_zero_iff (n := 2) two_ne_zero |>.mp <|
        (sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k)).mp hrest k
          (mem_erase.2 ⟨hk, mem_univ k⟩)
    refine Or.inl ⟨j, s, funext fun k ↦ ?_⟩
    rw [hw, Pi.single_apply]
    split_ifs with hk
    · rw [hk, hs]
      ring
    · rw [hzero k hk]
      ring
  · -- Every coordinate of `w` is `0` or `±1`, and four of them are `±1`.
    rw [not_exists] at h
    have h9 : ∀ k, w k ^ 2 ≠ 9 := fun k h9 ↦ by
      have := hle k
      omega
    refine Or.inr ⟨fun k ↦ (w k : ZMod 2), fun k ↦ signDigit (w k), ?_,
      fun k ↦ (signDigit_spec (hx k)).signDigit_eq_zero, funext fun k ↦ ?_⟩
    · have hcount := sum_sq_eq_of_sq_le_nine hx
      rw [hw4, card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ ↦ h k),
        card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ ↦ h9 k)] at hcount
      omega
    · rw [hw, leechOctadVector_apply]
      linear_combination 2 * (signDigit_spec (hx k)).two_mul_eq (h k) (h9 k)

/-- If `b` reduces to a nonzero Golay codeword and has `∑ bᵢ² = 16`, then every coordinate of `b`
lies in `[-3, 3]`: the odd coordinates, at least eight of them, each contribute at least one. -/
private theorem sq_le_nine_of_sum_sq_eq_sixteen {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hc : (fun i ↦ (b i : ZMod 2)) ≠ 0) (hsq : ∑ i, b i ^ 2 = 16) (k : Fin 24) :
    b k ^ 2 ≤ 9 := by
  have h8 := eight_le_hammingNorm hb hc
  have hsum : ∑ i, (b i ^ 2 - ((b i : ZMod 2).val : ℤ)) =
      16 - (hammingNorm fun i ↦ (b i : ZMod 2) : ℤ) := by
    rw [sum_sub_distrib, hsq, ← Nat.cast_sum, sum_val_eq_hammingNorm]
  -- The representative `bᵢ % 2` of the reduction is at most `|bᵢ|`, hence at most `bᵢ²`.
  have hle : ∀ i, ((b i : ZMod 2).val : ℤ) ≤ b i ^ 2 := fun i ↦ by
    have hval := ZMod.val_intCast (n := 2) (b i)
    have habs := Int.natAbs_le_self_sq (b i)
    omega
  have hk := single_le_sum (f := fun i ↦ b i ^ 2 - ((b i : ZMod 2).val : ℤ))
    (fun i _ ↦ sub_nonneg.2 (hle i)) (mem_univ k)
  have := (b k : ZMod 2).val_lt
  rw [hsum] at hk
  omega

/-- **The even class, shape `(±2⁸, ±4², 0¹⁴)`**: `b` is `±1` on an octad with an even number of
minus signs, `±2` at two coordinates `i < j`, and `0` elsewhere. -/
private theorem two_mul_mem_leechOctadPairVectors {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hwt : hammingNorm (fun i ↦ (b i : ZMod 2)) = 8) (hx : ∀ k, b k ^ 2 ≤ 9)
    (hd : Even (hammingNorm fun k ↦ signDigit (b k))) {i j : Fin 24} (hij : i < j)
    (h4 : ∀ k, b k ^ 2 = 4 ↔ k = i ∨ k = j) (h9 : ∀ k, b k ^ 2 ≠ 9) :
    (fun i ↦ 2 * b i) ∈ leechOctadPairVectors := by
  obtain ⟨hi, s, hs⟩ := (signDigit_spec (hx i)).of_sq_eq_four ((h4 i).2 (Or.inl rfl))
  obtain ⟨hj, t, ht⟩ := (signDigit_spec (hx j)).of_sq_eq_four ((h4 j).2 (Or.inr rfl))
  refine ⟨_, hb, hwt, fun k ↦ signDigit (b k), fun k ↦ (signDigit_spec (hx k)).signDigit_eq_zero,
    hd, i, j, hij, hi, hj, s, t, funext fun k ↦ ?_⟩
  simp only [Pi.add_apply, leechOctadVector_apply, leechPairVector_apply]
  split_ifs with hki hkj
  · rw [hki, hi, ZMod.val_zero, hs]
    push_cast
    ring
  · rw [hkj, hj, ZMod.val_zero, ht]
    push_cast
    ring
  · rw [(signDigit_spec (hx k)).two_mul_eq (mt (h4 k).1 (not_or.2 ⟨hki, hkj⟩)) (h9 k), add_zero]

/-- **The even class, shape `(±6, ±2⁷, 0¹⁶)`**: `b` is `±1` on an octad with an odd number of
minus signs, except for one coordinate `±3`, and `0` off the octad. -/
private theorem two_mul_mem_leechTripledOctadVectors {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hwt : hammingNorm (fun i ↦ (b i : ZMod 2)) = 8) (hx : ∀ k, b k ^ 2 ≤ 9)
    (hd : Odd (hammingNorm fun k ↦ signDigit (b k))) {j : Fin 24}
    (h9 : ∀ k, b k ^ 2 = 9 ↔ k = j) (h4 : ∀ k, b k ^ 2 ≠ 4) :
    (fun i ↦ 2 * b i) ∈ leechTripledOctadVectors := by
  obtain ⟨hj, hj3⟩ := (signDigit_spec (hx j)).of_sq_eq_nine ((h9 j).2 rfl)
  refine ⟨_, hb, hwt, fun k ↦ signDigit (b k), fun k ↦ (signDigit_spec (hx k)).signDigit_eq_zero,
    hd, j, hj, funext fun k ↦ ?_⟩
  simp only [leechOctadVector_apply]
  split_ifs with hk
  · rw [hk]
    exact hj3
  · rw [one_mul]
    exact (signDigit_spec (hx k)).two_mul_eq (h4 k) (mt (h9 k).1 hk)

/-- **The even class, shape `(±2¹², ±4, 0¹¹)`**: `b` is `±1` on a dodecad with an odd number of
minus signs, `±2` at one coordinate, and `0` elsewhere. -/
private theorem two_mul_mem_leechDodecadVectors {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hwt : hammingNorm (fun i ↦ (b i : ZMod 2)) = 12) (hx : ∀ k, b k ^ 2 ≤ 9)
    (hd : Odd (hammingNorm fun k ↦ signDigit (b k))) {j : Fin 24}
    (h4 : ∀ k, b k ^ 2 = 4 ↔ k = j) (h9 : ∀ k, b k ^ 2 ≠ 9) :
    (fun i ↦ 2 * b i) ∈ leechDodecadVectors := by
  obtain ⟨hj, s, hs⟩ := (signDigit_spec (hx j)).of_sq_eq_four ((h4 j).2 rfl)
  refine ⟨_, hb, hwt, fun k ↦ signDigit (b k), fun k ↦ (signDigit_spec (hx k)).signDigit_eq_zero,
    hd, j, hj, s, funext fun k ↦ ?_⟩
  simp only [Pi.add_apply, leechOctadVector_apply, Pi.single_apply]
  split_ifs with hk
  · rw [hk, hj, ZMod.val_zero, hs]
    push_cast
    ring
  · rw [(signDigit_spec (hx k)).two_mul_eq (mt (h4 k).1 hk) (h9 k), add_zero]

/-- **The even class with nonzero reduction**: if `b` reduces to a nonzero Golay codeword, has
`∑ bᵢ² = 16`, and `∑ 2bᵢ ≡ 0 (mod 8)`, then `2b` has one of the four shapes carried by a
codeword of weight `8`, `12` or `16`. -/
private theorem two_mul_mem_of_reduction_ne_zero {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hc : (fun i ↦ (b i : ZMod 2)) ≠ 0) (hsq : ∑ i, b i ^ 2 = 16)
    (hsum : ∑ i, 2 * b i ≡ 0 [ZMOD 8]) :
    (fun i ↦ 2 * b i) ∈ leechOctadPairVectors ∪ leechTripledOctadVectors ∪
      leechDodecadVectors ∪ leechHexadecadVectors := by
  have hx := sq_le_nine_of_sum_sq_eq_sixteen hb hc hsq
  have h8 := eight_le_hammingNorm hb hc
  obtain ⟨r, hr⟩ := BinaryCode.isDoublyEven_iff.mp isDoublyEven_code _ hb
  -- The excess `16 - wt(c)` is four times the number of `±2` plus eight times the number of `±3`.
  have hcount := sum_sq_eq_of_sq_le_nine hx
  rw [hsq] at hcount
  rw [← mul_sum, sum_eq_of_sq_le_nine hx, Int.ModEq] at hsum
  have h4 : #{k | b k ^ 2 = 4} = 0 → ∀ k, b k ^ 2 ≠ 4 := fun h k ↦
    filter_eq_empty_iff.1 (card_eq_zero.1 h) (mem_univ k)
  have h9 : #{k | b k ^ 2 = 9} = 0 → ∀ k, b k ^ 2 ≠ 9 := fun h k ↦
    filter_eq_empty_iff.1 (card_eq_zero.1 h) (mem_univ k)
  rcases (by omega : (hammingNorm (fun i ↦ (b i : ZMod 2)) = 16 ∧ #{k | b k ^ 2 = 4} = 0 ∧
        #{k | b k ^ 2 = 9} = 0) ∨
      (hammingNorm (fun i ↦ (b i : ZMod 2)) = 12 ∧ #{k | b k ^ 2 = 4} = 1 ∧
        #{k | b k ^ 2 = 9} = 0) ∨
      (hammingNorm (fun i ↦ (b i : ZMod 2)) = 8 ∧ #{k | b k ^ 2 = 4} = 2 ∧
        #{k | b k ^ 2 = 9} = 0) ∨
      (hammingNorm (fun i ↦ (b i : ZMod 2)) = 8 ∧ #{k | b k ^ 2 = 4} = 0 ∧
        #{k | b k ^ 2 = 9} = 1)) with
    ⟨hw, hP, hQ⟩ | ⟨hw, hP, hQ⟩ | ⟨hw, hP, hQ⟩ | ⟨hw, hP, hQ⟩
  · refine Or.inr ⟨_, hb, hw, fun k ↦ signDigit (b k),
      fun k ↦ (signDigit_spec (hx k)).signDigit_eq_zero, by rw [Nat.even_iff]; omega,
      funext fun k ↦ ?_⟩
    rw [leechOctadVector_apply]
    exact (signDigit_spec (hx k)).two_mul_eq (h4 hP k) (h9 hQ k)
  · obtain ⟨j, hj⟩ := card_eq_one.1 hP
    exact Or.inl (Or.inr (two_mul_mem_leechDodecadVectors hb hw hx (by rw [Nat.odd_iff]; omega)
      (fun k ↦ by simpa using Finset.ext_iff.1 hj k) (h9 hQ)))
  · obtain ⟨i, j, hij, hP'⟩ := card_eq_two.1 hP
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (pair_comm i j ▸ hP') (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    exact Or.inl (Or.inl (Or.inl (two_mul_mem_leechOctadPairVectors hb hw hx
      (by rw [Nat.even_iff]; omega) hlt (fun k ↦ by simpa using Finset.ext_iff.1 hP' k)
      (h9 hQ))))
  · obtain ⟨j, hj⟩ := card_eq_one.1 hQ
    exact Or.inl (Or.inl (Or.inr (two_mul_mem_leechTripledOctadVectors hb hw hx
      (by rw [Nat.odd_iff]; omega) (fun k ↦ by simpa using Finset.ext_iff.1 hj k) (h4 hP))))

/-- **The coordinates of the odd class.** Let `x` be an integer with `x (x + 1) ≤ 10`. Then
`x (x + 1)` is `2` at `1` and `-2`, `6` at `2` and `-3`, and `0` otherwise, and `2x + 1` is the
sign `1 - 2c`, for `c` the reduction of `x` modulo two, multiplied by `-3`, `5` and `1` in these
three cases. -/
private theorem two_mul_add_one_spec {x : ℤ} (hx : x * (x + 1) ≤ 10) :
    x * (x + 1) = 2 * (if x = 1 ∨ x = -2 then 1 else 0) +
      6 * (if x = 2 ∨ x = -3 then 1 else 0) ∧
    2 * x + 1 = (if x = 2 ∨ x = -3 then 5 else if x = 1 ∨ x = -2 then -3 else 1) *
      (1 - 2 * ((x : ZMod 2).val : ℤ)) := by
  have h1 : x ≤ 2 := by nlinarith
  have h2 : -3 ≤ x := by nlinarith
  interval_cases x <;> decide

/-- **The odd class**: if `b` reduces to a Golay codeword and `∑ (2bᵢ + 1)² = 64`, then `2b + 𝟙`
has shape `(∓3⁵, ±1¹⁹)` or `(±5, ∓3², ±1²¹)`. -/
private theorem two_mul_add_one_mem_of_sum_sq {b : Fin 24 → ℤ}
    (hb : (fun i ↦ (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code)
    (hsq : ∑ i, (2 * b i + 1) ^ 2 = 64) :
    (fun i ↦ 2 * b i + 1) ∈ leechOddPentadVectors ∪ leechOddTriadVectors := by
  -- With `tₖ = bₖ (bₖ + 1) ≥ 0`, `(2bₖ + 1)² = 1 + 4tₖ`, so `∑ tₖ = 10`.
  have hnonneg : ∀ k ∈ (univ : Finset (Fin 24)), 0 ≤ b k * (b k + 1) := fun k _ ↦ by
    rcases le_or_gt 0 (b k) with h | h <;> nlinarith
  have ht : ∑ k, b k * (b k + 1) = 10 := by
    rw [ConstructionB.sum_two_mul_add_one_sq, Fintype.card_fin] at hsq
    omega
  have hspec := fun k ↦ two_mul_add_one_spec (ht ▸ single_le_sum hnonneg (mem_univ k))
  -- Twice the number of coordinates `±3` plus six times the number of coordinates `±5` is `10`.
  have hcount : (10 : ℤ) = 2 * (#{k | b k = 1 ∨ b k = -2} : ℤ) +
      6 * (#{k | b k = 2 ∨ b k = -3} : ℤ) := by
    rw [← ht, sum_congr rfl fun k _ ↦ (hspec k).1]
    simp only [sum_add_distrib, ← mul_sum, sum_boole]
  rcases (by omega : (#{k | b k = 1 ∨ b k = -2} = 5 ∧ #{k | b k = 2 ∨ b k = -3} = 0) ∨
      (#{k | b k = 1 ∨ b k = -2} = 2 ∧ #{k | b k = 2 ∨ b k = -3} = 1)) with ⟨hT, hJ⟩ | ⟨hT, hJ⟩
  · refine Or.inl ⟨_, hb, ({k | b k = 1 ∨ b k = -2} : Finset (Fin 24)), hT, funext fun k ↦ ?_⟩
    have hk : ¬(b k = 2 ∨ b k = -3) := filter_eq_empty_iff.1 (card_eq_zero.1 hJ) (mem_univ k)
    rw [(hspec k).2]
    simp only [hk, ↓reduceIte, mem_filter, mem_univ, true_and]
  · obtain ⟨j, hj⟩ := card_eq_one.1 hJ
    have hj' : ∀ k, (b k = 2 ∨ b k = -3) ↔ k = j := fun k ↦ by
      simpa using Finset.ext_iff.1 hj k
    refine Or.inr ⟨_, hb, j, ({k | b k = 1 ∨ b k = -2} : Finset (Fin 24)), hT, ?_,
      funext fun k ↦ ?_⟩
    · have := (hj' j).2 rfl
      simp only [mem_filter, mem_univ, true_and]
      omega
    · rw [(hspec k).2]
      simp only [hj' k, mem_filter, mem_univ, true_and]

/-! ### The classification -/

/-- **The classification of the vectors of norm eight of the Leech lattice**, in congruence
coordinates: an integer vector `a` halves into a Leech lattice vector of norm `8`, that is with
`∑ aᵢ² = 64`, exactly when it has one of the eight shapes. -/
theorem intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff (a : Fin 24 → ℤ) :
    (fun i ↦ (a i : ℚ) / 2) ∈ leechLattice.carrier ∧ ∑ i, a i ^ 2 = 64 ↔
      a ∈ leechNormEightVectors := by
  rw [mem_leechNormEightVectors]
  constructor
  · rintro ⟨ha, hsq⟩
    obtain ⟨m, hm, b, hb, hsum, rfl⟩ := (intCast_div_two_mem_leechLattice_carrier_iff a).1 ha
    rcases hm with rfl | rfl
    · simp only [add_zero, mul_zero] at hsq hsum ⊢
      have hsq' : ∑ i, b i ^ 2 = 16 := by
        simp_rw [mul_pow, ← mul_sum] at hsq
        omega
      by_cases hc : (fun i ↦ (b i : ZMod 2)) = 0
      · have := two_mul_mem_of_reduction_eq_zero hc hsq'
        simp only [Set.mem_union] at this
        tauto
      · have := two_mul_mem_of_reduction_ne_zero hb hc hsq' hsum
        simp only [Set.mem_union] at this
        tauto
    · have := two_mul_add_one_mem_of_sum_sq hb hsq
      simp only [Set.mem_union] at this
      tauto
  · rintro (h | h | h | h | h | h | h | h)
    exacts [intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechAxisVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechTetradVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOctadPairVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechTripledOctadVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechDodecadVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechHexadecadVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOddPentadVectors h,
      intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_of_mem_leechOddTriadVectors h]

/-- **The vectors of norm eight of the Leech lattice**: a lattice vector has norm `8` exactly
when it is half of an integer vector of one of the eight shapes. -/
theorem mem_vectorsOfNorm_eight_leechLattice_iff (x : leechLattice) :
    x ∈ leechLattice.vectorsOfNorm 8 ↔
      ∃ a ∈ leechNormEightVectors, (x : Fin 24 → ℚ) = fun i ↦ (a i : ℚ) / 2 := by
  -- In congruence coordinates the norm `8` is `64 / 8`.
  have h8 : (8 : ℚ) = ((64 : ℤ) : ℚ) / 8 := by norm_num
  rw [h8, mem_vectorsOfNorm_leechLattice_iff]
  refine exists_congr fun a ↦ and_congr_left fun hxa ↦ ?_
  rw [← intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff a,
    and_iff_right (hxa ▸ x.property)]

/-! ### Coordinates of the eight shapes -/

/-- The coordinates of a vector of shape `(±8, 0²³)` are `0` and `±8`. -/
theorem abs_apply_mem_of_mem_leechAxisVectors {a : Fin 24 → ℤ} (ha : a ∈ leechAxisVectors)
    (k : Fin 24) : |a k| ∈ ({0, 8} : Set ℤ) := by
  obtain ⟨i, s, rfl⟩ := ha
  rw [Pi.single_apply]
  rcases Int.units_eq_one_or s with rfl | rfl <;> split_ifs <;> simp

/-- The coordinates of a vector of shape `(±4⁴, 0²⁰)` are `0` and `±4`. -/
theorem abs_apply_mem_of_mem_leechTetradVectors {a : Fin 24 → ℤ} (ha : a ∈ leechTetradVectors)
    (k : Fin 24) : |a k| ∈ ({0, 4} : Set ℤ) := by
  obtain ⟨c, d, -, -, rfl⟩ := ha
  rw [abs_mul, abs_leechOctadVector]
  rcases (c k).eq_zero_or_eq_one with h | h <;> simp [h, ZMod.val_one]

/-- The coordinates of a vector of shape `(±2⁸, ±4², 0¹⁴)` are `0`, `±2` and `±4`. -/
theorem abs_apply_mem_of_mem_leechOctadPairVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOctadPairVectors) (k : Fin 24) : |a k| ∈ ({0, 2, 4} : Set ℤ) := by
  obtain ⟨c, -, -, d, -, -, i, j, -, hi, hj, s, t, rfl⟩ := ha
  have hoct := abs_leechOctadVector c d k
  rcases (c k).eq_zero_or_eq_one with h | h
  · -- Off the octad the coordinate is that of the pair vector.
    rw [h, ZMod.val_zero, Nat.cast_zero, mul_zero, abs_eq_zero] at hoct
    rw [Pi.add_apply, hoct, zero_add, leechPairVector_apply]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      split_ifs <;> simp
  · -- On the octad the pair vector vanishes.
    have hki : k ≠ i := fun hki ↦ by simp [hki, hi] at h
    have hkj : k ≠ j := fun hkj ↦ by simp [hkj, hj] at h
    rw [Pi.add_apply, leechPairVector_apply]
    simp only [hki, hkj, ↓reduceIte, add_zero]
    rw [hoct, h]
    simp [ZMod.val_one]

/-- The coordinates of a vector of shape `(±6, ±2⁷, 0¹⁶)` are `0`, `±2` and `±6`. -/
theorem abs_apply_mem_of_mem_leechTripledOctadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechTripledOctadVectors) (k : Fin 24) : |a k| ∈ ({0, 2, 6} : Set ℤ) := by
  obtain ⟨c, -, -, d, -, -, j, -, rfl⟩ := ha
  rw [abs_mul, abs_leechOctadVector]
  rcases (c k).eq_zero_or_eq_one with h | h <;> split_ifs <;> simp [h, ZMod.val_one]

/-- The coordinates of a vector of shape `(±2¹², ±4, 0¹¹)` are `0`, `±2` and `±4`. -/
theorem abs_apply_mem_of_mem_leechDodecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechDodecadVectors) (k : Fin 24) : |a k| ∈ ({0, 2, 4} : Set ℤ) := by
  obtain ⟨c, -, -, d, -, -, j, hj, s, rfl⟩ := ha
  have hoct := abs_leechOctadVector c d k
  rcases (c k).eq_zero_or_eq_one with h | h
  · -- Off the dodecad the coordinate is `0` or `±4`.
    rw [h, ZMod.val_zero, Nat.cast_zero, mul_zero, abs_eq_zero] at hoct
    rw [Pi.add_apply, hoct, zero_add, Pi.single_apply]
    rcases Int.units_eq_one_or s with rfl | rfl <;> split_ifs <;> simp
  · -- On the dodecad the extra coordinate vanishes.
    have hkj : k ≠ j := fun hkj ↦ by simp [hkj, hj] at h
    rw [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero, hoct, h]
    simp [ZMod.val_one]

/-- The coordinates of a vector of shape `(±2¹⁶, 0⁸)` are `0` and `±2`. -/
theorem abs_apply_mem_of_mem_leechHexadecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechHexadecadVectors) (k : Fin 24) : |a k| ∈ ({0, 2} : Set ℤ) := by
  obtain ⟨c, -, -, d, -, -, rfl⟩ := ha
  rw [abs_leechOctadVector]
  rcases (c k).eq_zero_or_eq_one with h | h <;> simp [h, ZMod.val_one]

/-- The coordinates of a vector of shape `(∓3⁵, ±1¹⁹)` are `±1` and `±3`. -/
theorem abs_apply_mem_of_mem_leechOddPentadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddPentadVectors) (k : Fin 24) : |a k| ∈ ({1, 3} : Set ℤ) := by
  obtain ⟨c, -, T, -, rfl⟩ := ha
  beta_reduce
  rcases (c k).eq_zero_or_eq_one with h | h <;> split_ifs <;> simp [h, ZMod.val_one]

/-- The coordinates of a vector of shape `(±5, ∓3², ±1²¹)` are `±1`, `±3` and `±5`. -/
theorem abs_apply_mem_of_mem_leechOddTriadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddTriadVectors) (k : Fin 24) : |a k| ∈ ({1, 3, 5} : Set ℤ) := by
  obtain ⟨c, -, j, T, -, -, rfl⟩ := ha
  beta_reduce
  rcases (c k).eq_zero_or_eq_one with h | h <;> split_ifs <;> simp [h, ZMod.val_one]

/-! ### Reading a shape off one coordinate -/

/-- **A vector of norm eight with a coordinate `±3` has one of the two odd shapes**, in
congruence coordinates: the coordinates of the six even shapes are even. -/
theorem mem_leechOddPentadVectors_union_leechOddTriadVectors_of_abs_apply_eq_three
    {a : Fin 24 → ℤ} (ha : a ∈ leechNormEightVectors) {k : Fin 24} (hk : |a k| = 3) :
    a ∈ leechOddPentadVectors ∪ leechOddTriadVectors := by
  rcases mem_leechNormEightVectors.mp ha with h | h | h | h | h | h | h | h
  · simpa [hk] using abs_apply_mem_of_mem_leechAxisVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechTetradVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOctadPairVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechTripledOctadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechDodecadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechHexadecadVectors h k
  · exact .inl h
  · exact .inr h

/-- **A vector of norm eight with a coordinate `±5` has the shape `(±5, ∓3², ±1²¹)`**, in
congruence coordinates. -/
theorem mem_leechOddTriadVectors_of_abs_apply_eq_five {a : Fin 24 → ℤ}
    (ha : a ∈ leechNormEightVectors) {k : Fin 24} (hk : |a k| = 5) :
    a ∈ leechOddTriadVectors := by
  rcases mem_leechNormEightVectors.mp ha with h | h | h | h | h | h | h | h
  · simpa [hk] using abs_apply_mem_of_mem_leechAxisVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechTetradVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOctadPairVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechTripledOctadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechDodecadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechHexadecadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOddPentadVectors h k
  · exact h

/-- **A vector of norm eight with a coordinate `±6` has the shape `(±6, ±2⁷, 0¹⁶)`**, in
congruence coordinates. -/
theorem mem_leechTripledOctadVectors_of_abs_apply_eq_six {a : Fin 24 → ℤ}
    (ha : a ∈ leechNormEightVectors) {k : Fin 24} (hk : |a k| = 6) :
    a ∈ leechTripledOctadVectors := by
  rcases mem_leechNormEightVectors.mp ha with h | h | h | h | h | h | h | h
  · simpa [hk] using abs_apply_mem_of_mem_leechAxisVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechTetradVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOctadPairVectors h k
  · exact h
  · simpa [hk] using abs_apply_mem_of_mem_leechDodecadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechHexadecadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOddPentadVectors h k
  · simpa [hk] using abs_apply_mem_of_mem_leechOddTriadVectors h k

end TauCeti
