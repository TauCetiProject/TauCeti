/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors.Basic
import TauCeti.InformationTheory.Coding.Binary.Subword

/-!
# The number of vectors of norm eight of the Leech lattice

The Leech lattice has `398034000` vectors of norm `8`. They are the eight families of
`TauCeti.mem_vectorsOfNorm_eight_leechLattice_iff`, in the congruence coordinates `x = a / 2`, and
this file counts each family and shows that the families are pairwise disjoint.

| family | shape | count |
| --- | --- | --- |
| `TauCeti.leechAxisVectors` | `(±8, 0²³)` | `24 · 2 = 48` |
| `TauCeti.leechTetradVectors` | `(±4⁴, 0²⁰)` | `(24 choose 4) · 2⁴ = 170016` |
| `TauCeti.leechOctadPairVectors` | `(±2⁸, ±4², 0¹⁴)` | `759 · 2⁷ · (16 choose 2) · 2² = 46632960` |
| `TauCeti.leechTripledOctadVectors` | `(±6, ±2⁷, 0¹⁶)` | `759 · 2⁷ · 8 = 777216` |
| `TauCeti.leechDodecadVectors` | `(±2¹², ±4, 0¹¹)` | `2576 · 2¹¹ · 12 · 2 = 126615552` |
| `TauCeti.leechHexadecadVectors` | `(±2¹⁶, 0⁸)` | `759 · 2¹⁵ = 24870912` |
| `TauCeti.leechOddPentadVectors` | `(±3⁵, ±1¹⁹)` | `4096 · (24 choose 5) = 174096384` |
| `TauCeti.leechOddTriadVectors` | `(±5, ±3², ±1²¹)` | `4096 · (24 choose 2) · 22 = 24870912` |

Each family is the range of an injective parametrization by a Golay codeword of the stated weight
(or an arbitrary word of weight four), a sign pattern of prescribed parity on its support, and the
positions and signs of the exceptional coordinates. The counts use the `759`, `2576` and `759`
Golay codewords of weights `8`, `12` and `16` and the `4096` codewords in all, from
`TauCeti.BinaryGolay.weightDistribution_code` and `TauCeti.BinaryGolay.natCard_code`, and the
counts of subwords of `TauCeti.natCard_binarySubword_even`.

Injectivity and disjointness both read the vector `a` coordinatewise. For a vector
`leechOctadVector c d + e` of the even class, with `e` divisible by four, the support of `c` is
the set of coordinates of `a` not divisible by four (`TauCeti.four_dvd_leechOctadVector_iff`), so
`a` determines `c`, and then `d` and `e` (`TauCeti.leechOctadVector_add_inj`). The number of
coordinates not divisible by four is therefore `0`, `0`, `8`, `8`, `12` and `16` on the six even
families, and it is `24` on the two odd ones. Within each of the three pairs of families that this
number does not separate, exactly one has a coordinate of absolute value at least `5`.

The orbit of `4 e₀` under the isometry group `Co₀` of the Leech lattice lies among the vectors
of norm `8`, so this count is the size of that orbit once `Co₀` is known to be transitive on
them. This is the count behind the order of `Co₀`.

## Main results

* `TauCeti.ncard_leechAxisVectors` and its seven analogues: the counts of the eight families.
* `TauCeti.pairwise_disjoint_leechNormEightVectors`: the eight families are pairwise disjoint.
* `TauCeti.ncard_vectorsOfNorm_eight_leechLattice`: the Leech lattice has `398034000` vectors of
  norm `8`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §11, and
  Chapter 10, §3.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

open Finset

namespace TauCeti

open BinaryGolay IntegralLattice

/-! ### Exceptional coordinates -/

/-- The pair part of a vector `(±2⁸, ±4², 0¹⁴)`: a vector of the first shape whose two
distinguished coordinates lie off the support of `c` is divisible by four, vanishes on the support
of `c`, and has coordinates of absolute value at most four. -/
private theorem leechPairVector_off_support {c : Fin 24 → ZMod 2} {i j : Fin 24}
    (hi : c i = 0) (hj : c j = 0) (s t : ℤˣ) (k : Fin 24) :
    4 ∣ leechPairVector i j s t k ∧ (c k ≠ 0 → leechPairVector i j s t k = 0) ∧
      leechPairVector i j s t k ^ 2 ≤ 16 := by
  refine ⟨?_, fun hk ↦ ?_, ?_⟩
  · rw [leechPairVector_apply]
    split_ifs
    exacts [dvd_mul_right _ _, dvd_mul_right _ _, dvd_zero _]
  · by_contra h0
    rcases (leechPairVector_ne_zero_iff i j s t k).1 h0 with rfl | rfl
    exacts [hk hi, hk hj]
  · rw [leechPairVector_apply]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      split_ifs <;> norm_num

/-- A coordinate vector with a nonzero multiple of a sign as its entry determines its coordinate
and its sign. -/
private theorem single_mul_units_inj {n : ℤ} (hn : n ≠ 0) {i i' : Fin 24} {s s' : ℤˣ}
    (h : (Pi.single i (n * (s : ℤ)) : Fin 24 → ℤ) = Pi.single i' (n * (s' : ℤ))) :
    i = i' ∧ s = s' := by
  have hi : i = i' := by
    by_contra hne
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    exact mul_ne_zero hn s.ne_zero this
  subst hi
  have := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_same] at this
  exact ⟨rfl, Units.ext (mul_left_cancel₀ hn this)⟩

/-- A coordinate vector at a coordinate off the support of `c` vanishes on the support. -/
private theorem single_eq_zero_of_ne_zero {c : Fin 24 → ZMod 2} {j : Fin 24} (hj : c j = 0)
    (x : ℤ) {k : Fin 24} (hk : c k ≠ 0) : (Pi.single j x : Fin 24 → ℤ) k = 0 := by
  have hkj : k ≠ j := by
    rintro rfl
    exact hk hj
  simp only [Pi.single_apply, hkj, ↓reduceIte]

/-- Every coordinate of a coordinate vector with entry `4s` is divisible by four. -/
private theorem four_dvd_single (j : Fin 24) (s : ℤˣ) (k : Fin 24) :
    4 ∣ (Pi.single j (4 * (s : ℤ)) : Fin 24 → ℤ) k := by
  rw [Pi.single_apply]
  split_ifs
  exacts [dvd_mul_right _ _, dvd_zero _]

/-- The value `m (1 - 2x)` with `m` one of `1`, `-3` and `5` and `x` a binary digit determines
`m` and `x`: the six values are `±1`, `∓3` and `±5`. -/
private theorem oddCoord_inj {m m' : ℤ} (hm : m = 1 ∨ m = -3 ∨ m = 5)
    (hm' : m' = 1 ∨ m' = -3 ∨ m' = 5) {x x' : ZMod 2}
    (h : m * (1 - 2 * (x.val : ℤ)) = m' * (1 - 2 * (x'.val : ℤ))) : m = m' ∧ x = x' := by
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;> revert x x' <;> decide

/-! ### Counting the eight families -/

/-- The Golay codewords of weight `w`. -/
private abbrev GolayWord (w : ℕ) : Type :=
  {c : Fin 24 → ZMod 2 //
    c ∈ (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) ∧ hammingNorm c = w}

/-- The sign patterns with an even number of minus signs on the support of `c`. -/
private abbrev EvenSigns (c : Fin 24 → ZMod 2) : Type :=
  {d : Fin 24 → ZMod 2 // (∀ k, c k = 0 → d k = 0) ∧ Even (hammingNorm d)}

/-- The sign patterns with an odd number of minus signs on the support of `c`. -/
private abbrev OddSigns (c : Fin 24 → ZMod 2) : Type :=
  {d : Fin 24 → ZMod 2 // (∀ k, c k = 0 → d k = 0) ∧ Odd (hammingNorm d)}

/-- The increasing pairs of coordinates off the support of `c`. -/
private abbrev OffPairs (c : Fin 24 → ZMod 2) : Type :=
  {p : {k // c k = 0} × {k // c k = 0} // p.1 < p.2}

private theorem natCard_golayWord_eight : Nat.card (GolayWord 8) = 759 := by
  rw [← Set.weightDistribution_def, weightDistribution_code]
  norm_num

private theorem natCard_golayWord_twelve : Nat.card (GolayWord 12) = 2576 := by
  rw [← Set.weightDistribution_def, weightDistribution_code]
  norm_num

private theorem natCard_golayWord_sixteen : Nat.card (GolayWord 16) = 759 := by
  rw [← Set.weightDistribution_def, weightDistribution_code]
  norm_num

private theorem natCard_offPairs (c : Fin 24 → ZMod 2) :
    Nat.card (OffPairs c) = (24 - hammingNorm c).choose 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
    ← Nat.card_eq_fintype_card, natCard_subtype_apply_eq_zero, Fintype.card_fin]

/-- The parametrization of the vectors `(±8, 0²³)` by a coordinate and a sign. -/
private def axisParam : Fin 24 × ℤˣ → Fin 24 → ℤ :=
  fun p ↦ Pi.single p.1 (8 * (p.2 : ℤ))

private theorem axisParam_injective : Function.Injective axisParam := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  obtain ⟨rfl, rfl⟩ := single_mul_units_inj (by norm_num) h
  rfl

private theorem leechAxisVectors_eq_range : leechAxisVectors = Set.range axisParam := by
  ext a
  rw [mem_leechAxisVectors]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨(i, s), rfl⟩
  · rintro ⟨⟨i, s⟩, rfl⟩
    exact ⟨i, s, rfl⟩

/-- **There are `48` vectors of norm eight of shape `(±8, 0²³)`.** -/
theorem ncard_leechAxisVectors : leechAxisVectors.ncard = 48 := by
  rw [leechAxisVectors_eq_range, Set.ncard_range_of_injective axisParam_injective, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The parametrization of the vectors `(±4⁴, 0²⁰)` by a word of weight four and a subword. -/
private def tetradParam : (Σ c : {c : Fin 24 → ZMod 2 // hammingNorm c = 4},
    {d : Fin 24 → ZMod 2 // ∀ k, c.val k = 0 → d k = 0}) → Fin 24 → ℤ :=
  fun p k ↦ 2 * leechOctadVector p.1.val p.2.val k

private theorem tetradParam_injective : Function.Injective tetradParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ h
  obtain ⟨rfl, rfl⟩ := (leechOctadVector_inj hd hd').1
    (funext fun k ↦ mul_left_cancel₀ two_ne_zero (congrFun h k))
  rfl

private theorem leechTetradVectors_eq_range : leechTetradVectors = Set.range tetradParam := by
  ext a
  rw [mem_leechTetradVectors]
  constructor
  · rintro ⟨c, d, hc, hd, rfl⟩
    exact ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩
    exact ⟨c, d, hc, hd, rfl⟩

/-- **There are `170016` vectors of norm eight of shape `(±4⁴, 0²⁰)`**: `(24 choose 4) = 10626`
sets of four coordinates, each with `2⁴` choices of signs. -/
theorem ncard_leechTetradVectors : leechTetradVectors.ncard = 170016 := by
  have : Fintype {c : Fin 24 → ZMod 2 // hammingNorm c = 4} := Fintype.ofFinite _
  have hfiber (c : {c : Fin 24 → ZMod 2 // hammingNorm c = 4}) :
      Nat.card {d : Fin 24 → ZMod 2 // ∀ k, c.val k = 0 → d k = 0} = 16 := by
    rw [natCard_binarySubword, c.property]
    rfl
  rw [leechTetradVectors_eq_range, Set.ncard_range_of_injective tetradParam_injective,
    Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_hammingNorm_eq, Fintype.card_fin]
  decide

/-- The parametrization of the vectors `(±2⁸, ±4², 0¹⁴)` by an octad, an even sign pattern on it,
two coordinates off it and their signs. -/
private def octadPairParam :
    (Σ c : GolayWord 8, EvenSigns c.val × OffPairs c.val × ℤˣ × ℤˣ) → Fin 24 → ℤ :=
  fun p ↦ leechOctadVector p.1.val p.2.1.val +
    leechPairVector p.2.2.1.val.1 p.2.2.1.val.2 p.2.2.2.1 p.2.2.2.2

private theorem octadPairParam_injective : Function.Injective octadPairParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩, s, t⟩
    ⟨⟨c', hc'⟩, ⟨d', hd'⟩, ⟨⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩, hij'⟩, s', t'⟩ h
  have hp := leechPairVector_off_support hi hj s t
  have hp' := leechPairVector_off_support hi' hj' s' t'
  obtain ⟨rfl, rfl, he⟩ := (leechOctadVector_add_inj hd.1 hd'.1 (fun k ↦ (hp k).1)
    (fun k ↦ (hp' k).1) (fun k ↦ (hp k).2.1) (fun k ↦ (hp' k).2.1)).1 h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (leechPairVector_inj hij hij').1 he
  rfl

private theorem leechOctadPairVectors_eq_range :
    leechOctadPairVectors = Set.range octadPairParam := by
  ext a
  rw [mem_leechOctadPairVectors]
  constructor
  · rintro ⟨c, hc, hc8, d, hdc, hd, i, j, hij, hi, hj, s, t, rfl⟩
    exact ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩, ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩, s, t⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩, ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩, s, t⟩, rfl⟩
    exact ⟨c, hc, hc8, d, hdc, hd, i, j, hij, hi, hj, s, t, rfl⟩

/-- **There are `46632960` vectors of norm eight of shape `(±2⁸, ±4², 0¹⁴)`**: `759` octads, each
with `2⁷` even sign patterns, `(16 choose 2) = 120` pairs of coordinates off the octad and four
choices of their signs. -/
theorem ncard_leechOctadPairVectors : leechOctadPairVectors.ncard = 46632960 := by
  have : Fintype (GolayWord 8) := Fintype.ofFinite _
  have hfiber (c : GolayWord 8) :
      Nat.card (EvenSigns c.val × OffPairs c.val × ℤˣ × ℤˣ) = 61440 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, natCard_binarySubword_even, natCard_offPairs,
      c.property.2, Nat.card_eq_fintype_card, Fintype.card_units_int]
    decide
  rw [leechOctadPairVectors_eq_range, Set.ncard_range_of_injective octadPairParam_injective,
    Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_golayWord_eight]

/-- The parametrization of the vectors `(±6, ±2⁷, 0¹⁶)` by an octad, an odd sign pattern on it and
the tripled coordinate. -/
private def tripledOctadParam :
    (Σ c : GolayWord 8, OddSigns c.val × {j // c.val j ≠ 0}) → Fin 24 → ℤ :=
  fun p k ↦ (if k = p.2.2.val then 3 else 1) * leechOctadVector p.1.val p.2.1.val k

private theorem tripledOctadParam_injective : Function.Injective tripledOctadParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨j, hj⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩, ⟨j', hj'⟩⟩ h
  -- Coordinatewise, the value `0`, `±2` or `±6` determines the two digits and the multiplier.
  have key : ∀ m m' : ℤ, m = 1 ∨ m = 3 → m' = 1 ∨ m' = 3 → ∀ x y x' y' : ZMod 2,
      (x = 0 → y = 0) → (x' = 0 → y' = 0) →
      m * (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ))) =
        m' * (2 * (x'.val : ℤ) * (1 - 2 * (y'.val : ℤ))) →
          x = x' ∧ y = y' ∧ (x = 0 ∨ m = m') := by
    rintro m m' (rfl | rfl) (rfl | rfl) <;> decide
  have hmul : ∀ (k j : Fin 24), (if k = j then (3 : ℤ) else 1) = 1 ∨
      (if k = j then (3 : ℤ) else 1) = 3 := fun k j ↦ by
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have hcoord : ∀ k, c k = c' k ∧ d k = d' k ∧ (c k = 0 ∨
      (if k = j then (3 : ℤ) else 1) = if k = j' then 3 else 1) := fun k ↦ by
    have hk := congrFun h k
    simp only [tripledOctadParam, leechOctadVector_apply] at hk
    exact key _ _ (hmul k j) (hmul k j') _ _ _ _ (hd.1 k) (hd'.1 k) hk
  obtain rfl : c = c' := funext fun k ↦ (hcoord k).1
  obtain rfl : d = d' := funext fun k ↦ (hcoord k).2.1
  obtain rfl : j = j' := by
    by_contra hne
    have := (hcoord j).2.2.resolve_left hj
    simp [hne] at this
  rfl

private theorem leechTripledOctadVectors_eq_range :
    leechTripledOctadVectors = Set.range tripledOctadParam := by
  ext a
  rw [mem_leechTripledOctadVectors]
  constructor
  · rintro ⟨c, hc, hc8, d, hdc, hd, j, hj, rfl⟩
    exact ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩, ⟨j, hj⟩⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc, hc8⟩, ⟨d, hdc, hd⟩, ⟨j, hj⟩⟩, rfl⟩
    exact ⟨c, hc, hc8, d, hdc, hd, j, hj, rfl⟩

/-- **There are `777216` vectors of norm eight of shape `(±6, ±2⁷, 0¹⁶)`**: `759` octads, each
with `2⁷` odd sign patterns and eight choices of the tripled coordinate. -/
theorem ncard_leechTripledOctadVectors : leechTripledOctadVectors.ncard = 777216 := by
  have : Fintype (GolayWord 8) := Fintype.ofFinite _
  have hfiber (c : GolayWord 8) : Nat.card (OddSigns c.val × {j // c.val j ≠ 0}) = 1024 := by
    have hc : c.val ≠ 0 := hammingNorm_ne_zero_iff.1 (by rw [c.property.2]; decide)
    rw [Nat.card_prod, natCard_binarySubword_odd hc, natCard_subtype_apply_ne_zero,
      c.property.2]
    rfl
  rw [leechTripledOctadVectors_eq_range,
    Set.ncard_range_of_injective tripledOctadParam_injective, Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_golayWord_eight]

/-- The parametrization of the vectors `(±2¹², ±4, 0¹¹)` by a dodecad, an odd sign pattern on it,
a coordinate off it and its sign. -/
private def dodecadParam :
    (Σ c : GolayWord 12, OddSigns c.val × {j // c.val j = 0} × ℤˣ) → Fin 24 → ℤ :=
  fun p ↦ leechOctadVector p.1.val p.2.1.val + Pi.single p.2.2.1.val (4 * (p.2.2.2 : ℤ))

private theorem dodecadParam_injective : Function.Injective dodecadParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨j, hj⟩, s⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩, ⟨j', hj'⟩, s'⟩ h
  obtain ⟨rfl, rfl, he⟩ := (leechOctadVector_add_inj hd.1 hd'.1 (four_dvd_single j s)
    (four_dvd_single j' s') (fun _ ↦ single_eq_zero_of_ne_zero hj _)
    (fun _ ↦ single_eq_zero_of_ne_zero hj' _)).1 h
  obtain ⟨rfl, rfl⟩ := single_mul_units_inj (by norm_num) he
  rfl

private theorem leechDodecadVectors_eq_range : leechDodecadVectors = Set.range dodecadParam := by
  ext a
  rw [mem_leechDodecadVectors]
  constructor
  · rintro ⟨c, hc, hc12, d, hdc, hd, j, hj, s, rfl⟩
    exact ⟨⟨⟨c, hc, hc12⟩, ⟨d, hdc, hd⟩, ⟨j, hj⟩, s⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc, hc12⟩, ⟨d, hdc, hd⟩, ⟨j, hj⟩, s⟩, rfl⟩
    exact ⟨c, hc, hc12, d, hdc, hd, j, hj, s, rfl⟩

/-- **There are `126615552` vectors of norm eight of shape `(±2¹², ±4, 0¹¹)`**: `2576` dodecads,
each with `2¹¹` odd sign patterns, twelve coordinates off the dodecad and two signs. -/
theorem ncard_leechDodecadVectors : leechDodecadVectors.ncard = 126615552 := by
  have : Fintype (GolayWord 12) := Fintype.ofFinite _
  have hfiber (c : GolayWord 12) :
      Nat.card (OddSigns c.val × {j // c.val j = 0} × ℤˣ) = 49152 := by
    have hc : c.val ≠ 0 := hammingNorm_ne_zero_iff.1 (by rw [c.property.2]; decide)
    rw [Nat.card_prod, Nat.card_prod, natCard_binarySubword_odd hc,
      natCard_subtype_apply_eq_zero, c.property.2, Nat.card_eq_fintype_card,
      Fintype.card_units_int, Fintype.card_fin]
    rfl
  rw [leechDodecadVectors_eq_range, Set.ncard_range_of_injective dodecadParam_injective,
    Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_golayWord_twelve]

/-- The parametrization of the vectors `(±2¹⁶, 0⁸)` by a Golay codeword of weight sixteen and an
even sign pattern on it. -/
private def hexadecadParam : (Σ c : GolayWord 16, EvenSigns c.val) → Fin 24 → ℤ :=
  fun p ↦ leechOctadVector p.1.val p.2.val

private theorem hexadecadParam_injective : Function.Injective hexadecadParam := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ h
  obtain ⟨rfl, rfl⟩ := (leechOctadVector_inj hd.1 hd'.1).1 h
  rfl

private theorem leechHexadecadVectors_eq_range :
    leechHexadecadVectors = Set.range hexadecadParam := by
  ext a
  rw [mem_leechHexadecadVectors]
  constructor
  · rintro ⟨c, hc, hc16, d, hdc, hd, rfl⟩
    exact ⟨⟨⟨c, hc, hc16⟩, ⟨d, hdc, hd⟩⟩, rfl⟩
  · rintro ⟨⟨⟨c, hc, hc16⟩, ⟨d, hdc, hd⟩⟩, rfl⟩
    exact ⟨c, hc, hc16, d, hdc, hd, rfl⟩

/-- **There are `24870912` vectors of norm eight of shape `(±2¹⁶, 0⁸)`**: `759` Golay codewords
of weight sixteen, each with `2¹⁵` even sign patterns. -/
theorem ncard_leechHexadecadVectors : leechHexadecadVectors.ncard = 24870912 := by
  have : Fintype (GolayWord 16) := Fintype.ofFinite _
  have hfiber (c : GolayWord 16) : Nat.card (EvenSigns c.val) = 32768 := by
    rw [natCard_binarySubword_even, c.property.2]
    rfl
  rw [leechHexadecadVectors_eq_range, Set.ncard_range_of_injective hexadecadParam_injective,
    Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_golayWord_sixteen]

/-- The parametrization of the vectors `(±3⁵, ±1¹⁹)` by a Golay codeword and five coordinates. -/
private def oddPentadParam :
    TauCeti.BinaryGolay.code × {T : Finset (Fin 24) // #T = 5} → Fin 24 → ℤ :=
  fun p k ↦ (if k ∈ p.2.val then -3 else 1) * (1 - 2 * ((p.1.val k).val : ℤ))

private theorem oddPentadParam_injective : Function.Injective oddPentadParam := by
  rintro ⟨⟨c, hc⟩, ⟨T, hT⟩⟩ ⟨⟨c', hc'⟩, ⟨T', hT'⟩⟩ h
  have hmul : ∀ (k : Fin 24) (T : Finset (Fin 24)), (if k ∈ T then (-3 : ℤ) else 1) = 1 ∨
      (if k ∈ T then (-3 : ℤ) else 1) = -3 ∨ (if k ∈ T then (-3 : ℤ) else 1) = 5 := fun k T ↦ by
    split_ifs
    exacts [Or.inr (Or.inl rfl), Or.inl rfl]
  have hcoord := fun k ↦ oddCoord_inj (hmul k T) (hmul k T') (congrFun h k)
  obtain rfl : c = c' := funext fun k ↦ (hcoord k).2
  obtain rfl : T = T' := Finset.ext fun k ↦ by
    have := (hcoord k).1
    by_cases hk : k ∈ T <;> by_cases hk' : k ∈ T' <;> simp [hk, hk'] at this ⊢
  rfl

private theorem leechOddPentadVectors_eq_range :
    leechOddPentadVectors = Set.range oddPentadParam := by
  ext a
  rw [mem_leechOddPentadVectors]
  constructor
  · rintro ⟨c, hc, T, hT, rfl⟩
    exact ⟨(⟨c, hc⟩, ⟨T, hT⟩), rfl⟩
  · rintro ⟨⟨⟨c, hc⟩, ⟨T, hT⟩⟩, rfl⟩
    exact ⟨c, hc, T, hT, rfl⟩

/-- **There are `174096384` vectors of norm eight of shape `(±3⁵, ±1¹⁹)`**: `4096` Golay
codewords, each with `(24 choose 5) = 42504` sets of five coordinates. -/
theorem ncard_leechOddPentadVectors : leechOddPentadVectors.ncard = 174096384 := by
  rw [leechOddPentadVectors_eq_range, Set.ncard_range_of_injective oddPentadParam_injective,
    Nat.card_prod, natCard_code, Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]
  decide

/-- The parametrization of the vectors `(±5, ±3², ±1²¹)` by a Golay codeword, two coordinates and
a third coordinate. -/
private def oddTriadParam :
    TauCeti.BinaryGolay.code × (Σ T : {T : Finset (Fin 24) // #T = 2}, {j // j ∉ T.val}) →
      Fin 24 → ℤ :=
  fun p k ↦ (if k = p.2.2.val then 5 else if k ∈ p.2.1.val then -3 else 1) *
    (1 - 2 * ((p.1.val k).val : ℤ))

private theorem oddTriadParam_injective : Function.Injective oddTriadParam := by
  rintro ⟨⟨c, hc⟩, ⟨T, hT⟩, ⟨j, hj⟩⟩ ⟨⟨c', hc'⟩, ⟨T', hT'⟩, ⟨j', hj'⟩⟩ h
  have hmul : ∀ (k j : Fin 24) (T : Finset (Fin 24)),
      (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = 1 ∨
      (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = -3 ∨
      (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = 5 := fun k j T ↦ by
    split_ifs
    exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl]
  have hcoord := fun k ↦ oddCoord_inj (hmul k j T) (hmul k j' T') (congrFun h k)
  obtain rfl : c = c' := funext fun k ↦ (hcoord k).2
  obtain rfl : j = j' := by
    by_contra hne
    have := (hcoord j).1
    by_cases hk : j ∈ T' <;> simp [hne, hk] at this
  obtain rfl : T = T' := Finset.ext fun k ↦ by
    have := (hcoord k).1
    by_cases hkj : k = j
    · subst hkj
      simp [hj, hj']
    · by_cases hk : k ∈ T <;> by_cases hk' : k ∈ T' <;> simp [hkj, hk, hk'] at this ⊢
  rfl

private theorem leechOddTriadVectors_eq_range :
    leechOddTriadVectors = Set.range oddTriadParam := by
  ext a
  rw [mem_leechOddTriadVectors]
  constructor
  · rintro ⟨c, hc, j, T, hT, hj, rfl⟩
    exact ⟨(⟨c, hc⟩, ⟨⟨T, hT⟩, ⟨j, hj⟩⟩), rfl⟩
  · rintro ⟨⟨⟨c, hc⟩, ⟨T, hT⟩, ⟨j, hj⟩⟩, rfl⟩
    exact ⟨c, hc, j, T, hT, hj, rfl⟩

/-- **There are `24870912` vectors of norm eight of shape `(±5, ±3², ±1²¹)`**: `4096` Golay
codewords, each with `(24 choose 2) = 276` pairs of coordinates and `22` further coordinates. -/
theorem ncard_leechOddTriadVectors : leechOddTriadVectors.ncard = 24870912 := by
  have hpairs : Nat.card {T : Finset (Fin 24) // #T = 2} = 276 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
    decide
  have : Fintype {T : Finset (Fin 24) // #T = 2} := Fintype.ofFinite _
  have hfiber (T : {T : Finset (Fin 24) // #T = 2}) : Nat.card {j // j ∉ T.val} = 22 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe, T.property,
      Fintype.card_fin]
  rw [leechOddTriadVectors_eq_range, Set.ncard_range_of_injective oddTriadParam_injective,
    Nat.card_prod, natCard_code, Nat.card_sigma]
  simp only [hfiber, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, hpairs]

/-! ### The eight families are disjoint -/

/-- The number of coordinates of an integer vector that are not divisible by four, and whether
some coordinate has absolute value at least five. These two data separate the eight families of
vectors of norm eight. -/
private def shapeIndex (a : Fin 24 → ℤ) : ℕ × Bool :=
  (#{k | ¬4 ∣ a k}, decide (∃ k, 25 ≤ a k ^ 2))

private theorem shapeIndex_eq {a : Fin 24 → ℤ} {c : Fin 24 → ZMod 2} {n : ℕ} {b : Bool}
    (hn : hammingNorm c = n) (h4 : ∀ k, 4 ∣ a k ↔ c k = 0)
    (hb : (∃ k, 25 ≤ a k ^ 2) ↔ b = true) : shapeIndex a = (n, b) := by
  subst hn
  have h1 : #{k | ¬4 ∣ a k} = hammingNorm c :=
    congrArg card (filter_congr fun k _ ↦ not_congr (h4 k))
  have h2 : decide (∃ k, 25 ≤ a k ^ 2) = b := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hb
  rw [shapeIndex, h1, h2]

/-- The index of a vector `leechOctadVector c d + e` with `e` divisible by four, vanishing on the
support of `c` and with coordinates of absolute value at most four. -/
private theorem shapeIndex_leechOctadVector_add {c d : Fin 24 → ZMod 2} {e : Fin 24 → ℤ} {n : ℕ}
    (hn : hammingNorm c = n) (he : ∀ k, 4 ∣ e k) (hce : ∀ k, c k ≠ 0 → e k = 0)
    (hsq : ∀ k, e k ^ 2 ≤ 16) : shapeIndex (leechOctadVector c d + e) = (n, false) := by
  refine shapeIndex_eq hn (fun k ↦ ?_) (iff_of_false ?_ Bool.false_ne_true)
  · rw [Pi.add_apply, dvd_add_left (he k), four_dvd_leechOctadVector_iff]
  · rintro ⟨k, hk⟩
    rw [Pi.add_apply] at hk
    by_cases hck : c k = 0
    · have hL : leechOctadVector c d k = 0 := by simp [hck]
      rw [hL, zero_add] at hk
      exact absurd (hk.trans (hsq k)) (by norm_num)
    · have hval := ZMod.val_lt (c k)
      rw [hce k hck, add_zero, leechOctadVector_sq] at hk
      omega

private theorem shapeIndex_of_mem_leechAxisVectors {a : Fin 24 → ℤ} (ha : a ∈ leechAxisVectors) :
    shapeIndex a = (0, true) := by
  obtain ⟨i, s, rfl⟩ := mem_leechAxisVectors.1 ha
  refine shapeIndex_eq (c := 0) hammingNorm_zero (fun k ↦ iff_of_true ?_ rfl)
    (iff_of_true ⟨i, ?_⟩ rfl)
  · rw [Pi.single_apply]
    split_ifs
    exacts [Dvd.intro (2 * (s : ℤ)) (by ring), dvd_zero _]
  · rw [Pi.single_eq_same]
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private theorem shapeIndex_of_mem_leechTetradVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechTetradVectors) : shapeIndex a = (0, false) := by
  obtain ⟨c, d, -, -, rfl⟩ := mem_leechTetradVectors.1 ha
  have key : ∀ x y : ZMod 2, 4 ∣ 2 * (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ))) ∧
      ¬25 ≤ (2 * (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ)))) ^ 2 := by
    decide
  refine shapeIndex_eq (c := 0) hammingNorm_zero (fun k ↦ iff_of_true ?_ rfl)
    (iff_of_false ?_ Bool.false_ne_true)
  · rw [leechOctadVector_apply]
    exact (key (c k) (d k)).1
  · rintro ⟨k, hk⟩
    rw [leechOctadVector_apply] at hk
    exact (key (c k) (d k)).2 hk

private theorem shapeIndex_of_mem_leechOctadPairVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOctadPairVectors) : shapeIndex a = (8, false) := by
  obtain ⟨c, -, hc8, d, -, -, i, j, -, hi, hj, s, t, rfl⟩ := mem_leechOctadPairVectors.1 ha
  have hp := leechPairVector_off_support hi hj s t
  exact shapeIndex_leechOctadVector_add hc8 (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.1)
    fun k ↦ (hp k).2.2

private theorem shapeIndex_of_mem_leechTripledOctadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechTripledOctadVectors) : shapeIndex a = (8, true) := by
  obtain ⟨c, -, hc8, d, -, -, j, hj, rfl⟩ := mem_leechTripledOctadVectors.1 ha
  have key : ∀ x y : ZMod 2, (4 ∣ 3 * (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ))) ↔ x = 0) ∧
      (x ≠ 0 → 25 ≤ (3 * (2 * (x.val : ℤ) * (1 - 2 * (y.val : ℤ)))) ^ 2) := by
    decide
  refine shapeIndex_eq hc8 (fun k ↦ ?_) (iff_of_true ⟨j, ?_⟩ rfl)
  · by_cases hk : k = j
    · simp only [hk, ↓reduceIte, leechOctadVector_apply]
      exact (key (c j) (d j)).1
    · simp only [hk, ↓reduceIte, one_mul]
      exact four_dvd_leechOctadVector_iff c d k
  · simp only [↓reduceIte, leechOctadVector_apply]
    exact (key (c j) (d j)).2 hj

private theorem shapeIndex_of_mem_leechDodecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechDodecadVectors) : shapeIndex a = (12, false) := by
  obtain ⟨c, -, hc12, d, -, -, j, hj, s, rfl⟩ := mem_leechDodecadVectors.1 ha
  refine shapeIndex_leechOctadVector_add hc12 (four_dvd_single j s)
    (fun _ ↦ single_eq_zero_of_ne_zero hj _) fun k ↦ ?_
  rw [Pi.single_apply]
  rcases Int.units_eq_one_or s with rfl | rfl <;> split_ifs <;> norm_num

private theorem shapeIndex_of_mem_leechHexadecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechHexadecadVectors) : shapeIndex a = (16, false) := by
  obtain ⟨c, -, hc16, d, -, -, rfl⟩ := mem_leechHexadecadVectors.1 ha
  rw [← add_zero (leechOctadVector c d)]
  exact shapeIndex_leechOctadVector_add hc16 (fun _ ↦ dvd_zero _) (fun _ _ ↦ rfl)
    fun _ ↦ by norm_num

private theorem shapeIndex_of_mem_leechOddPentadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddPentadVectors) : shapeIndex a = (24, false) := by
  obtain ⟨c, -, T, -, rfl⟩ := mem_leechOddPentadVectors.1 ha
  have key : ∀ x : ZMod 2, ∀ m : ℤ, m = -3 ∨ m = 1 →
      ¬4 ∣ m * (1 - 2 * (x.val : ℤ)) ∧ ¬25 ≤ (m * (1 - 2 * (x.val : ℤ))) ^ 2 := by
    rintro x m (rfl | rfl) <;> revert x <;> decide
  have hmul : ∀ k, (if k ∈ T then (-3 : ℤ) else 1) = -3 ∨ (if k ∈ T then (-3 : ℤ) else 1) = 1 :=
    fun k ↦ by
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  have h24 : hammingNorm (Function.const (Fin 24) (1 : ZMod 2)) = 24 := by
    simp only [hammingNorm_const, one_ne_zero, ↓reduceIte, Fintype.card_fin]
  refine shapeIndex_eq h24 (fun k ↦ iff_of_false ?_ one_ne_zero)
    (iff_of_false ?_ Bool.false_ne_true)
  · exact (key (c k) _ (hmul k)).1
  · rintro ⟨k, hk⟩
    exact (key (c k) _ (hmul k)).2 hk

private theorem shapeIndex_of_mem_leechOddTriadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddTriadVectors) : shapeIndex a = (24, true) := by
  obtain ⟨c, -, j, T, -, -, rfl⟩ := mem_leechOddTriadVectors.1 ha
  have key : ∀ x : ZMod 2, ∀ m : ℤ, m = 5 ∨ m = -3 ∨ m = 1 →
      ¬4 ∣ m * (1 - 2 * (x.val : ℤ)) ∧ (m = 5 → 25 ≤ (m * (1 - 2 * (x.val : ℤ))) ^ 2) := by
    rintro x m (rfl | rfl | rfl) <;> revert x <;> decide
  have hmul : ∀ k, (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = 5 ∨
      (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = -3 ∨
      (if k = j then (5 : ℤ) else if k ∈ T then -3 else 1) = 1 := fun k ↦ by
    split_ifs
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have h24 : hammingNorm (Function.const (Fin 24) (1 : ZMod 2)) = 24 := by
    simp only [hammingNorm_const, one_ne_zero, ↓reduceIte, Fintype.card_fin]
  refine shapeIndex_eq h24 (fun k ↦ iff_of_false ?_ one_ne_zero)
    (iff_of_true ⟨j, ?_⟩ rfl)
  · exact (key (c k) _ (hmul k)).1
  · exact (key (c j) _ (hmul j)).2 (by simp)

/-- **The eight families of vectors of norm eight are pairwise disjoint.** The number of
coordinates not divisible by four is `0`, `0`, `8`, `8`, `12`, `16`, `24` and `24` on them, and
within each of the three pairs that this number does not separate, exactly one family has a
coordinate of absolute value at least five. -/
theorem pairwise_disjoint_leechNormEightVectors :
    [leechAxisVectors, leechTetradVectors, leechOctadPairVectors, leechTripledOctadVectors,
      leechDodecadVectors, leechHexadecadVectors, leechOddPentadVectors,
      leechOddTriadVectors].Pairwise Disjoint := by
  have key : ∀ L : List (Set (Fin 24 → ℤ) × ℕ × Bool),
      (∀ p ∈ L, ∀ a ∈ p.1, shapeIndex a = p.2) → (L.map Prod.snd).Pairwise (· ≠ ·) →
        (L.map Prod.fst).Pairwise Disjoint := fun L hL hne ↦
    List.pairwise_map.2 ((List.pairwise_map.1 hne).imp_of_mem fun hp hq hpq ↦
      Set.disjoint_left.2 fun a hap haq ↦ hpq ((hL _ hp a hap).symm.trans (hL _ hq a haq)))
  refine key [(leechAxisVectors, (0, true)), (leechTetradVectors, (0, false)),
    (leechOctadPairVectors, (8, false)), (leechTripledOctadVectors, (8, true)),
    (leechDodecadVectors, (12, false)), (leechHexadecadVectors, (16, false)),
    (leechOddPentadVectors, (24, false)), (leechOddTriadVectors, (24, true))] ?_ (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun _ ↦ shapeIndex_of_mem_leechAxisVectors,
    fun _ ↦ shapeIndex_of_mem_leechTetradVectors,
    fun _ ↦ shapeIndex_of_mem_leechOctadPairVectors,
    fun _ ↦ shapeIndex_of_mem_leechTripledOctadVectors,
    fun _ ↦ shapeIndex_of_mem_leechDodecadVectors,
    fun _ ↦ shapeIndex_of_mem_leechHexadecadVectors,
    fun _ ↦ shapeIndex_of_mem_leechOddPentadVectors,
    fun _ ↦ shapeIndex_of_mem_leechOddTriadVectors⟩

/-! ### The number of vectors of norm eight -/

/-- The eight families of vectors of norm eight have `398034000` members altogether. -/
private theorem ncard_union_leechNormEightVectors :
    (leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors).ncard = 398034000 := by
  have h := pairwise_disjoint_leechNormEightVectors
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at h
  have h1 : leechAxisVectors.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_leechAxisVectors]; decide)
  have h2 := h1.union (Set.finite_of_ncard_ne_zero (s := leechTetradVectors)
    (by rw [ncard_leechTetradVectors]; decide))
  have h3 := h2.union (Set.finite_of_ncard_ne_zero (s := leechOctadPairVectors)
    (by rw [ncard_leechOctadPairVectors]; decide))
  have h4 := h3.union (Set.finite_of_ncard_ne_zero (s := leechTripledOctadVectors)
    (by rw [ncard_leechTripledOctadVectors]; decide))
  have h5 := h4.union (Set.finite_of_ncard_ne_zero (s := leechDodecadVectors)
    (by rw [ncard_leechDodecadVectors]; decide))
  have h6 := h5.union (Set.finite_of_ncard_ne_zero (s := leechHexadecadVectors)
    (by rw [ncard_leechHexadecadVectors]; decide))
  have h7 := h6.union (Set.finite_of_ncard_ne_zero (s := leechOddPentadVectors)
    (by rw [ncard_leechOddPentadVectors]; decide))
  have h8 : leechOddTriadVectors.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_leechOddTriadVectors]; decide)
  rw [Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h7 h8,
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h6
      (h7.subset Set.subset_union_right),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h5
      (h6.subset Set.subset_union_right),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h4
      (h5.subset Set.subset_union_right),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h3
      (h4.subset Set.subset_union_right),
    Set.ncard_union_eq (by simp only [Set.disjoint_union_left, h, and_self]) h2
      (h3.subset Set.subset_union_right),
    Set.ncard_union_eq (by simp only [h]) h1 (h2.subset Set.subset_union_right),
    ncard_leechAxisVectors, ncard_leechTetradVectors, ncard_leechOctadPairVectors,
    ncard_leechTripledOctadVectors, ncard_leechDodecadVectors, ncard_leechHexadecadVectors,
    ncard_leechOddPentadVectors, ncard_leechOddTriadVectors]

/-- **The Leech lattice has `398034000` vectors of norm eight.** -/
theorem ncard_vectorsOfNorm_eight_leechLattice :
    (leechLattice.vectorsOfNorm 8).ncard = 398034000 := by
  rw [← ncard_union_leechNormEightVectors]
  symm
  refine Set.ncard_congr (fun a ha ↦ ⟨fun i ↦ (a i : ℚ) / 2,
    ((intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff a).2 ha).1⟩) ?_ ?_ ?_
  · intro a ha
    exact (mem_vectorsOfNorm_eight_leechLattice_iff _).2 ⟨a, ha, rfl⟩
  · intro a a' _ _ h
    funext i
    have := congrFun (congrArg Subtype.val h) i
    simp only at this
    exact_mod_cast (div_left_inj₀ two_ne_zero).mp this
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := (mem_vectorsOfNorm_eight_leechLattice_iff x).1 hx
    exact ⟨a, ha, Subtype.ext hxa.symm⟩

end TauCeti
