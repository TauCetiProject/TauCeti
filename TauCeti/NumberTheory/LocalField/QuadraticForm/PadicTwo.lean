/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.Padics.SerreSigns
public import TauCeti.NumberTheory.Padics.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The Hilbert symbol over `ℚ_2`

Write `a, b ∈ ℚ_2ˣ` as `a = 2 ^ α u` and `b = 2 ^ β v` with `u, v` units of `ℤ_2`. Serre's
closed formula for the Hilbert symbol over `ℚ_2` is

`(a, b) = (-1) ^ (ε(u) ε(v) + α ω(v) + β ω(u))`,

where `ε(u) = (u − 1)/2` and `ω(u) = (u² − 1)/8` modulo `2` are the sign functions
`TauCeti.serreEps` and `TauCeti.serreOmega`. The exponent lives in `ZMod 2`, and the sign is
`(-1 : ℤˣ) ^ x` for `x : ZMod 2`. This explicit formula over `ℚ_2` pins down the sign
convention of the local Hilbert symbol in residue characteristic `2`.

The classes of `-1`, `2` and `5` form a `ZMod 2`-basis of `ℚ_2ˣ/(ℚ_2ˣ)²`: they generate it, since
every unit of `ℤ_2` is `(-1) ^ ε(u) 5 ^ ω(u)` times a square
(`TauCeti.exists_eq_neg_one_pow_mul_five_pow_mul_sq`), and they are independent because the symbol
is nondegenerate on them. On these generators the symbol takes the values

* `(-1, 2) = (-1, 5) = (2, 2) = (5, 5) = +1`, and
* `(-1, -1) = (2, 5) = −1`,

so in coordinates `x₀, x₁, x₂` along `-1`, `2`, `5` it is `(-1) ^ (x₀ y₀ + x₁ y₂ + x₂ y₁)`. Read
on the eight representatives `1, -1, 5, -5, 2, -2, 10, -10` of the square classes this gives the
full `8 × 8` table of the symbol over `ℚ_2`, the check that pins the dyadic sign convention.

## Main results

* `TauCeti.hilbertSymbol_padicTwo`: Serre's formula for the Hilbert symbol over `ℚ_2`.
* `TauCeti.hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast`: the same formula for `2 ^ α m` and
  `2 ^ β n` with odd integers `m` and `n`, with `ε(m) = (m - 1)/2` and `ω(m) = (m² - 1)/8`.
* `TauCeti.hilbertSymbol_natCast_natCast_padicTwo`: for odd natural numbers `m` and `n`,
  `(m, n) = (-1) ^ ((m - 1)/2 · (n - 1)/2)` over `ℚ_2`.
* `TauCeti.coe_hilbertSymbol_neg_one_natCast_padicTwo`,
  `TauCeti.coe_hilbertSymbol_two_natCast_padicTwo`: for an odd natural number `n`,
  `(-1, n) = χ₄(n)` and `(2, n) = χ₈(n)` over `ℚ_2`.
* `TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo`: `(-1, -1) = −1` over `ℚ_2`, that is `-1` is
  not of the form `x² + y²` in `ℚ_2`.
* `TauCeti.hilbertSymbol_two_five_padicTwo`: `(2, 5) = −1` over `ℚ_2`.
* `TauCeti.hilbertSymbol_neg_one_two_padicTwo`, `TauCeti.hilbertSymbol_neg_one_five_padicTwo`,
  `TauCeti.hilbertSymbol_five_five_padicTwo`: `(-1, 2) = (-1, 5) = (5, 5) = 1` over `ℚ_2`.
* `TauCeti.padicTwoSquareClassBasis`: the classes of `-1`, `2`, `5` as a `ZMod 2`-basis of the
  square-class group of `ℚ_2`.
* `TauCeti.squareClass_eq_padicTwoSquareClassBasis_equivFun_symm`: the square class of `2 ^ β u`
  has coordinates `(ε(u), β, ω(u))` in that basis.
* `TauCeti.hilbertSymbolOnSquareClasses_padicTwo`: the symbol on square classes in the coordinates
  of that basis.
* `TauCeti.toMatrix_hilbertSymbolForm_padicTwo`: the Gram matrix of the `ZMod 2`-bilinear Hilbert
  symbol form `TauCeti.hilbertSymbolForm` in that basis.
* `TauCeti.squareClass_padicTwoSquareClassRep_bijective`: `1, -1, 5, -5, 2, -2, 10, -10` represent
  each square class of `ℚ_2` exactly once.
* `TauCeti.hilbertSymbol_padicTwoSquareClassRep`: the `8 × 8` table of the symbol on these
  representatives.
* `PadicInt.isUnit_neg_one_add_four_mul`: every `-1 + 4 w` with `w ∈ ℤ_2` is a unit.
* `TauCeti.hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul`: `(-1, -1 + 4 w) = −1`
  over `ℚ_2` for `w ∈ ℤ_2`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
-/

public section

namespace TauCeti

/-- `2` as a unit of `ℚ_2`. -/
private noncomputable abbrev unitTwo : ℚ_[2]ˣ := Units.mk0 2 two_ne_zero

/-- `5` as a unit of `ℚ_2`. -/
private noncomputable abbrev unitFive : ℚ_[2]ˣ := Units.mk0 5 (by norm_num)

private theorem two_ne_zero_padicTwo : (2 : ℚ_[2]) ≠ 0 := two_ne_zero

/-- An element `a = 2 ^ β u` of `ℚ_2ˣ`, with `u` a unit of `ℤ_2`, is `2 ^ β (-1) ^ ε(u) 5 ^ ω(u)`
times a square. -/
private theorem exists_eq_two_zpow_mul_neg_one_zpow_mul_unitFive_zpow_mul_sq {a : ℚ_[2]ˣ} {β : ℤ}
    {u : ℤ_[2]ˣ} (ha : (a : ℚ_[2]) = 2 ^ β * u) :
    ∃ w : ℚ_[2]ˣ, a = unitTwo ^ β * (-1) ^ ((serreEps u).val : ℤ) *
      unitFive ^ ((serreOmega u).val : ℤ) * w ^ 2 := by
  obtain ⟨w, hw⟩ := exists_eq_neg_one_pow_mul_five_pow_mul_sq u
  have hw0 : ((w : ℤ_[2]) : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr w.ne_zero
  refine ⟨Units.mk0 _ hw0, Units.ext ?_⟩
  rw [ha, hw]
  simp only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
    Units.val_neg, Units.val_one, Units.val_mk0]
  have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
  push_cast [h5]
  ring

/-- Expansion of the symbol in its second argument along the generators `2`, `-1`, `5`. -/
private theorem hilbertSymbol_eq_of_eq_two_zpow_mul (c b : ℚ_[2]ˣ) {β : ℤ} {v : ℤ_[2]ˣ}
    (hb : (b : ℚ_[2]) = 2 ^ β * v) :
    hilbertSymbol c b = hilbertSymbol c unitTwo ^ β *
      hilbertSymbol c (-1) ^ ((serreEps v).val : ℤ) *
        hilbertSymbol c unitFive ^ ((serreOmega v).val : ℤ) := by
  obtain ⟨w, hw⟩ := exists_eq_two_zpow_mul_neg_one_zpow_mul_unitFive_zpow_mul_sq hb
  rw [hw, hilbertSymbol_mul_sq_right]
  simp only [hilbertSymbol_mul_right two_ne_zero_padicTwo,
    hilbertSymbol_zpow_right two_ne_zero_padicTwo, mul_assoc]

/-- Every element of `ℚ_2ˣ` is `2 ^ β` times a unit of `ℤ_2`. -/
private theorem exists_eq_two_zpow_mul (b : ℚ_[2]ˣ) :
    ∃ (β : ℤ) (v : ℤ_[2]ˣ), (b : ℚ_[2]) = 2 ^ β * v := by
  obtain ⟨v, hv⟩ := Padic.exists_eq_zpow_valuation_mul b.ne_zero
  exact ⟨_, v, by exact_mod_cast hv⟩

/-- For a nonsquare `c`, the symbol `(c, ·)` is nontrivial on one of the generators `2`, `-1`,
`5` of `ℚ_2ˣ/(ℚ_2ˣ)²`. -/
private theorem not_hilbertSymbol_generators_eq_one {c : ℚ_[2]ˣ} (hc : ¬IsSquare c)
    (ht : hilbertSymbol c unitTwo = 1) (hm : hilbertSymbol c (-1) = 1)
    (hf : hilbertSymbol c unitFive = 1) : False := by
  -- Nondegeneracy gives `b` with `(c, b) = −1`; expanding `b` in the generators by
  -- bimultiplicativity, the three trivial values give `(c, b) = +1`.
  obtain ⟨b, hb⟩ := exists_hilbertSymbol_eq_neg_one two_ne_zero_padicTwo hc
  obtain ⟨β, v, hv⟩ := exists_eq_two_zpow_mul b
  rw [hilbertSymbol_eq_of_eq_two_zpow_mul c b hv, ht, hm, hf] at hb
  simp at hb

/-- `(-1, 2) = 1` over `ℚ_2`: `2 = 1² + 1²`. -/
theorem hilbertSymbol_neg_one_two_padicTwo :
    hilbertSymbol (-1 : ℚ_[2]ˣ) (Units.mk0 2 two_ne_zero) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨1, 1, by norm_num⟩

/-- `(-1, 5) = 1` over `ℚ_2`: `5 = 1² + 2²`. -/
theorem hilbertSymbol_neg_one_five_padicTwo :
    hilbertSymbol (-1 : ℚ_[2]ˣ) (Units.mk0 5 (by norm_num)) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨1, 2, by norm_num⟩

/-- `(5, 5) = 1` over `ℚ_2`: `5 = 5² − 5 · 2²`. -/
theorem hilbertSymbol_five_five_padicTwo :
    hilbertSymbol (Units.mk0 (5 : ℚ_[2]) (by norm_num)) (Units.mk0 5 (by norm_num)) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨5, 2, by norm_num⟩

/-- `(-1, -1) = −1` over `ℚ_2`: `-1` is not of the form `x² + y²` with `x, y ∈ ℚ_2`. -/
theorem hilbertSymbol_neg_one_neg_one_padicTwo : hilbertSymbol (-1 : ℚ_[2]ˣ) (-1) = -1 := by
  -- `-1` is a nonsquare, and `(-1, 2) = (-1, 5) = +1`, so `(-1, -1)` must be `−1`.
  have hc : ¬IsSquare (-1 : ℚ_[2]ˣ) := by
    rw [← Units.isSquare_coe_iff]
    simpa using Padic.not_isSquare_neg_one_of_mod_four_ne_one 2 (by decide)
  exact (Int.units_eq_one_or _).resolve_left fun h ↦ not_hilbertSymbol_generators_eq_one hc
    hilbertSymbol_neg_one_two_padicTwo h hilbertSymbol_neg_one_five_padicTwo

/-- `(2, 5) = −1` over `ℚ_2`: `5` is not of the form `x² − 2 y²` with `x, y ∈ ℚ_2`. -/
theorem hilbertSymbol_two_five_padicTwo :
    hilbertSymbol (Units.mk0 (2 : ℚ_[2]) two_ne_zero) (Units.mk0 5 (by norm_num)) = -1 := by
  -- `5` is a nonsquare, and `(5, -1) = (5, 5) = +1`, so `(5, 2)` must be `−1`.
  have hc : ¬IsSquare unitFive := by
    rw [← Units.isSquare_coe_iff]
    exact Padic.not_isSquare_five
  rw [hilbertSymbol_comm]
  exact (Int.units_eq_one_or _).resolve_left fun h ↦ not_hilbertSymbol_generators_eq_one hc h
    (by rw [hilbertSymbol_comm]; exact hilbertSymbol_neg_one_five_padicTwo)
    hilbertSymbol_five_five_padicTwo

/-- **Serre's formula for the Hilbert symbol over `ℚ_2`.** For `a = 2 ^ α u` and `b = 2 ^ β v`
with `u, v` units of `ℤ_2`,

`(a, b) = (-1) ^ (ε(u) ε(v) + α ω(v) + β ω(u))`,

with the exponent computed in `ZMod 2`. -/
theorem hilbertSymbol_padicTwo {a b : ℚ_[2]ˣ} {α β : ℤ} {u v : ℤ_[2]ˣ}
    (ha : (a : ℚ_[2]) = 2 ^ α * u) (hb : (b : ℚ_[2]) = 2 ^ β * v) :
    hilbertSymbol a b = (-1 : ℤˣ) ^ (serreEps u * serreEps v + (α : ZMod 2) * serreOmega v +
      (β : ZMod 2) * serreOmega u) := by
  have h2m : hilbertSymbol unitTwo (-1) = 1 := by
    rw [hilbertSymbol_comm]
    exact hilbertSymbol_neg_one_two_padicTwo
  have h5m : hilbertSymbol unitFive (-1) = 1 := by
    rw [hilbertSymbol_comm]
    exact hilbertSymbol_neg_one_five_padicTwo
  have h52 : hilbertSymbol unitFive unitTwo = -1 := by
    rw [hilbertSymbol_comm]
    exact hilbertSymbol_two_five_padicTwo
  -- The symbol of each generator `2`, `-1`, `5` against `a`.
  have hta : hilbertSymbol unitTwo a = (-1) ^ ((serreOmega u).val : ℤ) := by
    simp [hilbertSymbol_eq_of_eq_two_zpow_mul _ a ha, h2m, hilbertSymbol_two_five_padicTwo]
  have hma : hilbertSymbol (-1) a = (-1) ^ ((serreEps u).val : ℤ) := by
    simp [hilbertSymbol_eq_of_eq_two_zpow_mul _ a ha, hilbertSymbol_neg_one_two_padicTwo,
      hilbertSymbol_neg_one_neg_one_padicTwo, hilbertSymbol_neg_one_five_padicTwo]
  have hfa : hilbertSymbol unitFive a = (-1) ^ α := by
    simp [hilbertSymbol_eq_of_eq_two_zpow_mul _ a ha, h52, h5m]
  rw [hilbertSymbol_eq_of_eq_two_zpow_mul a b hb, hilbertSymbol_comm a, hilbertSymbol_comm a,
    hilbertSymbol_comm a, hta, hma, hfa]
  simp only [← uzpow_intCast (R := ZMod 2), ← uzpow_mul, ← uzpow_add]
  congr 1
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- **Serre's formula over `ℚ_2` for integers.** For `a = 2 ^ α m` and `b = 2 ^ β n` with odd
integers `m` and `n`,

`(a, b) = (-1) ^ ((m - 1)/2 · (n - 1)/2 + α (n² - 1)/8 + β (m² - 1)/8)`. -/
theorem hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast {a b : ℚ_[2]ˣ} {α β m n : ℤ}
    (hm : Odd m) (hn : Odd n) (ha : (a : ℚ_[2]) = 2 ^ α * m) (hb : (b : ℚ_[2]) = 2 ^ β * n) :
    hilbertSymbol a b = (-1 : ℤˣ) ^ ((((m - 1) / 2 * ((n - 1) / 2) + α * ((n ^ 2 - 1) / 8) +
      β * ((m ^ 2 - 1) / 8) : ℤ) : ZMod 2)) := by
  have hum := PadicInt.isUnit_intCast_iff (p := 2) |>.2 (by simpa [← even_iff_two_dvd] using hm)
  have hun := PadicInt.isUnit_intCast_iff (p := 2) |>.2 (by simpa [← even_iff_two_dvd] using hn)
  rw [hilbertSymbol_padicTwo (α := α) (β := β) (u := hum.unit) (v := hun.unit) (by simp [ha])
    (by simp [hb]),
    serreEps_eq_intCast_of_coe_eq_intCast hum.unit_spec,
    serreEps_eq_intCast_of_coe_eq_intCast hun.unit_spec,
    serreOmega_eq_intCast_of_coe_eq_intCast hum.unit_spec,
    serreOmega_eq_intCast_of_coe_eq_intCast hun.unit_spec]
  simp only [Int.cast_add, Int.cast_mul]

/-- **The Hilbert symbol of two odd natural numbers over `ℚ_2`**: `(m, n) = (-1) ^ ((m - 1)/2 ·
(n - 1)/2)`, which is `-1` exactly when `m ≡ n ≡ 3 (mod 4)`. This is the dyadic factor of the
product formula behind quadratic reciprocity. -/
theorem hilbertSymbol_natCast_natCast_padicTwo {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    hilbertSymbol (Units.mk0 (m : ℚ_[2]) (Nat.cast_ne_zero.2 hm.pos.ne'))
      (Units.mk0 (n : ℚ_[2]) (Nat.cast_ne_zero.2 hn.pos.ne')) = (-1) ^ (m / 2 * (n / 2)) := by
  have hm2 := Nat.odd_iff.1 hm
  have hn2 := Nat.odd_iff.1 hn
  rw [hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := 0) (β := 0) (m := m) (n := n)
    hm.natCast hn.natCast (by simp) (by simp), show ((m : ℤ) - 1) / 2 = ((m / 2 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - 1) / 2 = ((n / 2 : ℕ) : ℤ) by omega]
  simp only [zero_mul, add_zero, ← Nat.cast_mul, Int.cast_natCast, uzpow_natCast]

/-- **The Hilbert symbol of `-1` and an odd natural number over `ℚ_2`**: `(-1, n) = χ₄(n)`, which is
`-1` exactly when `n ≡ 3 (mod 4)`. This is the dyadic factor of the product formula behind the
first supplementary law of quadratic reciprocity. -/
theorem coe_hilbertSymbol_neg_one_natCast_padicTwo {n : ℕ} (hn : Odd n) :
    ((hilbertSymbol (-1) (Units.mk0 (n : ℚ_[2]) (Nat.cast_ne_zero.2 hn.pos.ne')) : ℤˣ) : ℤ) =
      ZMod.χ₄ n := by
  have hun := PadicInt.isUnit_natCast_of_coprime (p := 2) (Nat.coprime_two_left.2 hn)
  rw [hilbertSymbol_padicTwo (α := 0) (β := 0) (u := -1) (v := hun.unit) (by simp) (by simp)]
  simp only [serreEps_neg_one, one_mul, Int.cast_zero, zero_mul, add_zero]
  rw [coe_neg_one_uzpow_serreEps, hun.unit_spec, map_natCast]

/-- **The Hilbert symbol of `2` and an odd natural number over `ℚ_2`**: `(2, n) = χ₈(n)`, which is
`-1` exactly when `n ≡ ±3 (mod 8)`. This is the dyadic factor of the product formula behind the
second supplementary law of quadratic reciprocity. -/
theorem coe_hilbertSymbol_two_natCast_padicTwo {n : ℕ} (hn : Odd n) :
    ((hilbertSymbol (Units.mk0 (2 : ℚ_[2]) two_ne_zero)
        (Units.mk0 (n : ℚ_[2]) (Nat.cast_ne_zero.2 hn.pos.ne')) : ℤˣ) : ℤ) = ZMod.χ₈ n := by
  have hun := PadicInt.isUnit_natCast_of_coprime (p := 2) (Nat.coprime_two_left.2 hn)
  rw [hilbertSymbol_padicTwo (α := 1) (β := 0) (u := 1) (v := hun.unit) (by simp) (by simp)]
  simp only [serreEps_one, zero_mul, zero_add, Int.cast_one, one_mul, Int.cast_zero, add_zero]
  rw [coe_neg_one_uzpow_serreOmega, hun.unit_spec, map_natCast]

/-! ### The symbol on a basis of the square classes, and the `8 × 8` table -/

/-- The unit `(-1) ^ c₀ 5 ^ c₂` of `ℤ_2`. -/
private noncomputable def unitPart (c : Fin 3 → ZMod 2) : ℤ_[2]ˣ :=
  (-1) ^ (c 0).val * isUnit_five_padicInt.unit ^ (c 2).val

/-- The element `(-1) ^ c₀ 2 ^ c₁ 5 ^ c₂` of `ℚ_2ˣ`, the representative of the square class with
coordinates `c` in the basis `-1`, `2`, `5`. -/
private noncomputable def basisProd (c : Fin 3 → ZMod 2) : ℚ_[2]ˣ :=
  (-1) ^ (c 0).val * unitTwo ^ (c 1).val * unitFive ^ (c 2).val

private theorem serreEps_unitPart (c : Fin 3 → ZMod 2) : serreEps (unitPart c) = c 0 := by
  simp [unitPart, serreEps_mul, serreEps_pow,
    serreEps_eq_zero_of_coe_eq_five isUnit_five_padicInt.unit_spec]

private theorem serreOmega_unitPart (c : Fin 3 → ZMod 2) : serreOmega (unitPart c) = c 2 := by
  simp [unitPart, serreOmega_mul, serreOmega_pow,
    serreOmega_eq_one_of_coe_eq_five isUnit_five_padicInt.unit_spec]

private theorem coe_basisProd (c : Fin 3 → ZMod 2) :
    (basisProd c : ℚ_[2]) = 2 ^ ((c 1).val : ℤ) * ((unitPart c : ℤ_[2]) : ℚ_[2]) := by
  have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
  rw [zpow_natCast]
  simp [basisProd, unitPart, -ZMod.natCast_val, h5]
  ring

/-- Serre's formula read on the basis `-1`, `2`, `5`: the symbol is `(-1) ^ B(c, d)` for the
bilinear form `B(c, d) = c₀ d₀ + c₁ d₂ + c₂ d₁` over `ZMod 2`. -/
private theorem hilbertSymbol_basisProd (c d : Fin 3 → ZMod 2) :
    hilbertSymbol (basisProd c) (basisProd d) =
      (-1 : ℤˣ) ^ (c 0 * d 0 + c 1 * d 2 + c 2 * d 1) := by
  rw [hilbertSymbol_padicTwo (coe_basisProd c) (coe_basisProd d), serreEps_unitPart,
    serreEps_unitPart, serreOmega_unitPart, serreOmega_unitPart]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  ring

/-- The square classes of `-1`, `2` and `5`. -/
private noncomputable abbrev basisClass : Fin 3 → SquareClassGroup ℚ_[2] :=
  ![squareClass (-1), squareClass unitTwo, squareClass unitFive]

private theorem sum_smul_basisClass (c : Fin 3 → ZMod 2) :
    ∑ i, c i • basisClass i = squareClass (basisProd c) := by
  have hval (t : ZMod 2) (x : SquareClassGroup ℚ_[2]) : t.val • x = t • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2) t.val x, ZMod.natCast_zmod_val]
  simp [basisProd, squareClass_mul, Fin.sum_univ_three, hval]

private theorem linearIndependent_basisClass : LinearIndependent (ZMod 2) basisClass := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [sum_smul_basisClass, squareClass_eq_zero_iff] at hc
  -- A square pairs trivially with every class, and the Gram matrix of `B` is invertible.
  have key (d : Fin 3 → ZMod 2) : (-1 : ℤˣ) ^ (c 0 * d 0 + c 1 * d 2 + c 2 * d 1) = 1 := by
    rw [← hilbertSymbol_basisProd]
    exact hilbertSymbol_eq_one_of_isSquare_left hc _
  have h1 : ∀ t : ZMod 2, (-1 : ℤˣ) ^ t = 1 → t = 0 := by decide
  have h0 := h1 _ (key ![1, 0, 0])
  have h2 := h1 _ (key ![0, 1, 0])
  have h3 := h1 _ (key ![0, 0, 1])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add] at h0 h2 h3
  intro i
  fin_cases i <;> assumption

private theorem squareClass_mem_span_basisClass (a : ℚ_[2]ˣ) :
    squareClass a ∈ Submodule.span (ZMod 2) (Set.range basisClass) := by
  obtain ⟨β, v, hv⟩ := exists_eq_two_zpow_mul a
  obtain ⟨w, hw⟩ := exists_eq_two_zpow_mul_neg_one_zpow_mul_unitFive_zpow_mul_sq hv
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![serreEps v, (β : ZMod 2), serreOmega v], ?_⟩
  have hw2 : squareClass (w ^ 2) = 0 := (squareClass_eq_zero_iff _).mpr (IsSquare.sq w)
  have hz (n : ℤ) (x : SquareClassGroup ℚ_[2]) : n • x = (n : ZMod 2) • x :=
    (Int.cast_smul_eq_zsmul (ZMod 2) n x).symm
  rw [hw]
  simp only [Fin.sum_univ_three, squareClass_mul, hw2, squareClass_zpow, hz, Int.cast_natCast,
    ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  abel

/-- **The basis `-1`, `2`, `5` of the square classes of `ℚ_2`.** The classes of `-1`, `2` and `5`
form a `ZMod 2`-basis of `ℚ_2ˣ/(ℚ_2ˣ)²`, which therefore has eight elements. -/
noncomputable def padicTwoSquareClassBasis :
    Module.Basis (Fin 3) (ZMod 2) (SquareClassGroup ℚ_[2]) :=
  .mk linearIndependent_basisClass fun x _ ↦ by
    rw [← squareClass_toMul_out x]
    exact squareClass_mem_span_basisClass _

/-- The basis vectors of `TauCeti.padicTwoSquareClassBasis` are the classes of `-1`, `2`, `5`. -/
@[simp]
theorem coe_padicTwoSquareClassBasis :
    ⇑padicTwoSquareClassBasis =
      ![squareClass (-1), squareClass (Units.mk0 (2 : ℚ_[2]) two_ne_zero),
        squareClass (Units.mk0 (5 : ℚ_[2]) (by norm_num))] :=
  Module.Basis.coe_mk _ _

/-- The square class of `(-1) ^ e 2 ^ a 5 ^ b` has coordinates `(e, a, b)` modulo `2` in the
basis `-1`, `2`, `5` (`TauCeti.padicTwoSquareClassBasis`). -/
theorem squareClass_neg_one_zpow_mul_two_zpow_mul_five_zpow_padicTwo (e a b : ℤ) :
    squareClass ((-1) ^ e * Units.mk0 (2 : ℚ_[2]) two_ne_zero ^ a *
        Units.mk0 (5 : ℚ_[2]) (by norm_num) ^ b) =
      padicTwoSquareClassBasis.equivFun.symm ![(e : ZMod 2), (a : ZMod 2), (b : ZMod 2)] := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, coe_padicTwoSquareClassBasis]
  simp only [squareClass_mul, squareClass_zpow, Int.cast_smul_eq_zsmul (ZMod 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- **The coordinates of a square class of `ℚ_2`.** For `a = 2 ^ β u` with `u` a unit of `ℤ_2`,
the square class of `a` has coordinates `(ε(u), β, ω(u))` in the basis `-1`, `2`, `5`
(`TauCeti.padicTwoSquareClassBasis`), where `ε` and `ω` are Serre's signs. -/
theorem squareClass_eq_padicTwoSquareClassBasis_equivFun_symm {a : ℚ_[2]ˣ} {β : ℤ}
    {u : ℤ_[2]ˣ} (ha : (a : ℚ_[2]) = 2 ^ β * u) :
    squareClass a =
      padicTwoSquareClassBasis.equivFun.symm ![serreEps u, (β : ZMod 2), serreOmega u] := by
  obtain ⟨w, hw⟩ := exists_eq_two_zpow_mul_neg_one_zpow_mul_unitFive_zpow_mul_sq ha
  have h := squareClass_neg_one_zpow_mul_two_zpow_mul_five_zpow_padicTwo
    ((serreEps u).val : ℤ) β ((serreOmega u).val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [← h, hw, mul_comm _ (w ^ 2), squareClass_sq_mul]
  simp only [squareClass_mul]
  abel

private theorem squareClass_basisProd_repr (x : SquareClassGroup ℚ_[2]) :
    squareClass (basisProd (padicTwoSquareClassBasis.repr x)) = x := by
  have h := padicTwoSquareClassBasis.sum_repr x
  rw [coe_padicTwoSquareClassBasis] at h
  rw [← sum_smul_basisClass]
  exact h

/-- **The Gram matrix of the Hilbert symbol over `ℚ_2`.** In the coordinates `x₀, x₁, x₂` of a
square class with respect to the basis `-1`, `2`, `5` (`TauCeti.padicTwoSquareClassBasis`), the
Hilbert symbol is `(x, y) = (-1) ^ (x₀ y₀ + x₁ y₂ + x₂ y₁)`. Its Gram matrix

```text
        −1   2   5
  −1     1   0   0
   2     0   0   1
   5     0   1   0
```

is invertible over `ZMod 2`, which is the nondegeneracy of the symbol read on this basis. -/
theorem hilbertSymbolOnSquareClasses_padicTwo (x y : SquareClassGroup ℚ_[2]) :
    hilbertSymbolOnSquareClasses x y = (-1 : ℤˣ) ^
      (padicTwoSquareClassBasis.repr x 0 * padicTwoSquareClassBasis.repr y 0 +
        padicTwoSquareClassBasis.repr x 1 * padicTwoSquareClassBasis.repr y 2 +
        padicTwoSquareClassBasis.repr x 2 * padicTwoSquareClassBasis.repr y 1) := by
  conv_lhs => rw [← squareClass_basisProd_repr x, ← squareClass_basisProd_repr y]
  rw [hilbertSymbolOnSquareClasses_squareClass, hilbertSymbol_basisProd]

/-- **The Gram matrix of the Hilbert symbol form over `ℚ_2`.** In the basis `-1`, `2`, `5` of the
square classes (`TauCeti.padicTwoSquareClassBasis`), the `ZMod 2`-bilinear Hilbert symbol form
`TauCeti.hilbertSymbolForm` has the invertible Gram matrix

```text
        −1   2   5
  −1     1   0   0
   2     0   0   1
   5     0   1   0
```

that is `(-1, -1) = (2, 5) = (5, 2) = −1`, and every other pairing of basis vectors is `+1`. -/
theorem toMatrix_hilbertSymbolForm_padicTwo :
    LinearMap.BilinForm.toMatrix padicTwoSquareClassBasis (hilbertSymbolForm ℚ_[2]) =
      !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  -- An element of `ZMod 2` is determined by whether it vanishes, and the form vanishes exactly
  -- where the symbol, computed by `hilbertSymbolOnSquareClasses_padicTwo`, is `+1`.
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have key (x y : SquareClassGroup ℚ_[2]) (e : ZMod 2)
      (h : hilbertSymbolOnSquareClasses x y = (-1 : ℤˣ) ^ e) : hilbertSymbolForm ℚ_[2] x y = e := by
    rw [← neg_one_uzpow_hilbertSymbolForm] at h
    rcases hcases (hilbertSymbolForm ℚ_[2] x y) with h₁ | h₁ <;>
      rcases hcases e with rfl | rfl <;> simp_all
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  refine key _ _ _ ((hilbertSymbolOnSquareClasses_padicTwo _ _).trans ?_)
  fin_cases i <;> fin_cases j <;>
    simp [-coe_padicTwoSquareClassBasis, Module.Basis.repr_self]

/-- The eight representatives `1, -1, 5, -5, 2, -2, 10, -10` of the square classes of `ℚ_2`, in
this order. -/
noncomputable def padicTwoSquareClassRep (i : Fin 8) : ℚ_[2]ˣ :=
  Units.mk0 (![1, -1, 5, -5, 2, -2, 10, -10] i) (by fin_cases i <;> norm_num)

/-- The values of `TauCeti.padicTwoSquareClassRep` in `ℚ_2`. -/
@[simp]
theorem coe_padicTwoSquareClassRep (i : Fin 8) :
    (padicTwoSquareClassRep i : ℚ_[2]) = ![1, -1, 5, -5, 2, -2, 10, -10] i :=
  Units.val_mk0 _

/-- The coordinates of `padicTwoSquareClassRep i` in the basis `-1`, `2`, `5`. -/
private def repCoords : Fin 8 → Fin 3 → ZMod 2 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 1],
    ![1, 1, 1]]

private theorem padicTwoSquareClassRep_eq_basisProd (i : Fin 8) :
    padicTwoSquareClassRep i = basisProd (repCoords i) := by
  ext
  fin_cases i <;> simp [basisProd, repCoords, ZMod.val_one] <;> norm_num

/-- `1, -1, 5, -5, 2, -2, 10, -10` represent each square class of `ℚ_2` exactly once. -/
theorem squareClass_padicTwoSquareClassRep_bijective :
    Function.Bijective fun i ↦ squareClass (padicTwoSquareClassRep i) := by
  have hc : Function.Bijective repCoords := by decide
  have h : (fun i ↦ squareClass (padicTwoSquareClassRep i)) =
      padicTwoSquareClassBasis.equivFun.symm ∘ repCoords := by
    ext i
    rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, coe_padicTwoSquareClassBasis,
      padicTwoSquareClassRep_eq_basisProd, ← sum_smul_basisClass]
  rw [h]
  exact padicTwoSquareClassBasis.equivFun.symm.bijective.comp hc

/-- **The `8 × 8` table of the Hilbert symbol over `ℚ_2`** on the representatives
`1, -1, 5, -5, 2, -2, 10, -10` of the square classes (Serre, *A Course in Arithmetic*, III §1.2).
Rows and columns are listed in this order. -/
theorem hilbertSymbol_padicTwoSquareClassRep (i j : Fin 8) :
    hilbertSymbol (padicTwoSquareClassRep i) (padicTwoSquareClassRep j) =
      !![1,  1,  1,  1,  1,  1,  1,  1;
         1, -1,  1, -1,  1, -1,  1, -1;
         1,  1,  1,  1, -1, -1, -1, -1;
         1, -1,  1, -1, -1,  1, -1,  1;
         1,  1, -1, -1,  1,  1, -1, -1;
         1, -1, -1,  1,  1, -1, -1,  1;
         1,  1, -1, -1, -1, -1,  1,  1;
         1, -1, -1,  1, -1,  1,  1, -1] i j := by
  rw [padicTwoSquareClassRep_eq_basisProd, padicTwoSquareClassRep_eq_basisProd,
    hilbertSymbol_basisProd]
  fin_cases i <;> fin_cases j <;> decide

/-- In `ℤ_2`, every element `-1 + 4 w` is a unit. -/
theorem _root_.PadicInt.isUnit_neg_one_add_four_mul (w : ℤ_[2]) : IsUnit (-1 + 4 * w) := by
  rw [(by push_cast; ring : (-1 + 4 * w : ℤ_[2]) = -(1 + (2 : ℕ) * (2 * -w)))]
  exact (PadicInt.isUnit_one_add_of_dvd (dvd_mul_right _ _)).neg

/-- Over `ℚ_2`, the Hilbert symbol of `-1` and a unit `d` with value `-1 + 4 w` for some
`w ∈ ℤ_2` is `-1`. -/
theorem hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul {w : ℤ_[2]} {d : ℚ_[2]ˣ}
    (hd : (d : ℚ_[2]) = ((-1 + 4 * w : ℤ_[2]) : ℚ_[2])) : hilbertSymbol (-1) d = -1 := by
  have hu := PadicInt.isUnit_neg_one_add_four_mul w
  have hev : serreEps hu.unit = 1 := by
    rw [serreEps_eq_one_iff, IsUnit.unit_spec]
    simp only [map_add, map_neg, map_one, map_mul, map_ofNat]
    generalize PadicInt.toZModPow 3 w = r
    revert r
    decide
  rw [hilbertSymbol_padicTwo (α := 0) (β := 0) (u := -1) (v := hu.unit) (by simp)
    (by simp [hd]), serreEps_neg_one, hev]
  simp

end TauCeti
