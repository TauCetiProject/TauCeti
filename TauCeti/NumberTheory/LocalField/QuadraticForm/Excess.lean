/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
public import TauCeti.NumberTheory.Padics.UnitsCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.Algebra.Group.Even
import TauCeti.Data.ZMod.Eight
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Descent
import TauCeti.NumberTheory.HilbertSymbol.Binary
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares

/-!
# The excess and the oddity of a nonzero `p`-adic number

Conway and Sloane attach to a rank-one form `⟨a⟩` over `ℚ_p` a residue modulo eight. Write
`a = p ^ α u` with `u` a unit of `ℤ_p`.

* For an odd prime `p` the **`p`-excess** of `a` is `p ^ α - 1 + 4 k`, where `k = 1` exactly when
  `α` is odd and `u` is not a square (`TauCeti.padicExcess`). As `p ^ 2 ≡ 1 (mod 8)`, it is
  `p - 1 + 4 k` for odd `α` and `0` for even `α`.
* For `p = 2` the **oddity** of `a` is `u + 4 k` modulo eight, where `k = 1` exactly when `α` is odd
  and `χ₈(u) = -1`, that is `u ≡ ±3 (mod 8)` (`TauCeti.padicTwoOddity`).

These are the contributions of a rank-one constituent to the excess of an odd-prime symbol
(`TauCeti.OddPadicSymbol.excess`) and to the total oddity of a `2`-adic symbol
(`TauCeti.TwoAdicSymbol.totalOddity`): `⟨p ^ i u⟩` contributes `p ^ i - 1` plus the antisquare
correction four (`TauCeti.padicExcess_of_eq_pow_mul`), and `⟨2 ^ i m⟩` with odd `m` contributes
`m` plus four (`TauCeti.padicTwoOddity_of_eq_two_pow_mul_intCast`).

Neither function is a homomorphism `ℚ_pˣ → ZMod 8`. Their failure to be one is measured by the
Hilbert symbol: for `a, b ∈ ℚ_pˣ`,

* `e_p(ab) = e_p(a) + e_p(b) + 4 [(a, b)_p = -1]` for odd `p` (`TauCeti.padicExcess_mul`), and
* `o(ab) = o(a) + o(b) - 1 + 4 [(a, b)_2 = -1]` for `p = 2` (`TauCeti.padicTwoOddity_mul`).

Both follow from Serre's closed formulas for the Hilbert symbol. Through these identities, the
Hilbert product formula becomes the oddity formula of Conway and Sloane for rank-one forms over
`ℚ`.

Both functions are constant on square classes. For a diagonal form `⟨a₁, …, aₙ⟩` over `ℚ_p`, the
sums `∑ᵢ e_p(aᵢ)` (`p` odd) and `∑ᵢ o(aᵢ)` (`p = 2`) are therefore isometry invariants: by the two
identities above, an isometry `⟨a, b⟩ ≅ ⟨c, d⟩` of binary forms preserves `ab` up to squares and
the Hilbert symbol, hence `e_p(a) + e_p(b)` and `o(a) + o(b)`, and Witt's chain theorem
(`TauCeti.sum_eq_sum_of_equivalent_weightedSumSquares`) passes from binary forms to all diagonal
forms. These sums are the Conway–Sloane `p`-excess and oddity of the form, the local terms of the
oddity formula. The excess needs `p` odd: over `ℚ_2`, `⟨1, 1⟩ ≅ ⟨2, 2⟩`, by
`(x + y)² + (x - y)² = 2x² + 2y²`, while the sums of the `2`-excesses are `0` and `1 + 1 = 2`;
the oddities agree, being `1 + 1` on both sides.

## Main definitions

* `TauCeti.padicExcess`: the `p`-excess of a nonzero `p`-adic number, for odd `p`.
* `TauCeti.padicTwoOddity`: the oddity of a nonzero `2`-adic number.

## Main results

* `TauCeti.padicExcess_mul`, `TauCeti.padicTwoOddity_mul`: the defects of multiplicativity are
  Hilbert symbols.
* `TauCeti.padicExcess_of_eq_pow_mul`: the excess of `p ^ i u` for a unit `u`.
* `TauCeti.padicTwoOddity_of_eq_two_pow_mul_intCast`: the oddity of `2 ^ i m` for an odd integer
  `m`.
* `TauCeti.padicExcess_eq_of_isSquare_mul`, `TauCeti.padicTwoOddity_eq_of_isSquare_mul`: both
  functions are constant on square classes.
* `TauCeti.sum_padicExcess_eq_of_equivalent`, `TauCeti.sum_padicTwoOddity_eq_of_equivalent`: the
  excess and the oddity of a diagonal form over `ℚ_p` are isometry invariants.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §5 and §7
  (the `p`-excess and the oddity of a form).
* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter I, Theorem 5.2 (Witt's chain
  theorem).
-/

public section

namespace TauCeti

open PadicInt

variable {p : ℕ} [Fact p.Prime]

/-! ### The excess at an odd prime -/

variable (p) in
open Classical in
/-- **The `p`-excess of a nonzero `p`-adic number.** For `a = p ^ α u` with `u` a unit of `ℤ_p`,
it is `p ^ α - 1 + 4 k` modulo eight, where `k = 1` exactly when `α` is odd and `u` is not a
square. For odd `p` this is `p - 1 + 4 k` when `α` is odd and `0` when `α` is even, which is how
it is defined. It is the Conway–Sloane `p`-excess of the rank-one form `⟨a⟩` and is meant for odd
`p`; at `p = 2` the oddity `TauCeti.padicTwoOddity` replaces it. -/
noncomputable def padicExcess (a : ℚ_[p]ˣ) : ZMod 8 :=
  if Odd (a : ℚ_[p]).valuation then
    (p : ZMod 8) - 1 + if IsSquare (padicUnitPart p a : ℤ_[p]) then 0 else 4
  else 0

open Classical in
/-- The defining formula of the `p`-excess, in terms of the valuation and the unit part. -/
theorem padicExcess_def (a : ℚ_[p]ˣ) :
    padicExcess p a = if Odd (a : ℚ_[p]).valuation then
      (p : ZMod 8) - 1 + if IsSquare (padicUnitPart p a : ℤ_[p]) then 0 else 4
    else 0 :=
  (rfl)

open Classical in
/-- The `p`-excess of `p ^ α u`, for a unit `u` of `ℤ_p`. -/
theorem padicExcess_of_eq {a : ℚ_[p]ˣ} {α : ℤ} {u : ℤ_[p]ˣ}
    (ha : (a : ℚ_[p]) = (p : ℚ_[p]) ^ α * (u : ℤ_[p])) :
    padicExcess p a =
      if Odd α then (p : ZMod 8) - 1 + if IsSquare (u : ℤ_[p]) then 0 else 4 else 0 := by
  rw [padicExcess, Padic.valuation_eq_of_eq_zpow_mul ha, padicUnitPart_apply_of_eq ha]

/-- The excess of a `p`-adic number of even valuation is zero; in particular units of `ℤ_p`
have excess zero. -/
theorem padicExcess_eq_zero_of_even_valuation {a : ℚ_[p]ˣ} (ha : Even (a : ℚ_[p]).valuation) :
    padicExcess p a = 0 := by
  rw [padicExcess, ite_eq_right (Int.not_odd_iff_even.mpr ha)]

open Classical in
/-- **The `p`-excess of `p ^ i u`.** At an odd prime `p`, for a unit `u` of `ℤ_p` and `i ≥ 0`, the
excess of `p ^ i u` is `p ^ i - 1`, plus four when `i` is odd and `u` is not a square. This is the
contribution `TauCeti.OddPadicSymbol.excessAt` of a rank-one constituent of scale `p ^ i`. -/
theorem padicExcess_of_eq_pow_mul (hp : p ≠ 2) {a : ℚ_[p]ˣ} (i : ℕ) {u : ℤ_[p]ˣ}
    (ha : (a : ℚ_[p]) = (p : ℚ_[p]) ^ i * (u : ℤ_[p])) :
    padicExcess p a = (p : ZMod 8) ^ i - 1 + if Odd i ∧ ¬IsSquare (u : ℤ_[p]) then 4 else 0 := by
  -- An odd square is `1` modulo eight, so only the parity of `i` matters.
  have hsq : (p : ZMod 8) ^ 2 = 1 :=
    ZMod.natCast_sq_eq_one_of_odd_eight ((Fact.out : p.Prime).odd_of_ne_two hp)
  rw [padicExcess_of_eq (α := i) (by simpa using ha)]
  simp only [Int.odd_natCast]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · have he : ¬Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
    simp [he, pow_mul, hsq]
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    by_cases hu : IsSquare (u : ℤ_[p]) <;>
      simp [ho, hu, pow_succ, pow_mul, hsq]

/-- Twice `p - 1` is `4` modulo eight exactly when `p ≡ 3 (mod 4)`, that is when the sign
`(-1) ^ ((p - 1) / 2)` is `-1`. -/
private theorem natCast_sub_one_add_natCast_sub_one (hp : p ≠ 2) :
    ((p : ZMod 8) - 1) + ((p : ZMod 8) - 1) =
      if (-1 : ℤˣ) ^ ((p - 1) / 2) = -1 then 4 else 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h : ((p : ZMod 8) - 1) + ((p : ZMod 8) - 1) = ((2 * (p - 1) % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
    push_cast [Nat.cast_sub hp1]
    ring
  rw [h]
  rcases Nat.even_or_odd ((p - 1) / 2) with he | ho
  · rw [he.neg_one_pow, ite_eq_right (by decide), show 2 * (p - 1) % 8 = 0 by
      obtain ⟨k, hk⟩ := he
      omega, Nat.cast_zero]
  · rw [ho.neg_one_pow, ite_eq_left rfl, show 2 * (p - 1) % 8 = 4 by
      obtain ⟨k, hk⟩ := ho
      omega, Nat.cast_ofNat]

/-- **The defect of the `p`-excess is the Hilbert symbol.** At an odd prime `p`, for
`a, b ∈ ℚ_pˣ`, the excess of `ab` is the sum of the excesses of `a` and `b`, plus four when the
Hilbert symbol `(a, b)_p` is `-1`. -/
theorem padicExcess_mul (hp : p ≠ 2) (a b : ℚ_[p]ˣ) :
    padicExcess p (a * b) = padicExcess p a + padicExcess p b +
      if hilbertSymbol a b = -1 then 4 else 0 := by
  have ha := coe_eq_zpow_valuation_mul_padicUnitPart a
  have hb := coe_eq_zpow_valuation_mul_padicUnitPart b
  set α := (a : ℚ_[p]).valuation
  set β := (b : ℚ_[p]).valuation
  set u := padicUnitPart p a
  set v := padicUnitPart p b
  have hab : ((a * b : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ (α + β) * ((u * v : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [Units.val_mul, ha, hb, zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
    push_cast
    ring
  -- A unit of `ℤ_p` is a square exactly when the Legendre character of its residue is `1`.
  have hsq (w : ℤ_[p]ˣ) : IsSquare (w : ℤ_[p]) ↔
      (quadraticChar (ZMod p)).toUnitHom (Units.map (toZMod (p := p) : ℤ_[p] →* ZMod p) w) = 1 := by
    rw [PadicInt.isSquare_iff_isSquare_toZMod hp w.isUnit, ← Units.val_eq_one,
      MulChar.coe_toUnitHom, Units.coe_map, MonoidHom.coe_ofClass]
    exact (quadraticChar_one_iff_isSquare (w.isUnit.map (toZMod (p := p))).ne_zero).symm
  rw [padicExcess_of_eq hab, padicExcess_of_eq ha, padicExcess_of_eq hb,
    Padic.hilbertSymbol_formula_of_ne_two hp ha hb]
  -- Only the parities of the exponents enter, as elements of `ZMod 2`.
  simp only [hsq, map_mul, ← uzpow_intCast (R := ZMod 2), Int.cast_mul,
    ← ZMod.intCast_eq_one_iff_odd, Int.cast_add]
  have hQ := natCast_sub_one_add_natCast_sub_one hp
  generalize (p : ZMod 8) - 1 = Q at hQ ⊢
  generalize (-1 : ℤˣ) ^ ((p - 1) / 2) = e at hQ ⊢
  generalize (quadraticChar (ZMod p)).toUnitHom (Units.map (toZMod (p := p) : ℤ_[p] →* ZMod p) u)
    = x
  generalize (quadraticChar (ZMod p)).toUnitHom (Units.map (toZMod (p := p) : ℤ_[p] →* ZMod p) v)
    = y
  generalize (α : ZMod 2) = A
  generalize (β : ZMod 2) = B
  revert Q e x y A B
  decide

/-! ### The oddity of a dyadic number -/

/-- **The oddity of a nonzero `2`-adic number.** For `a = 2 ^ α u` with `u` a unit of `ℤ_2`, it
is `u + 4 k` modulo eight, where `k = 1` exactly when `α` is odd and `χ₈(u) = -1`, that is
`u ≡ ±3 (mod 8)`. It is the Conway–Sloane oddity of the rank-one form `⟨a⟩`, the contribution
of a rank-one constituent to `TauCeti.TwoAdicSymbol.totalOddity`. -/
noncomputable def padicTwoOddity (a : ℚ_[2]ˣ) : ZMod 8 :=
  (toZModPow 3 (padicUnitPart 2 a : ℤ_[2]) : ZMod 8) +
    if Odd (a : ℚ_[2]).valuation ∧ ZMod.χ₈ (toZModPow 3 (padicUnitPart 2 a : ℤ_[2])) = -1 then 4
    else 0

/-- The defining formula of the oddity, in terms of the valuation and the unit part. -/
theorem padicTwoOddity_def (a : ℚ_[2]ˣ) :
    padicTwoOddity a = (toZModPow 3 (padicUnitPart 2 a : ℤ_[2]) : ZMod 8) +
      if Odd (a : ℚ_[2]).valuation ∧ ZMod.χ₈ (toZModPow 3 (padicUnitPart 2 a : ℤ_[2])) = -1 then 4
      else 0 :=
  (rfl)

/-- The oddity of `2 ^ α u`, for a unit `u` of `ℤ_2`. -/
theorem padicTwoOddity_of_eq {a : ℚ_[2]ˣ} {α : ℤ} {u : ℤ_[2]ˣ}
    (ha : (a : ℚ_[2]) = 2 ^ α * (u : ℤ_[2])) :
    padicTwoOddity a = (toZModPow 3 (u : ℤ_[2]) : ZMod 8) +
      if Odd α ∧ ZMod.χ₈ (toZModPow 3 (u : ℤ_[2])) = -1 then 4 else 0 := by
  have ha' : (a : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ α * (u : ℤ_[2]) := by exact_mod_cast ha
  rw [padicTwoOddity, Padic.valuation_eq_of_eq_zpow_mul ha', padicUnitPart_apply_of_eq ha']

/-- **The oddity of `2 ^ i m`.** For an odd integer `m` and `i ≥ 0`, the oddity of `2 ^ i m` is
`m`, plus four when `i` is odd and `χ₈(m) = -1`. This is the contribution of the rank-one
constituent `⟨2 ^ i m⟩` to the total oddity of a `2`-adic symbol. -/
theorem padicTwoOddity_of_eq_two_pow_mul_intCast {a : ℚ_[2]ˣ} (i : ℕ) {m : ℤ} (hm : Odd m)
    (ha : (a : ℚ_[2]) = 2 ^ i * m) :
    padicTwoOddity a = (m : ZMod 8) + if Odd i ∧ ZMod.χ₈ (m : ZMod 8) = -1 then 4 else 0 := by
  have hum : IsUnit (m : ℤ_[2]) :=
    PadicInt.isUnit_intCast_iff.mpr (by simpa [← even_iff_two_dvd] using hm)
  rw [padicTwoOddity_of_eq (α := i) (u := hum.unit) (by simp [ha]), IsUnit.unit_spec, map_intCast]
  simp only [Int.odd_natCast]

/-- **The defect of the oddity is the Hilbert symbol.** For `a, b ∈ ℚ_2ˣ`, the oddity of `ab` is
the sum of the oddities of `a` and `b`, minus one, plus four when the Hilbert symbol `(a, b)_2`
is `-1`. -/
theorem padicTwoOddity_mul (a b : ℚ_[2]ˣ) :
    padicTwoOddity (a * b) = padicTwoOddity a + padicTwoOddity b - 1 +
      if hilbertSymbol a b = -1 then 4 else 0 := by
  -- A bit of `ZMod 2` is the indicator of the condition for it to be `1`.
  have hbit {x : ZMod 2} {P : Prop} [Decidable P] (h : x = 1 ↔ P) : x = if P then 1 else 0 := by
    split_ifs with hP
    · exact h.mpr hP
    · exact (by decide : ∀ y : ZMod 2, y ≠ 1 → y = 0) x (mt h.mp hP)
  have ha := coe_eq_zpow_valuation_mul_padicUnitPart a
  have hb := coe_eq_zpow_valuation_mul_padicUnitPart b
  set α := (a : ℚ_[2]).valuation
  set β := (b : ℚ_[2]).valuation
  set u := padicUnitPart 2 a
  set v := padicUnitPart 2 b
  have ha' : (a : ℚ_[2]) = 2 ^ α * (u : ℤ_[2]) := by exact_mod_cast ha
  have hb' : (b : ℚ_[2]) = 2 ^ β * (v : ℤ_[2]) := by exact_mod_cast hb
  have hab : ((a * b : ℚ_[2]ˣ) : ℚ_[2]) = 2 ^ (α + β) * ((u * v : ℤ_[2]ˣ) : ℤ_[2]) := by
    rw [Units.val_mul, ha', hb', zpow_add₀ two_ne_zero]
    push_cast
    ring
  rw [padicTwoOddity_of_eq hab, padicTwoOddity_of_eq ha', padicTwoOddity_of_eq hb',
    hilbertSymbol_padicTwo ha' hb']
  -- The bits `ε` and `ω` are read off `u` and `v` modulo eight.
  rw [hbit (serreEps_eq_one_iff u), hbit (serreEps_eq_one_iff v), hbit (serreOmega_eq_one_iff u),
    hbit (serreOmega_eq_one_iff v)]
  simp only [Units.val_mul, map_mul, ← ZMod.intCast_eq_one_iff_odd, Int.cast_add]
  -- Everything is now read off `u` and `v` modulo eight and the parities of `α` and `β`.
  have hu := isUnit_iff_toZModPow_three_mul_self.mp u.isUnit
  have hv := isUnit_iff_toZModPow_three_mul_self.mp v.isUnit
  generalize toZModPow 3 (u : ℤ_[2]) = r at hu ⊢
  generalize toZModPow 3 (v : ℤ_[2]) = s at hv ⊢
  generalize (α : ZMod 2) = A
  generalize (β : ZMod 2) = B
  revert r s A B
  decide

/-! ### Square classes and isometries of diagonal forms -/

/-- Multiplying by a square does not change the `p`-excess. -/
private theorem padicExcess_mul_mul_self (a s : ℚ_[p]ˣ) :
    padicExcess p (a * (s * s)) = padicExcess p a := by
  classical
  have ha := coe_eq_zpow_valuation_mul_padicUnitPart a
  have hs := coe_eq_zpow_valuation_mul_padicUnitPart s
  set α := (a : ℚ_[p]).valuation
  set β := (s : ℚ_[p]).valuation
  set u := padicUnitPart p a
  set v := padicUnitPart p s
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h : ((a * (s * s) : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) ^ (α + β + β) *
      ((u * (v * v) : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [Units.val_mul, Units.val_mul, ha, hs, zpow_add₀ hp0, zpow_add₀ hp0]
    push_cast
    ring
  rw [padicExcess_of_eq h, padicExcess_of_eq ha, Units.val_mul, Units.val_mul,
    (v.isUnit.mul v.isUnit).isSquare_mul_iff_right ⟨_, rfl⟩]
  simp [Int.odd_add, add_assoc]

/-- **The `p`-excess is constant on square classes**: if `ab` is a square, then `a` and `b` have
the same `p`-excess. -/
theorem padicExcess_eq_of_isSquare_mul {a b : ℚ_[p]ˣ} (h : IsSquare (a * b)) :
    padicExcess p a = padicExcess p b := by
  obtain ⟨c, hc⟩ := h
  have hb : b = a * (c * a⁻¹ * (c * a⁻¹)) := by
    rw [mul_mul_mul_comm, ← hc, mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_comm,
      inv_mul_cancel_right]
  rw [hb, padicExcess_mul_mul_self]

/-- Multiplying by a square does not change the oddity: a unit of `ℤ_2` has square `1` modulo
eight. -/
private theorem padicTwoOddity_mul_mul_self (a s : ℚ_[2]ˣ) :
    padicTwoOddity (a * (s * s)) = padicTwoOddity a := by
  have ha := coe_eq_zpow_valuation_mul_padicUnitPart a
  have hs := coe_eq_zpow_valuation_mul_padicUnitPart s
  set α := (a : ℚ_[2]).valuation
  set β := (s : ℚ_[2]).valuation
  set u := padicUnitPart 2 a
  set v := padicUnitPart 2 s
  have ha' : (a : ℚ_[2]) = 2 ^ α * (u : ℤ_[2]) := by exact_mod_cast ha
  have hs' : (s : ℚ_[2]) = 2 ^ β * (v : ℤ_[2]) := by exact_mod_cast hs
  have h : ((a * (s * s) : ℚ_[2]ˣ) : ℚ_[2]) = 2 ^ (α + β + β) *
      ((u * (v * v) : ℤ_[2]ˣ) : ℤ_[2]) := by
    rw [Units.val_mul, Units.val_mul, ha', hs', zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    push_cast
    ring
  have hv : toZModPow 3 (v : ℤ_[2]) * toZModPow 3 (v : ℤ_[2]) = 1 :=
    isUnit_iff_toZModPow_three_mul_self.mp v.isUnit
  rw [padicTwoOddity_of_eq h, padicTwoOddity_of_eq ha', Units.val_mul, Units.val_mul, map_mul,
    map_mul, hv, mul_one]
  simp [Int.odd_add, add_assoc]

/-- **The oddity is constant on square classes**: if `ab` is a square, then `a` and `b` have the
same oddity. -/
theorem padicTwoOddity_eq_of_isSquare_mul {a b : ℚ_[2]ˣ} (h : IsSquare (a * b)) :
    padicTwoOddity a = padicTwoOddity b := by
  obtain ⟨c, hc⟩ := h
  have hb : b = a * (c * a⁻¹ * (c * a⁻¹)) := by
    rw [mul_mul_mul_comm, ← hc, mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_comm,
      inv_mul_cancel_right]
  rw [hb, padicTwoOddity_mul_mul_self]

/-- **The `p`-excess of a diagonal form is an isometry invariant.** At an odd prime `p`, if the
diagonal forms `⟨w i⟩` and `⟨w' k⟩` over `ℚ_p` are isometric, then
`∑ᵢ e_p(w i) = ∑ₖ e_p(w' k)`. This fails at `p = 2`, for `⟨1, 1⟩ ≅ ⟨2, 2⟩`. -/
theorem sum_padicExcess_eq_of_equivalent (hp : p ≠ 2) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι → ℚ_[p]ˣ} {w' : κ → ℚ_[p]ˣ}
    (h : (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w i : ℚ_[p])).Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w' i : ℚ_[p]))) :
    ∑ i, padicExcess p (w i) = ∑ i, padicExcess p (w' i) := by
  refine sum_eq_sum_of_equivalent_weightedSumSquares (padicExcess p)
    (fun _ _ ↦ padicExcess_eq_of_isSquare_mul) (fun a b c d hab ↦ ?_) h
  -- The defects of `ab` and `cd` agree: equal excesses and equal Hilbert symbols.
  have h₁ := padicExcess_mul hp a b
  have h₂ := padicExcess_mul hp c d
  rw [padicExcess_eq_of_isSquare_mul ((equivalent_binary_iff a b c d).mp hab).1,
    hilbertSymbol_eq_of_equivalent_binary hab] at h₁
  linear_combination h₂ - h₁

/-- **The oddity of a diagonal form is an isometry invariant.** If the diagonal forms `⟨w i⟩` and
`⟨w' k⟩` over `ℚ_2` are isometric, then `∑ᵢ o(w i) = ∑ₖ o(w' k)`. For instance the sign walk
`⟨1, 4⟩ ≅ ⟨5, 20⟩` has oddities `1 + 1` and `5 + 5`, both `2` modulo eight. -/
theorem sum_padicTwoOddity_eq_of_equivalent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι → ℚ_[2]ˣ} {w' : κ → ℚ_[2]ˣ}
    (h : (QuadraticMap.weightedSumSquares ℚ_[2] fun i ↦ (w i : ℚ_[2])).Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[2] fun i ↦ (w' i : ℚ_[2]))) :
    ∑ i, padicTwoOddity (w i) = ∑ i, padicTwoOddity (w' i) := by
  refine sum_eq_sum_of_equivalent_weightedSumSquares padicTwoOddity
    (fun _ _ ↦ padicTwoOddity_eq_of_isSquare_mul) (fun a b c d hab ↦ ?_) h
  have h₁ := padicTwoOddity_mul a b
  have h₂ := padicTwoOddity_mul c d
  rw [padicTwoOddity_eq_of_isSquare_mul ((equivalent_binary_iff a b c d).mp hab).1,
    hilbertSymbol_eq_of_equivalent_binary hab] at h₁
  linear_combination h₂ - h₁

end TauCeti
