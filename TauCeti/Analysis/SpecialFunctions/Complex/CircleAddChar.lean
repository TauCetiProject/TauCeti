/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.Group.AddChar.Prod
public import TauCeti.Data.Nat.Factorization.Basic
public import TauCeti.Data.ZMod.MulCastHom

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.UnitCircle
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.Data.ZMod.ChineseRemainder
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Values of the standard circle character of `ZMod N`

Mathlib's `ZMod.toCircle` sends `j : ZMod N` to `exp (2πij/N)`. At level `2n` it sends `n`
to `exp (πi) = -1`, giving conversions between products of `{±1}`-signs and `ZMod (2 * n)`
half-level shifts under `ZMod.stdAddChar`. Since `ZMod N` is discrete, `ZMod.toCircle` is also a
continuous character of `Multiplicative (ZMod N)` (`ZMod.toCircleContinuousMonoidHom`), the form in
which it acts on lines of characters; for `N = 2` it is the sign character `ℤ/2 → {±1} ⊆ U(1)`.
The distance from `1` to a character value is bounded
below using the distance of the corresponding residue to zero around the circle. The resulting
reciprocal-chord and geometric-sum bounds give `N` times the harmonic number `H_{N-1}`, and hence a
logarithmic estimate, after summing over nonzero frequencies.

## Main results

* `ZMod.coe_toCircle_natCast_self`: `ZMod.toCircle (n : ZMod (2n)) = -1`.
* `ZMod.stdAddChar_natCast_self`: `ZMod.stdAddChar (n : ZMod (2n)) = -1`.
* `ZMod.stdAddChar_one_zmod_two`: `ZMod.stdAddChar (1 : ZMod 2) = -1`.
* `ZMod.toCircleContinuousMonoidHom`: `ZMod.toCircle` as a continuous character of
  `Multiplicative (ZMod N)`; for `N = 2` it sends the generator to
  `ZMod.toCircle 1 = -1` (`ZMod.toCircle_one_zmod_two`).
* `ZMod.neg_one_uzpow_smul_eq_toCircle_mul`: the sign action `(-1) ^ s` of `s : ZMod 2` on `ℂ` is
  multiplication by `ZMod.toCircle s`.
* `ZMod.stdAddChar_natCast_sq`: `ZMod.stdAddChar (r²) = exp (2πi r²/N)` for a natural number `r`.
* `ZMod.sum_stdAddChar_sq`, `ZMod.sum_stdAddChar_neg_sq`: the sum of `ZMod.stdAddChar (±t²)` over
  `ZMod N` is the sum of `exp (±2πi r²/N)` over `r < N`.
* `ZMod.prod_pow_mul_stdAddChar_eq_stdAddChar_add_ite`: absorbing a product of `{±1}` powers into
  a `ZMod (2n)` shift inside `stdAddChar`.
* `ZMod.stdAddChar_sum_add_ite_eq_prod_pow_mul_stdAddChar`: expanding a sum of conditional `n`
  shifts inside `stdAddChar` into a product of `{±1}` powers.
* `ZMod.le_norm_stdAddChar_sub_one`: a lower bound for the distance to `1`.
* `ZMod.isPrimitive_toCircle`: the standard circle-valued character is primitive.
* `ZMod.map_stdAddChar_of_map_stdAddChar_one`: a multiplicative map of `ℂ` sending `ζ_N` to
  `ζ_N^d` sends every character value `stdAddChar j` to `stdAddChar (d * j)`.
* `ZMod.stdAddChar_one_eq_exp`: `stdAddChar 1 = exp (2πi/N)`.
* `ZMod.isPrimitiveRoot_stdAddChar_one`: `ζ_N = stdAddChar 1` is a primitive `N`-th root of unity.
* `ZMod.exists_stdAddChar_eq_of_pow_eq_one`: every `N`-th root of unity is a value of `stdAddChar`.
* `ZMod.isUnit_stdAddChar_one_sub_one`: for `N ≠ 1`, `stdAddChar 1 - 1` is a unit, the
  nondegeneracy hypothesis of `AddChar.existsUnique_compAddMonoidHom`.
* `ZMod.exists_map_stdAddChar_one_eq`: every ring endomorphism of `ℂ` sends `ζ_N` to `ζ_N^d` for
  a unit `d` of `ZMod N`.
* `ZMod.stdAddChar_intCast_natCast_mul`: for `N = m n`, the standard character modulo `N` at
  `n x` is the standard character modulo `m` at `x`.
* `ZMod.stdAddChar_mulCastHom`: for `n = m k`, the standard character modulo `n` at the
  multiple `k t` (`ZMod.mulCastHom`) of `t` modulo `m` is the standard character modulo `m` at
  `t`; and `ZMod.stdAddChar_castHom_mul`: the standard character modulo `m` at `(u mod m) s` is
  the standard character modulo `n` at `u (k s)`.
* `ZMod.map_stdAddChar_one_of_dvd`: for `M ∣ N`, a multiplicative map of `ℂ` sending `ζ_N` to
  `ζ_N^d` sends `ζ_M` to `ζ_M^d`, with `d` reduced modulo `M`.
* `ZMod.stdAddChar_intCast_eq_mul_of_add_eq_one`: if `u n + v m = 1`, then
  `e(k / (m n)) = e(u k / m) e(v k / n)` for every integer `k`.
* `ZMod.stdAddChar_eq_mul_of_coprime`: for coprime `c₁, c₂`, the standard character modulo
  `c₁ c₂` is `e(c₂' x / c₁) e(c₁' x / c₂)` with `c₂' c₂ ≡ 1 (mod c₁)` and `c₁' c₁ ≡ 1 (mod c₂)`.
* `ZMod.stdAddChar_compAddMonoidHom_chineseRemainder_symm`: the same statement for characters,
  along the inverse of `ZMod.chineseRemainder` and with `AddChar.coprodEquiv`.
* `ZMod.stdAddChar_eq_prod_primeFactors`: the standard character modulo `c` is the product over
  the prime-power parts `q_p` of `c` of `e(r_p' x / q_p)`, with `r_p' r_p ≡ 1 (mod q_p)` for the
  cofactor `r_p = c / q_p`.
* `ZMod.two_div_norm_stdAddChar_sub_one_le`: an upper bound for the reciprocal chord length.
* `ZMod.norm_stdAddChar_sub_one`: the chord length `‖stdAddChar k - 1‖ = 2 sin (π k / N)`.
* `ZMod.norm_stdAddChar_sub_one_sq`: its square, `2 (1 - cos (2π k / N))`.
* `ZMod.dist_stdAddChar`: the distance `2 sin (π (j - k) / N)` of the values at `j` and `k`.
* `ZMod.norm_sum_range_stdAddChar_mul_add_le`: a geometric-sum bound at nonzero frequency.
* `ZMod.norm_sum_range_stdAddChar_mul_add_le_min`: the same bound as
  `min (H, 1 / sin (π k / N))` for a sum of length `H`.
* `ZMod.sum_norm_sum_range_stdAddChar_mul_add_le_sum_min`: the summed geometric-sum bound
  `∑_{b=1}^{N-1} min (H, 1 / sin (π b / N))`.
* `ZMod.norm_sum_stdAddChar_mul_two_mul_sin`: the partial sum `σ = ∑_{k < m} e(k / (d m))`
  satisfies `‖σ‖ · 2 sin (π / (d m)) = 2 sin (π / d)`, so `‖σ‖ = sin (π / d) / sin (π / (d m))`
  when `d m ≥ 2`.
* `ZMod.sum_norm_sum_range_stdAddChar_mul_add_le_harmonic`: the summed geometric-sum bound,
  in terms of the harmonic number `H_{N-1}`.
* `ZMod.sum_norm_sum_range_stdAddChar_mul_add_le`: the summed geometric-sum bound, in terms of
  the logarithm of the modulus.
-/

public section

namespace ZMod

open Finset
open scoped Real

/-- The standard circle character of `ZMod (2n)` sends `n` to `exp (πi) = -1`. -/
theorem coe_toCircle_natCast_self (n : ℕ) [NeZero n] :
    ((toCircle ((n : ℕ) : ZMod (2 * n)) : Circle) : ℂ) = -1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [toCircle_natCast, Nat.cast_mul, Nat.cast_two]
  have : 2 * π * Complex.I * n / (2 * n) = π * Complex.I := by
    field_simp
  rw [this, Complex.exp_pi_mul_I]

/-- The standard additive character of `ZMod (2 * n)` sends `n` to `-1`. -/
@[simp]
theorem stdAddChar_natCast_self (n : ℕ) [NeZero n] :
    stdAddChar ((n : ℕ) : ZMod (2 * n)) = -1 := by
  rw [stdAddChar_apply, coe_toCircle_natCast_self]

/-- The standard additive character of `ZMod 2` sends `1` to `-1`. -/
@[simp]
theorem stdAddChar_one_zmod_two : stdAddChar (1 : ZMod 2) = -1 := by
  simpa using stdAddChar_natCast_self 1

/-- The standard circle character of `ZMod N` as a continuous character of the discrete group
`Multiplicative (ZMod N)`: `ofAdd j ↦ exp (2πij/N)`. For `N = 2` it is the sign character, sending
the generator to `-1` (`ZMod.toCircle_one_zmod_two`). -/
noncomputable def toCircleContinuousMonoidHom (N : ℕ) [NeZero N] :
    Multiplicative (ZMod N) →ₜ* Circle where
  toMonoidHom := (toCircle (N := N)).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- The continuous character `ZMod.toCircleContinuousMonoidHom N` is `ZMod.toCircle`. -/
@[simp]
theorem toCircleContinuousMonoidHom_ofAdd {N : ℕ} [NeZero N] (j : ZMod N) :
    toCircleContinuousMonoidHom N (Multiplicative.ofAdd j) = toCircle j :=
  (rfl)

/-- The standard circle character of `ZMod 2` sends `1` to `-1`. -/
@[simp]
theorem toCircle_one_zmod_two : toCircle (1 : ZMod 2) = -1 :=
  Subtype.ext <| by rw [← stdAddChar_apply, stdAddChar_one_zmod_two, Circle.coe_neg, Circle.coe_one]

/-- Multiplication by the sign `(-1) ^ s` is multiplication by the value at `s` of the sign
character `ZMod.toCircle` of `ZMod 2`. -/
theorem neg_one_uzpow_smul_eq_toCircle_mul (s : ZMod 2) (w : ℂ) :
    (-1 : ℤˣ) ^ s • w = (toCircle s : ℂ) * w := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by decide +revert
  · simp
  · simp [Units.smul_def]

/-- The standard additive character at the square of a natural number `r` is `exp (2πi r²/N)`. -/
theorem stdAddChar_natCast_sq {N : ℕ} [NeZero N] (r : ℕ) :
    stdAddChar ((r : ZMod N) ^ 2) = Complex.exp (2 * π * Complex.I * (r : ℂ) ^ 2 / N) := by
  have h := stdAddChar_coe (N := N) ((r : ℤ) ^ 2)
  push_cast at h
  exact h

/-- The quadratic Gauss sum of the standard additive character of `ZMod N`, as a sum of complex
exponentials over the representatives `r < N`. -/
theorem sum_stdAddChar_sq (N : ℕ) [NeZero N] :
    ∑ t : ZMod N, stdAddChar (t ^ 2) =
      ∑ r ∈ range N, Complex.exp (2 * π * Complex.I * (r : ℂ) ^ 2 / N) := by
  rw [← sum_val_eq_sum_range fun r : ℕ ↦ Complex.exp (2 * π * Complex.I * (r : ℂ) ^ 2 / N)]
  simp only [← stdAddChar_natCast_sq, natCast_zmod_val]

/-- The conjugate quadratic Gauss sum of the standard additive character of `ZMod N`, as a sum of
complex exponentials over the representatives `r < N`. -/
theorem sum_stdAddChar_neg_sq (N : ℕ) [NeZero N] :
    ∑ t : ZMod N, stdAddChar (-t ^ 2) =
      ∑ r ∈ range N, Complex.exp (-(2 * π * Complex.I * (r : ℂ) ^ 2 / N)) := by
  rw [← sum_val_eq_sum_range fun r : ℕ ↦ Complex.exp (-(2 * π * Complex.I * (r : ℂ) ^ 2 / N))]
  simp only [Complex.exp_neg, ← stdAddChar_natCast_sq, natCast_zmod_val, AddChar.map_neg_eq_inv]

/-- Multiplying `stdAddChar x` on `ZMod (2 * n)` by a product of `{±1}` powers shifts `x` by `n`
whenever the product is `-1`. -/
theorem prod_pow_mul_stdAddChar_eq_stdAddChar_add_ite {ι : Type*} {n : ℕ} [NeZero n]
    {u : Finset ι} {s : ι → ℤ} (hs : ∀ i ∈ u, s i = 1 ∨ s i = -1)
    (x : ZMod (2 * n)) (e : ι → ℕ) :
    (∏ i ∈ u, (s i : ℂ) ^ e i) * stdAddChar x =
      stdAddChar (x + if ∏ i ∈ u, s i ^ e i = -1 then (n : ZMod (2 * n)) else 0) := by
  have hprod : (∏ i ∈ u, s i ^ e i) = 1 ∨ (∏ i ∈ u, s i ^ e i) = -1 :=
    Finset.prod_eq_one_or_neg_one u fun i hi ↦
      (hs i hi).elim (fun h ↦ .inl (by rw [h, one_pow]))
        (fun h ↦ by rw [h]; exact neg_one_pow_eq_or ℤ (e i))
  have hcast : (∏ i ∈ u, (s i : ℂ) ^ e i) = ((∏ i ∈ u, s i ^ e i : ℤ) : ℂ) := by
    simp only [Int.cast_prod, Int.cast_pow]
  rw [hcast]
  rcases hprod with h | h <;> simp [h, AddChar.map_add_eq_mul]

/-- Evaluating `stdAddChar` on a sum of `ZMod (2 * n)` terms shifted by `n` when `Odd (e i)` and
`s i = -1` factors out the product of `(s i : ℂ) ^ e i`. -/
theorem stdAddChar_sum_add_ite_eq_prod_pow_mul_stdAddChar {ι : Type*} {n : ℕ} [NeZero n]
    {u : Finset ι} {s : ι → ℤ} (hs : ∀ i ∈ u, s i = 1 ∨ s i = -1)
    (t : ι → ZMod (2 * n)) (e : ι → ℕ) :
    stdAddChar (∑ i ∈ u, (t i + if Odd (e i) ∧ s i = -1 then (n : ZMod (2 * n)) else 0)) =
      (∏ i ∈ u, (s i : ℂ) ^ e i) * stdAddChar (∑ i ∈ u, t i) := by
  rw [Finset.sum_add_distrib, AddChar.map_add_eq_mul, mul_comm, AddChar.map_sum_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rcases hs i hi with hsi | hsi
  · simp [hsi]
  · rcases Nat.even_or_odd (e i) with hm | hm
    · simp [hsi, hm.neg_one_pow, Nat.not_odd_iff_even.mpr hm]
    · simp only [hsi, hm, hm.neg_one_pow, and_self, ↓reduceIte, Int.cast_neg, Int.cast_one]
      exact stdAddChar_natCast_self n

/-- The chord from `1` to the standard character at `k` has length at least four times
the absolute value of the centered residue divided by the modulus. -/
theorem le_norm_stdAddChar_sub_one {N : ℕ} [NeZero N] (k : ZMod N) :
    4 * (k.valMinAbs.natAbs : ℝ) / N ≤ ‖stdAddChar k - 1‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk : (k.valMinAbs.natAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast Nat.le_div_two_iff_mul_two_le.mp k.natAbs_valMinAbs_le
  have habs : |(k.valMinAbs : ℝ)| = k.valMinAbs.natAbs := by
    simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hchar : stdAddChar k = Complex.exp (Complex.I * (↑(2 * (π *
      ((k.valMinAbs : ℝ) / N))) : ℂ)) := by
    calc
      stdAddChar k = stdAddChar (k.valMinAbs : ZMod N) := by rw [coe_valMinAbs]
      _ = _ := by
        rw [stdAddChar_coe]
        push_cast
        congr 1
        ring
  have harg : |π * ((k.valMinAbs : ℝ) / N)| = π * ((k.valMinAbs.natAbs : ℝ) / N) := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, habs, abs_of_pos hN]
  have hhalf : |π * ((k.valMinAbs : ℝ) / N)| ≤ π / 2 := by
    rw [harg, div_eq_mul_inv π 2]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hN).mpr (by linarith)) Real.pi_pos.le
  rw [hchar, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = 2 * (2 / π * |π * ((k.valMinAbs : ℝ) / N)|) := by
      rw [harg]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hhalf) (by norm_num)

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The standard `Circle`-valued additive character of `ZMod N` is primitive. -/
theorem isPrimitive_toCircle : (ZMod.toCircle (N := N)).IsPrimitive := by
  apply AddChar.IsPrimitive.of_compMulHom (f := Circle.coeHom)
  simpa only [ZMod.stdAddChar] using ZMod.isPrimitive_stdAddChar N

/-- A multiplicative map of `ℂ` sending the generator `ζ_N = stdAddChar 1` to
`stdAddChar d = ζ_N^d` sends every value `stdAddChar j` to `stdAddChar (d * j)`. -/
theorem map_stdAddChar_of_map_stdAddChar_one {F : Type*} [FunLike F ℂ ℂ]
    [MonoidHomClass F ℂ ℂ] {σ : F} {d : ZMod N} (hσ : σ (stdAddChar (1 : ZMod N)) = stdAddChar d)
    (j : ZMod N) : σ (stdAddChar j) = stdAddChar (d * j) := by
  have hj : stdAddChar j = stdAddChar (1 : ZMod N) ^ j.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, natCast_zmod_val]
  rw [hj, map_pow, hσ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_comm]

/-- The value of the standard additive character at `1` is `exp (2πi/N)`. -/
theorem stdAddChar_one_eq_exp :
    stdAddChar (1 : ZMod N) = Complex.exp (2 * π * Complex.I / N) := by
  simpa using stdAddChar_coe (N := N) 1

variable (N) in
/-- The generator `ζ_N = stdAddChar 1 = exp (2πi/N)` is a primitive `N`-th root of unity. -/
theorem isPrimitiveRoot_stdAddChar_one : IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
  rw [stdAddChar_one_eq_exp]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

/-- Every complex `N`-th root of unity is a value of the standard additive character. -/
theorem exists_stdAddChar_eq_of_pow_eq_one {z : ℂ} (hz : z ^ N = 1) :
    ∃ j : ZMod N, stdAddChar j = z := by
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_stdAddChar_one N).eq_pow_of_pow_eq_one hz
  exact ⟨i, by rw [← hi, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]⟩

/-- For `N ≠ 1`, `stdAddChar 1 - 1` is a unit of `ℂ`: the standard character of `ZMod N` is
nondegenerate. -/
theorem isUnit_stdAddChar_one_sub_one [Nontrivial (ZMod N)] :
    IsUnit (stdAddChar (1 : ZMod N) - 1) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero, ← AddChar.map_zero_eq_one (stdAddChar (N := N))]
  exact injective_stdAddChar.ne one_ne_zero

/-- Every ring endomorphism of `ℂ` sends `ζ_N = stdAddChar 1` to `ζ_N^d = stdAddChar d` for a
unit `d` of `ZMod N`, since it sends primitive `N`-th roots of unity to primitive ones. -/
theorem exists_map_stdAddChar_one_eq {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (σ : F) :
    ∃ d : (ZMod N)ˣ, σ (stdAddChar (1 : ZMod N)) = stdAddChar (d : ZMod N) := by
  have hζ := isPrimitiveRoot_stdAddChar_one N
  have hσ := hζ.map_of_injective (f := σ) (by simpa using RingHom.injective (σ : ℂ →+* ℂ))
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hσ.pow_eq_one
  refine ⟨unitOfCoprime i ((hζ.pow_iff_coprime (NeZero.pos N) i).mp (hi ▸ hσ)), ?_⟩
  rw [coe_unitOfCoprime, ← hi, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

/-- **The standard additive character at a multiple.** For `N = m n`, the standard additive
character modulo `N` at `n x` is the standard additive character modulo `m` at `x`: both are
`e^(2π i x / m)`. -/
theorem stdAddChar_intCast_natCast_mul {N m n : ℕ} [NeZero N] [NeZero m] (hN : N = m * n)
    (x : ℤ) : stdAddChar (((n * x : ℤ) : ZMod N)) = stdAddChar (x : ZMod m) := by
  subst hN
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (NeZero.ne (m * n)))
  rw [stdAddChar_coe, stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- **The standard character at a multiple, through `ZMod.mulCastHom`.** For `n = m k`, the
standard character modulo `n` at the multiple `k t` of `t` modulo `m` is the standard character
modulo `m` at `t`. -/
@[simp]
theorem stdAddChar_mulCastHom {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ) (h : m * k = n)
    (t : ZMod m) : stdAddChar (mulCastHom k h t) = stdAddChar t := by
  obtain ⟨t, rfl⟩ := intCast_surjective t
  rw [mulCastHom_intCast, ← Int.cast_natCast k, ← Int.cast_mul, mul_comm t]
  exact stdAddChar_intCast_natCast_mul h.symm t

/-- **The standard character under reduction.** For `n = m k`, `u` modulo `n` and `s` modulo `m`,
the standard character modulo `m` at `(u mod m) s` is the standard character modulo `n` at
`u (k s)`. -/
theorem stdAddChar_castHom_mul {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ) (h : m * k = n)
    (u : ZMod n) (s : ZMod m) :
    stdAddChar (castHom (Dvd.intro k h) (ZMod m) u * s) = stdAddChar (u * mulCastHom k h s) := by
  rw [← mulCastHom_castHom_mul, stdAddChar_mulCastHom]

/-- **Divisor levels.** For `M ∣ N`, a multiplicative map of `ℂ` sending `ζ_N = stdAddChar 1` to
`ζ_N^d = stdAddChar d` sends `ζ_M = ζ_N^(N/M)` to `ζ_M^d = stdAddChar d`, with `d` reduced
modulo `M`. -/
theorem map_stdAddChar_one_of_dvd {F : Type*} [FunLike F ℂ ℂ] [MonoidHomClass F ℂ ℂ] {σ : F}
    {M : ℕ} [NeZero M] (h : M ∣ N) {d : ZMod N}
    (hσ : σ (stdAddChar (1 : ZMod N)) = stdAddChar d) :
    σ (stdAddChar (1 : ZMod M)) = stdAddChar (castHom h (ZMod M) d) := by
  obtain ⟨k, hk⟩ := id h
  obtain ⟨x, rfl⟩ := intCast_surjective d
  have h₁ := stdAddChar_intCast_natCast_mul hk 1
  rw [Int.cast_one] at h₁
  rw [← h₁, map_stdAddChar_of_map_stdAddChar_one hσ, map_intCast,
    ← stdAddChar_intCast_natCast_mul hk x]
  push_cast
  ring_nf

/-- **The standard character at an integer, for coprime moduli.** If `u n + v m = 1`, then
`e(k / (m n)) = e(u k / m) e(v k / n)`, where `e(t) = exp (2πi t)`. In the Gauss sum of an
integer quadratic form modulo coprime `m` and `n`, this identity splits the character at the
value `k` of the quadratic form into one factor modulo each of `m` and `n`. -/
theorem stdAddChar_intCast_eq_mul_of_add_eq_one {m n : ℕ} [NeZero m] [NeZero n] {u v : ℤ}
    (huv : u * n + v * m = 1) (k : ℤ) :
    stdAddChar (k : ZMod (m * n)) =
      stdAddChar ((u * k : ℤ) : ZMod m) * stdAddChar ((v * k : ℤ) : ZMod n) := by
  -- The computation is adapted from the coprime case of the quadratic Gauss sum,
  -- `Matrix.sum_stdAddChar_dotProduct_mulVec_mul`.
  have hk : k = n * (u * k) + m * (v * k) := by linear_combination (-k) * huv
  conv_lhs => rw [hk]
  rw [Int.cast_add, AddChar.map_add_eq_mul, stdAddChar_intCast_natCast_mul rfl,
    stdAddChar_intCast_natCast_mul (mul_comm m n)]

/-- **The standard character modulo a product of coprime moduli** is the product of two standard
characters, one modulo each factor: `e(x / (c₁ c₂)) = e(c₂' x₁ / c₁) e(c₁' x₂ / c₂)`, where
`e(t) = exp (2πi t)`. For the factor modulo `c₁`, reduce `x` modulo `c₁` to `x₁`, multiply by
`c₂' = c₂⁻¹` modulo `c₁`, and evaluate the standard character modulo `c₁`. The factor modulo `c₂`
uses `x₂`, the reduction of `x` modulo `c₂`, and `c₁' = c₁⁻¹` modulo `c₂`. -/
theorem stdAddChar_eq_mul_of_coprime {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (h : c₁.Coprime c₂)
    (x : ZMod (c₁ * c₂)) :
    stdAddChar x =
      stdAddChar ((c₂ : ZMod c₁)⁻¹ * castHom (Nat.dvd_mul_right c₁ c₂) (ZMod c₁) x) *
        stdAddChar ((c₁ : ZMod c₂)⁻¹ * castHom (Nat.dvd_mul_left c₂ c₁) (ZMod c₂) x) := by
  set u := Nat.gcdA c₁ c₂
  set v := Nat.gcdB c₁ c₂
  have huv : (c₁ : ℤ) * u + c₂ * v = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Nat.cast_one]
  -- The two inverses are `v` modulo `c₁` and `u` modulo `c₂`.
  have hv : (c₂ : ZMod c₁)⁻¹ = v :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by simpa using congrArg (Int.cast : ℤ → ZMod c₁) huv)
  have hu : (c₁ : ZMod c₂)⁻¹ = u :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by simpa using congrArg (Int.cast : ℤ → ZMod c₂) huv)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [hv, hu]
  simp only [map_intCast, ← Int.cast_mul]
  exact stdAddChar_intCast_eq_mul_of_add_eq_one (by linear_combination huv) k

/-- **The Chinese remainder theorem for the standard character.** The standard character modulo
`c₁ c₂`, composed with the inverse of `ZMod.chineseRemainder`, is the character
`(x₁, x₂) ↦ e(c₂' x₁ / c₁) e(c₁' x₂ / c₂)` of `ZMod c₁ × ZMod c₂`: the image under
`AddChar.coprodEquiv` of the standard characters shifted by `c₂' = c₂⁻¹` modulo `c₁` and by
`c₁' = c₁⁻¹` modulo `c₂`. -/
theorem stdAddChar_compAddMonoidHom_chineseRemainder_symm {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂]
    (h : c₁.Coprime c₂) :
    stdAddChar.compAddMonoidHom (chineseRemainder h).symm.toAddEquiv.toAddMonoidHom =
      AddChar.coprodEquiv
        (stdAddChar.mulShift (c₂ : ZMod c₁)⁻¹, stdAddChar.mulShift (c₁ : ZMod c₂)⁻¹) := by
  ext x
  obtain ⟨y, rfl⟩ := (chineseRemainder h).surjective x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  simp [stdAddChar_eq_mul_of_coprime h, map_intCast]

/-- **The standard character along the prime factorization of the modulus.** For `c ≠ 0`, write
`q_p = p ^ v_p(c)` for the prime-power parts of `c` and `r_p = c / q_p` for their cofactors. Then
`e(x / c) = ∏_p e(r_p' x_p / q_p)`, where `e(t) = exp (2πi t)`, `x_p` is the reduction of `x` modulo
`q_p` and `r_p' = r_p⁻¹` modulo `q_p`. This is `ZMod.stdAddChar_eq_mul_of_coprime` for all the
prime-power factors of `c` at once. -/
theorem stdAddChar_eq_prod_primeFactors {c : ℕ} [NeZero c] (x : ZMod c) :
    stdAddChar x = ∏ p ∈ c.primeFactors,
      stdAddChar (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
        castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) x) := by
  have hc : c ≠ 0 := NeZero.ne c
  have hmul (p : ℕ) : ordProj[p] c * ordCompl[p] c = c := Nat.ordProj_mul_ordCompl_eq_self c p
  -- Each factor is the standard character modulo `c` at `x` times the lift `r_p (r_p' mod q_p)`.
  have hterm (p : ℕ) :
      stdAddChar (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
        castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) x) =
      stdAddChar (x * mulCastHom _ (hmul p) ((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹) := by
    rw [mul_comm, stdAddChar_castHom_mul]
  simp_rw [hterm, ← AddChar.map_sum_eq_prod, ← mul_sum]
  -- The lifts sum to `1`: modulo `q_ℓ`, the term at `ℓ` is `r_ℓ' r_ℓ = 1` and the others vanish.
  suffices hs : ∑ p ∈ c.primeFactors,
      mulCastHom _ (hmul p) ((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ = 1 by
    rw [hs, mul_one]
  refine (equivPi c hc).injective (funext fun ℓ ↦ ?_)
  have hℓ : (ℓ : ℕ).Prime := Nat.prime_of_mem_primeFactors ℓ.property
  rw [map_sum, Finset.sum_apply, map_one, Pi.one_apply, Finset.sum_eq_single (ℓ : ℕ)]
  · have hunit : IsUnit ((ordCompl[(ℓ : ℕ)] c : ℕ) : ZMod (ordProj[(ℓ : ℕ)] c)) :=
      (isUnit_iff_coprime _ _).2 ((Nat.coprime_ordCompl hℓ hc).pow_left _).symm
    rw [equivPi_apply, mulCastHom_apply, map_mul, map_natCast, castHom_apply,
      cast_cast_zmod_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) (Nat.ordProj_dvd c ℓ)),
      inv_mul_of_unit _ hunit]
  · -- `q_ℓ` divides the cofactor `r_p` for `p ≠ ℓ`.
    intro p hp hpℓ
    rw [equivPi_apply, mulCastHom_apply, map_mul, map_natCast, (natCast_eq_zero_iff _ _).2
      (TauCeti.Nat.ordProj_dvd_ordCompl_of_ne (Nat.prime_of_mem_primeFactors hp) (Ne.symm hpℓ)),
      mul_zero]
  · exact fun h ↦ absurd ℓ.property h

/-- The reciprocal chord bound in terms of the least nonnegative representatives of a
residue and its negative. -/
theorem two_div_norm_stdAddChar_sub_one_le (k : ZMod N) :
    2 / ‖ZMod.stdAddChar k - 1‖ ≤
      (N : ℝ) / 2 * ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹) := by
  by_cases hk : k = 0
  · simp [hk]
  have : NeZero k := ⟨hk⟩
  have hkpos : (0 : ℝ) < k.val := Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)
  have hnegpos : (0 : ℝ) < (-k).val := Nat.cast_pos.mpr (ZMod.val_pos.mpr (neg_ne_zero.mpr hk))
  have hm : (0 : ℝ) < min (k.val : ℝ) ((-k).val : ℝ) := lt_min hkpos hnegpos
  have hc := ZMod.le_norm_stdAddChar_sub_one k
  rw [ZMod.valMinAbs_natAbs_eq_min, ← ZMod.val_neg_of_ne_zero k, Nat.cast_min] at hc
  calc
    2 / ‖ZMod.stdAddChar k - 1‖ ≤
        2 / (4 * min (k.val : ℝ) ((-k).val : ℝ) / N) :=
      div_le_div_of_nonneg_left (by norm_num)
        (div_pos (mul_pos (by norm_num) hm) (Nat.cast_pos.mpr (NeZero.pos N))) hc
    _ = (N : ℝ) / 2 * (min (k.val : ℝ) ((-k).val : ℝ))⁻¹ := by
      field_simp
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total (k.val : ℝ) ((-k).val : ℝ) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)

/-- A geometric sum of standard additive-character values on an interval is bounded by
the reciprocal chord length of its nonzero frequency. -/
theorem norm_sum_range_stdAddChar_mul_add_le (a k : ZMod N) (H : ℕ)
    (hk : k ≠ 0) :
    ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ ≤
      2 / ‖stdAddChar k - 1‖ := by
  have hz : stdAddChar k ≠ 1 := by
    intro h
    apply hk
    apply injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using h
  have heq : ∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N))) =
      stdAddChar (k * a) * ∑ j ∈ range H, (stdAddChar k) ^ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [mul_add, AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, mul_comm] using
      (stdAddChar (N := N)).map_nsmul_eq_pow j k
  rw [heq, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
  exact TauCeti.norm_geom_sum_le (by simp [ZMod.stdAddChar_apply]) hz H

/-- The chord from `1` to the standard character at `k` has length `2 sin (π k / N)`, where `k`
is taken to be its least nonnegative representative. -/
theorem norm_stdAddChar_sub_one (k : ZMod N) :
    ‖stdAddChar k - 1‖ = 2 * Real.sin (π * k.val / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk : 2 * π * k.val / N ∈ Set.Icc 0 (2 * π) := by
    refine ⟨by positivity, (div_le_iff₀ hN).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast k.val_lt.le) Real.two_pi_pos.le
  have hchar : stdAddChar k = Complex.exp (↑(2 * π * k.val / N) * Complex.I) := by
    rw [stdAddChar_apply, toCircle_apply]
    push_cast
    ring_nf
  rw [hchar, TauCeti.norm_exp_ofReal_mul_I_sub_one_of_mem_Icc hk]
  ring_nf

/-- The squared distance from `1` to the value of the standard character at `k` is
`2 (1 - cos (2π k / N))`. -/
theorem norm_stdAddChar_sub_one_sq (k : ZMod N) :
    ‖stdAddChar k - 1‖ ^ 2 = 2 * (1 - Real.cos (2 * π * k.val / N)) := by
  have h : 2 * (π * k.val / N) = 2 * π * k.val / N := by ring
  rw [norm_stdAddChar_sub_one, mul_pow, Real.sin_sq_eq_half_sub, h]
  ring

/-- The distance of the values of the standard character at `j` and `k` is `2 sin (π (j - k) / N)`,
where `j - k` is taken to be its least nonnegative representative. -/
theorem dist_stdAddChar (j k : ZMod N) :
    dist (stdAddChar j) (stdAddChar k) = 2 * Real.sin (π * (j - k).val / N) := by
  rw [← norm_stdAddChar_sub_one, dist_eq_norm, AddChar.map_sub_eq_div, div_sub_one, norm_div,
    stdAddChar_apply k, Circle.norm_coe, div_one]
  exact Circle.coe_ne_zero _

/-- A geometric sum of `H` standard additive-character values at a nonzero frequency `k` has
norm at most `min (H, 1 / sin (π k / N))`, where `k` is taken to be its least nonnegative
representative. -/
theorem norm_sum_range_stdAddChar_mul_add_le_min (a k : ZMod N) (H : ℕ) (hk : k ≠ 0) :
    ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ ≤
      min (H : ℝ) (Real.sin (π * k.val / N))⁻¹ := by
  refine le_min ((norm_sum_le _ _).trans_eq ?_) ?_
  · simp [stdAddChar_apply]
  · rw [← div_mul_cancel_left₀ two_ne_zero, ← norm_stdAddChar_sub_one]
    exact norm_sum_range_stdAddChar_mul_add_le a k H hk

/-- Summing the norms of interval sums of the standard additive character over nonzero
frequencies `k` gives at most `∑_{b=1}^{N-1} min (H, 1 / sin (π b / N))`. -/
theorem sum_norm_sum_range_stdAddChar_mul_add_le_sum_min (a : ZMod N) (H : ℕ) :
    ∑ k ∈ univ.erase (0 : ZMod N),
        ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ ≤
      ∑ b ∈ Ico 1 N, min (H : ℝ) (Real.sin (π * b / N))⁻¹ := by
  let g (b : ℕ) : ℝ := min (H : ℝ) (Real.sin (π * b / N))⁻¹
  have hg : g 0 = 0 := by simp [g]
  calc
    _ ≤ ∑ k ∈ univ.erase (0 : ZMod N), g k.val :=
      sum_le_sum fun k hk ↦ norm_sum_range_stdAddChar_mul_add_le_min a k H (mem_erase.mp hk).1
    _ = ∑ k : ZMod N, g k.val := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod N)), val_zero, hg, add_zero]
    _ = ∑ b ∈ range N, g b := sum_val_eq_sum_range g
    _ = _ := by rw [sum_range_eq_add_Ico _ (NeZero.pos N), hg, zero_add]

/-- The sum `σ = ∑_{k < m} e(k / (d m))` of the first `m` powers of `e(1 / (d m))` satisfies
`‖σ‖ · 2 sin (π / (d m)) = 2 sin (π / d)`. So `‖σ‖ = sin (π / d) / sin (π / (d m))` when
`d m ≥ 2`; for `d = m = 1` that ratio is `0 / 0`, while `σ = 1`. -/
theorem norm_sum_stdAddChar_mul_two_mul_sin {d m : ℕ} [NeZero d] [NeZero m] :
    ‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖ * (2 * Real.sin (π / (d * m))) =
      2 * Real.sin (π / d) := by
  have hd₀ : (d : ℂ) ≠ 0 := NeZero.ne _
  have hm₀ : (m : ℂ) ≠ 0 := NeZero.ne _
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  -- the chord from `1` to `exp (2ix)` has length `2 sin x` for `0 ≤ x ≤ π`
  have hchord {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ π) :
      ‖Complex.exp (↑(2 * x) * Complex.I) - 1‖ = 2 * Real.sin x := by
    rw [TauCeti.norm_exp_ofReal_mul_I_sub_one_of_mem_Icc ⟨by positivity, by linarith⟩,
      mul_div_cancel_left₀ _ two_ne_zero]
  set ζ : ℂ := Complex.exp (↑(2 * (π / (d * m))) * Complex.I) with hζ
  have hk (k : ℕ) : stdAddChar ((k : ℕ) : ZMod (d * m)) = ζ ^ k := by
    rw [stdAddChar_apply, toCircle_natCast, hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hζm : ζ ^ m = Complex.exp (↑(2 * (π / d)) * Complex.I) := by
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h₁ : ‖ζ ^ m - 1‖ = 2 * Real.sin (π / d) := by
    rw [hζm]
    exact hchord (by positivity) (div_le_self Real.pi_pos.le hd)
  have h₂ : ‖ζ - 1‖ = 2 * Real.sin (π / (d * m)) :=
    hchord (by positivity) (div_le_self Real.pi_pos.le (by nlinarith))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ stdAddChar ((k : ℕ) : ZMod (d * m))) m]
  simp_rw [hk]
  rw [← h₁, ← h₂, ← norm_mul, geom_sum_mul]

/-- Summing the norms of interval sums of the standard additive character over nonzero
frequencies is bounded by the modulus times the harmonic number `H_{N-1}`. -/
theorem sum_norm_sum_range_stdAddChar_mul_add_le_harmonic (a : ZMod N) (H : ℕ) :
    ∑ k ∈ univ.erase (0 : ZMod N),
        ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ ≤
      N * (harmonic (N - 1) : ℝ) := by
  have hneg : ∑ k ∈ univ.erase (0 : ZMod N), ((-k).val : ℝ)⁻¹ =
      ∑ k ∈ univ.erase (0 : ZMod N), (k.val : ℝ)⁻¹ := by
    apply sum_equiv (Equiv.neg (ZMod N))
    · intro k
      simp only [mem_erase, mem_univ, and_true, Equiv.neg_apply, neg_ne_zero]
    · intro k _
      rfl
  calc
    _ ≤ ∑ k ∈ univ.erase (0 : ZMod N),
        (N : ℝ) / 2 * ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹) := by
      apply sum_le_sum
      intro k hk
      exact (norm_sum_range_stdAddChar_mul_add_le a k H (mem_erase.mp hk).1).trans
        (two_div_norm_stdAddChar_sub_one_le k)
    _ = (N : ℝ) * ∑ k ∈ univ.erase (0 : ZMod N), (k.val : ℝ)⁻¹ := by
      rw [← mul_sum, sum_add_distrib, hneg]
      ring
    _ = _ := by rw [sum_erase _ (by simp), sum_inv_val_eq_harmonic]

/-- Summing the norms of interval sums of the standard additive character over nonzero
frequencies is bounded by the modulus times one plus its logarithm. -/
theorem sum_norm_sum_range_stdAddChar_mul_add_le (a : ZMod N) (H : ℕ) :
    ∑ k ∈ univ.erase (0 : ZMod N),
        ‖∑ j ∈ range H, stdAddChar (k * (a + (j : ZMod N)))‖ ≤
      N * (1 + Real.log N) := by
  refine (sum_norm_sum_range_stdAddChar_mul_add_le_harmonic a H).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  rw [← sum_inv_val_eq_harmonic (n := N),
    ← sum_erase (f := fun k : ZMod N ↦ (k.val : ℝ)⁻¹) (a := 0) _ (by simp)]
  exact sum_inv_val_le_one_add_log

end ZMod
