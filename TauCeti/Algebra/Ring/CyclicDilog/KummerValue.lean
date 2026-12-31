/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Reduction
public import TauCeti.Algebra.Ring.CyclicDilog.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Kummer values of the cyclic dilogarithm

Let `ζ` be a primitive `n`-th root of unity in a field `E`. For `x ∈ E` with `X = x ^ n ≠ 1`, the
Kummer value at `x` is the class `P_ζ(x)` of `D_ζ(x) / D_ζ(1)` in the group `Eˣ ⧸ (Eˣ) ^ n` of
`n`-th power classes, where `D_ζ` is the cyclic dilogarithm `TauCeti.cyclicDilog`. The finite
regulator of Calegari–Garoufalidis–Zagier is built from these classes, taken in fields containing
`n`-th roots of `X` and of `1 - X`.

The class depends on `x` only through `X` once `E` also contains an `n`-th root of `1 - X`: by
quasi-periodicity, replacing `x` by `ζ ^ s * x` multiplies `P_ζ(x)` by the class of
`(1 - X) ^ (-s)`. For inversion `X ↦ X⁻¹`, the product `P_ζ(x) * P_ζ(x⁻¹)` is the class of
`x ^ (-n (n - 1) / 2)`, so it is trivial for odd `n` and has trivial square for every `n`.
Replacing `ζ` by `ζ ^ a` raises the value to the power `b` inverse to `a` modulo `n`.
Consequently, when `1 - X` is an `n`-th power, a field endomorphism fixing `ζ` and `X` fixes
`P_ζ(x)`, while one fixing `X` and sending `ζ` to `ζ ^ a` acts on it as the power `b`: through the
inverse of the cyclotomic character.

Where `D_ζ(x) / D_ζ(1)` vanishes the Kummer value is `1`. For primitive `ζ` this happens exactly
when `X = 1` and `x ≠ 1`; at `x = 1` the quotient is `1`. So the value is `1` whenever `X = 1`, in
agreement with the convention `P(1) = 1`. At `x = 0` the value is the class of `D_ζ(1)⁻¹`.

## Main definitions

* `TauCeti.kummerValue n ζ x`: the class of `D_ζ(x) / D_ζ(1)` in `Eˣ ⧸ (Eˣ) ^ n`, and `1` where
  this quotient vanishes.
* `TauCeti.kummerValueOfPow n ζ X`: for `X` in a commutative semiring `F` with an algebra structure
  `F → E`, for instance a subfield of `E`, the Kummer value at an `n`-th root of `X` in `E`, and `1`
  if there is no such root.

## Main results

* `TauCeti.kummerValue_eq_powerClassHom`, `TauCeti.kummerValue_eq_powerClassHom_mk0`: the Kummer
  value is the class of any unit equal to `D_ζ(x) / D_ζ(1)`.
* `TauCeti.kummerValue_eq_one_of_pow_eq_one`,
  `TauCeti.kummerValue_eq_one_of_not_isPrimitiveRoot`: the Kummer value is `1` where
  `x ^ n = 1`, and everywhere when `ζ` is an `n`-th root of unity that is not primitive.
* `TauCeti.kummerValue_zero_pow_three`: for odd `n`, the value at `0` is killed by three.
* `TauCeti.powerClassMap_kummerValue`: field homomorphisms carry Kummer values to Kummer values.
* `TauCeti.kummerValue_pow_mul`, `TauCeti.kummerValue_eq_of_pow_eq`: changing the `n`-th root
  `x` of `X`, and independence of that root when `1 - X` is an `n`-th power.
* `TauCeti.kummerValue_mul_kummerValue_inv`, `TauCeti.kummerValue_mul_kummerValue_inv_sq`,
  `TauCeti.kummerValue_mul_kummerValue_inv_of_odd`: the inversion law.
* `TauCeti.kummerValue_pow_eq_pow_of_mul_modEq_one`: replacing `ζ` by `ζ ^ a` raises the value to
  the inverse of `a` modulo `n`.
* `TauCeti.powerClassMap_kummerValue_eq_self`, `TauCeti.powerClassMap_kummerValue_eq_pow`: the
  action of field endomorphisms fixing `ζ` and `X`, and of those fixing `X` but moving `ζ`.
* `TauCeti.powerClassReduce_kummerValue`, `TauCeti.powerClassReduce_kummerValueOfPow`: for `m ∣ n`
  and a primitive `n`-th root of unity `ζ`, the value of order `n` at `(ζ, x)` reduces modulo `m`-th
  powers to the value of order `m` at `(ζ ^ (n / m), x ^ (n / m))`; so the values of `X` at `ζ` and
  at `ζ ^ (n / m)` correspond if `X` and `1 - X` have `n`-th roots in `E`.
* `TauCeti.kummerValueOfPow_eq_kummerValue`: the Kummer value of `X ∈ F` is the Kummer value at
  every `n`-th root of `X`, if `1 - X` has an `n`-th root in `E`.
* `TauCeti.kummerValueOfPow_mul_kummerValueOfPow_inv_sq`,
  `TauCeti.kummerValueOfPow_mul_kummerValueOfPow_inv_of_odd`: its inversion law, up to squares at
  every order and exactly at odd orders.
* `TauCeti.powerClassMap_kummerValueOfPow`,
  `TauCeti.kummerValueOfPow_pow_eq_pow_of_mul_modEq_one`: its naturality in `F` and `E`, and the
  effect of changing `ζ`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, §2.2,
  and Lemma 2.7 for the reduction of the order.
-/

public section

namespace TauCeti

open Finset

variable {E : Type*} [Field E] {n : ℕ} {ζ x : E}

open scoped Classical in
/-- The **Kummer value** `P_ζ(x)`: the class of `D_ζ(x) / D_ζ(1)` in the group `Eˣ ⧸ (Eˣ) ^ n` of
`n`-th power classes, where `D_ζ` is `TauCeti.cyclicDilog`. Where the quotient vanishes the value
is `1`; for a primitive `n`-th root of unity `ζ` this happens when `x ^ n = 1` and `x ≠ 1`. -/
noncomputable def kummerValue (n : ℕ) (ζ x : E) : powerClassQuotient Eˣ n :=
  if h : cyclicDilog n ζ x / cyclicDilog n ζ 1 = 0 then 1 else powerClassHom Eˣ n (Units.mk0 _ h)

/-- The Kummer value is the class of any unit equal to `D_ζ(x) / D_ζ(1)`. -/
theorem kummerValue_eq_powerClassHom (u : Eˣ)
    (hu : (u : E) = cyclicDilog n ζ x / cyclicDilog n ζ 1) :
    kummerValue n ζ x = powerClassHom Eˣ n u := by
  have h : cyclicDilog n ζ x / cyclicDilog n ζ 1 ≠ 0 := hu ▸ u.ne_zero
  rw [kummerValue, dite_eq_right_of_eq_false (eq_false h)]
  exact congrArg _ (Units.ext hu.symm)

/-- Where `D_ζ(x)` and `D_ζ(1)` are both nonzero, the Kummer value is the class of the unit
`D_ζ(x) / D_ζ(1)`. -/
theorem kummerValue_eq_powerClassHom_mk0 (hx : cyclicDilog n ζ x ≠ 0)
    (h1 : cyclicDilog n ζ 1 ≠ 0) :
    kummerValue n ζ x = powerClassHom Eˣ n (Units.mk0 _ (div_ne_zero hx h1)) :=
  kummerValue_eq_powerClassHom _ rfl

/-- Where `D_ζ(x) / D_ζ(1)` vanishes, the Kummer value is `1`. -/
theorem kummerValue_eq_one_of_div_eq_zero (h : cyclicDilog n ζ x / cyclicDilog n ζ 1 = 0) :
    kummerValue n ζ x = 1 := by
  rw [kummerValue, dite_eq_left_of_eq_true (eq_true h)]

/-- The Kummer value at one is `1`. -/
@[simp]
theorem kummerValue_one : kummerValue n ζ 1 = 1 := by
  by_cases h : cyclicDilog n ζ 1 = 0
  · exact kummerValue_eq_one_of_div_eq_zero (by rw [h, div_zero])
  · rw [kummerValue_eq_powerClassHom 1 (by rw [Units.val_one, div_self h]), map_one]

/-- The Kummer value at zero is the class of `D_ζ(1)⁻¹`, for any unit `u` equal to `D_ζ(1)`. -/
theorem kummerValue_zero (u : Eˣ) (hu : (u : E) = cyclicDilog n ζ 1) :
    kummerValue n ζ 0 = (powerClassHom Eˣ n u)⁻¹ := by
  rw [← map_inv, kummerValue_eq_powerClassHom u⁻¹]
  simp [hu, cyclicDilog_eq_prod]

/-- For an `n`-th root of unity `ζ` and odd `n`, the Kummer value at zero is killed by three. For
primitive `ζ` this value is the class of `D_ζ(1)⁻¹`, by `TauCeti.kummerValue_zero`. -/
theorem kummerValue_zero_pow_three (hζ : ζ ^ n = 1) (hn : Odd n) : kummerValue n ζ 0 ^ 3 = 1 := by
  by_cases h : cyclicDilog n ζ 1 = 0
  · rw [kummerValue_eq_one_of_div_eq_zero (by rw [h, div_zero]), one_pow]
  rw [kummerValue_zero (Units.mk0 _ h) rfl, inv_pow, inv_eq_one, ← map_pow,
    Units.powerClassHom_eq_one_iff_exists_pow, Units.val_pow_eq_pow_val, Units.val_mk0]
  by_cases h3 : 3 ∣ n
  · obtain ⟨c, hc⟩ := exists_cyclicDilog_one_eq_pow_mul_pow hζ hn h3
    refine ⟨c ^ 3, ?_⟩
    rw [hc, mul_pow, ← pow_mul ζ, Nat.div_mul_cancel h3, hζ, one_mul, pow_right_comm]
  · obtain ⟨c, hc⟩ := exists_cyclicDilog_one_eq_pow hζ hn h3
    exact ⟨c ^ 3, by rw [hc, pow_right_comm]⟩

/-- If `ζ ^ n = 1` but `ζ` is not a primitive `n`-th root of unity, every Kummer value is `1`. -/
theorem kummerValue_eq_one_of_not_isPrimitiveRoot (hζ : ζ ^ n = 1) (h : ¬IsPrimitiveRoot ζ n) :
    kummerValue n ζ x = 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [kummerValue_eq_powerClassHom 1 (by simp), map_one]
  exact kummerValue_eq_one_of_div_eq_zero (by rw [cyclicDilog_one_eq_zero hζ hn h, div_zero])

/-- At an `n`-th root of unity `ζ`, the Kummer value is `1` where `x ^ n = 1`. -/
theorem kummerValue_eq_one_of_pow_eq_one (hζ : ζ ^ n = 1) (hx : x ^ n = 1) :
    kummerValue n ζ x = 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [kummerValue_eq_powerClassHom 1 (by simp), map_one]
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · exact kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, rfl⟩ := hp.eq_pow_of_pow_eq_one hx
  rcases i.eq_zero_or_pos with rfl | hi0
  · rw [pow_zero, kummerValue_one]
  refine kummerValue_eq_one_of_div_eq_zero ?_
  rw [cyclicDilog_eq_prod, prod_eq_zero (i := n - i) (mem_range.mpr (by omega)), zero_div]
  rw [← pow_add, Nat.sub_add_cancel hi.le, hζ, sub_self, zero_pow (by omega)]

/-- **Naturality of Kummer values.** A field homomorphism `f : E →+* F` carries the Kummer value
`P_ζ(x)` to `P_{f ζ}(f x)`. -/
@[simp]
theorem powerClassMap_kummerValue {F : Type*} [Field F] (f : E →+* F) :
    powerClassMap n (Units.map (f : E →* F)) (kummerValue n ζ x) =
      kummerValue n (f ζ) (f x) := by
  have hf : f (cyclicDilog n ζ x / cyclicDilog n ζ 1) =
      cyclicDilog n (f ζ) (f x) / cyclicDilog n (f ζ) 1 := by
    rw [map_div₀, map_cyclicDilog, map_cyclicDilog, map_one]
  by_cases h : cyclicDilog n ζ x / cyclicDilog n ζ 1 = 0
  · rw [kummerValue_eq_one_of_div_eq_zero h, map_one,
      kummerValue_eq_one_of_div_eq_zero (by rw [← hf, h, map_zero])]
  · rw [kummerValue_eq_powerClassHom (Units.mk0 _ h) rfl, powerClassHom_apply, powerClassMap_mk,
      kummerValue_eq_powerClassHom (Units.map (f : E →* F) (Units.mk0 _ h))
        (by rw [Units.coe_map, Units.val_mk0]; exact hf),
      powerClassHom_apply]

/-- **Changing the `n`-th root.** For a primitive `n`-th root of unity `ζ` and a unit `w` equal to
`1 - x ^ n`, replacing `x` by `ζ ^ s * x` multiplies the Kummer value by the class of `w ^ (-s)`. -/
theorem kummerValue_pow_mul (hζ : IsPrimitiveRoot ζ n) (w : Eˣ) (hw : (w : E) = 1 - x ^ n)
    (s : ℕ) :
    kummerValue n ζ (ζ ^ s * x) = kummerValue n ζ x * (powerClassHom Eˣ n w ^ s)⁻¹ := by
  have hX : x ^ n ≠ 1 := fun h ↦ w.ne_zero (by rw [hw, h, sub_self])
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hX (by rw [h, pow_zero])
  have hD1 := cyclicDilog_one_ne_zero hζ
  have hDx := cyclicDilog_ne_zero hζ.pow_eq_one hX
  have hDsx : cyclicDilog n ζ (ζ ^ s * x) ≠ 0 := by
    refine cyclicDilog_ne_zero hζ.pow_eq_one ?_
    rwa [mul_pow, ← pow_mul, mul_comm s n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hq := cyclicDilog_quasiPeriodicity hζ hn s x
  rw [kummerValue_eq_powerClassHom_mk0 hDsx hD1, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    eq_mul_inv_iff_mul_eq, ← map_pow, ← map_mul]
  refine (Units.powerClassHom_eq_of_mul_pow_eq one_ne_zero
    (c := ∏ k ∈ range s, (1 - ζ ^ k * x)) ?_).symm
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hw]
  linear_combination -(cyclicDilog n ζ 1)⁻¹ * hq

/-- **Independence of the `n`-th root.** For an `n`-th root of unity `ζ`, if `1 - X` is an `n`-th
power then any two `n`-th roots `x`, `y` of `X` have the same Kummer value. -/
theorem kummerValue_eq_of_pow_eq (hζ : ζ ^ n = 1) {y : E} (hxy : y ^ n = x ^ n) (w : E)
    (hw : w ^ n = 1 - x ^ n) : kummerValue n ζ y = kummerValue n ζ x := by
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · rw [kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp,
      kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp]
  have hn : n ≠ 0 := fun h ↦ by simp [h] at hw
  have : NeZero n := ⟨hn⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · -- Here `X = 1`, so both values are `1`.
    have hx : x ^ n = 1 := (sub_eq_zero.mp (by rw [← hw, zero_pow hn])).symm
    rw [kummerValue_eq_one_of_pow_eq_one hζ hx, kummerValue_eq_one_of_pow_eq_one hζ (hxy.trans hx)]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [(pow_eq_zero_iff hn).mp (show y ^ n = 0 by rw [hxy, zero_pow hn])]
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one (ξ := y / x)
    (by rw [div_pow, hxy, div_self (pow_ne_zero _ hx0)])
  rw [eq_div_iff hx0] at hi
  rw [← hi, kummerValue_pow_mul hp (Units.mk0 w hw0 ^ n)
      (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hw]),
    map_pow, powerClassQuotient_pow_eq_one, one_pow, inv_one, mul_one]

/-- **The inversion law of Kummer values.** For a primitive `n`-th root of unity `ζ` and a unit `x`
with `x ^ n ≠ 1`, `P_ζ(x) * P_ζ(x⁻¹)` is the class of `x ^ (-n (n - 1) / 2)`. -/
theorem kummerValue_mul_kummerValue_inv (hζ : IsPrimitiveRoot ζ n) (x : Eˣ)
    (hx : (x : E) ^ n ≠ 1) :
    kummerValue n ζ x * kummerValue n ζ ↑x⁻¹ = (powerClassHom Eˣ n x ^ (n * (n - 1) / 2))⁻¹ := by
  have hn : n ≠ 0 := fun h ↦ hx (by rw [h, pow_zero])
  have h1 := cyclicDilog_mul_cyclicDilog_inv hζ.pow_eq_one x.ne_zero
  have h2 := cyclicDilog_mul_cyclicDilog_inv hζ.pow_eq_one (one_ne_zero (α := E))
  rw [one_pow, one_mul, inv_one] at h2
  have hD1 := cyclicDilog_one_ne_zero hζ
  have hDx := cyclicDilog_ne_zero hζ.pow_eq_one hx
  have hDx' : cyclicDilog n ζ (x : E)⁻¹ ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [inv_pow, inv_ne_one])
  -- This product is nonzero because the left side of `h2` is.
  have hc1 : ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * 1) ≠ 0 :=
    ne_zero_pow hn (right_ne_zero_of_mul (h2 ▸ mul_ne_zero hD1 hD1))
  have hxT : (x : E) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ x.ne_zero
  rw [Units.val_inv_eq_inv_val, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    kummerValue_eq_powerClassHom_mk0 hDx' hD1, ← map_mul, ← map_pow, ← map_inv]
  refine (Units.powerClassHom_eq_of_mul_pow_eq one_ne_zero
    (c := (∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * (x : E))) /
      ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * 1)) ?_).symm
  simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    div_pow]
  generalize cyclicDilog n ζ x = A, cyclicDilog n ζ (x : E)⁻¹ = B, cyclicDilog n ζ 1 = C,
    ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * (x : E)) = P,
    ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * 1) = Q, (x : E) ^ (n * (n - 1) / 2) = Y at *
  field_simp
  linear_combination P ^ n * h2 - Q ^ n * h1

/-- Where `x ^ n = 1`, both factors of the inversion law are `1`. -/
private theorem kummerValue_mul_kummerValue_inv_of_pow_eq_one (hζ : ζ ^ n = 1) (x : Eˣ)
    (hx : (x : E) ^ n = 1) : kummerValue n ζ x * kummerValue n ζ ↑x⁻¹ = 1 := by
  rw [kummerValue_eq_one_of_pow_eq_one hζ hx, kummerValue_eq_one_of_pow_eq_one hζ
    (by rw [Units.val_inv_eq_inv_val, inv_pow, hx, inv_one]), mul_one]

/-- **The inversion law at odd orders.** For an `n`-th root of unity `ζ` with `n` odd and a unit
`x`, `P_ζ(x) * P_ζ(x⁻¹) = 1`. -/
theorem kummerValue_mul_kummerValue_inv_of_odd (hζ : ζ ^ n = 1) (hn : Odd n) (x : Eˣ) :
    kummerValue n ζ x * kummerValue n ζ ↑x⁻¹ = 1 := by
  by_cases hx : (x : E) ^ n = 1
  · exact kummerValue_mul_kummerValue_inv_of_pow_eq_one hζ x hx
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · rw [kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp,
      kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp, mul_one]
  obtain ⟨m, rfl⟩ := hn
  have hT : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
    rw [Nat.add_sub_cancel, Nat.div_eq_iff_eq_mul_left two_pos ⟨(2 * m + 1) * m, by ring⟩]
    ring
  rw [kummerValue_mul_kummerValue_inv hp x hx, hT, pow_mul, powerClassQuotient_pow_eq_one,
    one_pow, inv_one]

/-- **The inversion law up to squares.** For an `n`-th root of unity `ζ` and a unit `x`, the
square of `P_ζ(x) * P_ζ(x⁻¹)` is `1`. -/
theorem kummerValue_mul_kummerValue_inv_sq (hζ : ζ ^ n = 1) (x : Eˣ) :
    (kummerValue n ζ x * kummerValue n ζ ↑x⁻¹) ^ 2 = 1 := by
  by_cases hx : (x : E) ^ n = 1
  · rw [kummerValue_mul_kummerValue_inv_of_pow_eq_one hζ x hx, one_pow]
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · rw [kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp,
      kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp, mul_one, one_pow]
  rw [kummerValue_mul_kummerValue_inv hp x hx, inv_pow, ← pow_mul,
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd, pow_mul, powerClassQuotient_pow_eq_one,
    one_pow, inv_one]

/-- **Changing the root of unity.** For an `n`-th root of unity `ζ` and `a * b ≡ 1 [MOD n]`, the
Kummer value at `ζ ^ a` is the `b`-th power of the Kummer value at `ζ`. -/
theorem kummerValue_pow_eq_pow_of_mul_modEq_one (hζ : ζ ^ n = 1) {a b : ℕ}
    (hab : a * b ≡ 1 [MOD n]) (x : E) :
    kummerValue n (ζ ^ a) x = kummerValue n ζ x ^ b := by
  have hζn : (ζ ^ a) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · -- `ζ = (ζ ^ a) ^ b`, so `ζ ^ a` is not primitive either.
    have hpa : ¬IsPrimitiveRoot (ζ ^ a) n := fun hpa ↦ hp <| by
      have h := hpa.pow_of_coprime b (Nat.coprime_of_mul_modEq_one a (by rwa [mul_comm]))
      rwa [← pow_mul, pow_eq_pow_mod _ hζ, hab, ← pow_eq_pow_mod _ hζ, pow_one] at h
    rw [kummerValue_eq_one_of_not_isPrimitiveRoot hζn hpa,
      kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp, one_pow]
  have hζa := hp.pow_of_coprime a (Nat.coprime_of_mul_modEq_one b hab)
  by_cases hx : x ^ n = 1
  · rw [kummerValue_eq_one_of_pow_eq_one hζn hx, kummerValue_eq_one_of_pow_eq_one hζ hx, one_pow]
  obtain ⟨v, hv⟩ := exists_cyclicDilog_pow_eq_mul_pow hζ hab x
  obtain ⟨v', hv'⟩ := exists_cyclicDilog_pow_eq_mul_pow hζ hab 1
  have hD1 := cyclicDilog_one_ne_zero hp
  have hDx := cyclicDilog_ne_zero hζ hx
  have hD1a := cyclicDilog_one_ne_zero hζa
  have hDxa := cyclicDilog_ne_zero hζa.pow_eq_one hx
  rw [kummerValue_eq_powerClassHom_mk0 hDxa hD1a, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    ← map_pow]
  refine Units.powerClassHom_eq_of_mul_pow_eq one_ne_zero (c := v / v') ?_
  simp only [Units.val_mk0, Units.val_pow_eq_pow_val, div_pow, hv, hv']
  rw [one_pow, mul_one, div_mul_div_comm]

/-- **Reducing the order of Kummer values.** For `m ∣ n` and a primitive `n`-th root of unity `ζ`,
the Kummer value of order `n` at `(ζ, x)` reduces modulo `m`-th powers to the Kummer value of order
`m` at `(ζ ^ (n / m), x ^ (n / m))`. -/
theorem powerClassReduce_kummerValue {m : ℕ} (h : m ∣ n) (hζ : IsPrimitiveRoot ζ n) (x : E) :
    powerClassReduce h (kummerValue n ζ x) = kummerValue m (ζ ^ (n / m)) (x ^ (n / m)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [kummerValue_eq_powerClassHom 1 (by simp), map_one, map_one, Nat.zero_div, pow_zero,
      pow_zero, kummerValue_one]
  have hζm : IsPrimitiveRoot (ζ ^ (n / m)) m := hζ.pow hn (Nat.div_mul_cancel h).symm
  have hroot (y : E) : (y ^ (n / m)) ^ m = y ^ n := by rw [← pow_mul, Nat.div_mul_cancel h]
  by_cases hx : x ^ n = 1
  · rw [kummerValue_eq_one_of_pow_eq_one hζ.pow_eq_one hx, map_one,
      kummerValue_eq_one_of_pow_eq_one hζm.pow_eq_one ((hroot x).trans hx)]
  have hD (y : E) : ∃ v : E,
      cyclicDilog n ζ y = cyclicDilog m (ζ ^ (n / m)) (y ^ (n / m)) * v ^ m := by
    obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_mul_pos_right hn)]
    exact exists_cyclicDilog_mul_eq_mul_pow (Nat.pos_of_mul_pos_left hn) (hζ.pow hn rfl) y
  obtain ⟨v, hv⟩ := hD x
  obtain ⟨w, hw⟩ := hD 1
  have hDx := cyclicDilog_ne_zero hζm.pow_eq_one (by rwa [hroot x])
  rw [kummerValue_eq_powerClassHom_mk0 (cyclicDilog_ne_zero hζ.pow_eq_one hx)
    (cyclicDilog_one_ne_zero hζ), kummerValue_eq_powerClassHom_mk0 hDx
    (cyclicDilog_one_ne_zero hζm), ← MonoidHom.comp_apply, powerClassReduce_comp_powerClassHom]
  refine (Units.powerClassHom_eq_of_mul_pow_eq one_ne_zero (c := v / w) ?_).symm
  rw [Units.val_mk0, Units.val_mk0, hv, hw, one_pow, one_pow, mul_one, div_pow, div_mul_div_comm]

/-- **The Kummer action fixes Kummer values.** For an `n`-th root of unity `ζ`, if `1 - X` is an
`n`-th power, then a field endomorphism fixing `ζ` and `X = x ^ n` fixes `P_ζ(x)`. -/
theorem powerClassMap_kummerValue_eq_self (hζ : ζ ^ n = 1) {σ : E →+* E}
    (hσζ : σ ζ = ζ) (hσx : σ x ^ n = x ^ n) (w : E) (hw : w ^ n = 1 - x ^ n) :
    powerClassMap n (Units.map (σ : E →* E)) (kummerValue n ζ x) = kummerValue n ζ x := by
  rw [powerClassMap_kummerValue, hσζ, kummerValue_eq_of_pow_eq hζ hσx w hw]

/-- **The inverse cyclotomic character.** For an `n`-th root of unity `ζ`, if `1 - X` is an `n`-th
power, then a field endomorphism fixing `X = x ^ n` and sending `ζ` to `ζ ^ a` acts on `P_ζ(x)` as
the power `b` inverse to `a` modulo `n`. -/
theorem powerClassMap_kummerValue_eq_pow (hζ : ζ ^ n = 1) {σ : E →+* E} {a b : ℕ}
    (hσζ : σ ζ = ζ ^ a) (hσx : σ x ^ n = x ^ n) (hab : a * b ≡ 1 [MOD n]) (w : E)
    (hw : w ^ n = 1 - x ^ n) :
    powerClassMap n (Units.map (σ : E →* E)) (kummerValue n ζ x) = kummerValue n ζ x ^ b := by
  have hζa : (ζ ^ a) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  rw [powerClassMap_kummerValue, hσζ, kummerValue_eq_of_pow_eq hζa hσx w hw,
    kummerValue_pow_eq_pow_of_mul_modEq_one hζ hab]

/-! ### Kummer values of elements of a base ring -/

section BaseRing

section Semiring

variable {F : Type*} [CommSemiring F] [Algebra F E]

open scoped Classical in
/-- The *Kummer value* `P_ζ(X)` of an element `X` of `F`: the value of `TauCeti.kummerValue` at an
`n`-th root of the image of `X` in the field `E`, and `1` if there is no such root. If `F` is a
ring, `ζ ^ n = 1` and `1 - X` has an `n`-th root in `E` as well, it does not depend on the choice of
the root of `X` (`TauCeti.kummerValueOfPow_eq_kummerValue`). -/
noncomputable def kummerValueOfPow (n : ℕ) (ζ : E) (X : F) : powerClassQuotient Eˣ n :=
  if h : ∃ x : E, x ^ n = algebraMap F E X then kummerValue n ζ h.choose else 1

/-- If `X` has an `n`-th root in `E`, its Kummer value is the value of `TauCeti.kummerValue` at the
chosen root. No root of `1 - X` is needed here; with one, `TauCeti.kummerValueOfPow_eq_kummerValue`
allows any root of `X`. -/
theorem kummerValueOfPow_eq_kummerValue_choose {X : F} (h : ∃ x : E, x ^ n = algebraMap F E X) :
    kummerValueOfPow n ζ X = kummerValue n ζ h.choose := by
  rw [kummerValueOfPow, dite_eq_left_of_eq_true (eq_true h)]

/-- The Kummer value of an element with no `n`-th root in `E` is `1`, by convention. -/
theorem kummerValueOfPow_eq_one_of_not_exists {X : F} (h : ¬∃ x : E, x ^ n = algebraMap F E X) :
    kummerValueOfPow n ζ X = 1 := by
  rw [kummerValueOfPow, dite_eq_right_of_eq_false (eq_false h)]

/-- The Kummer value of `0` is the value of `TauCeti.kummerValue` at `0`. For primitive `ζ` this is
the class of `D_ζ(1)⁻¹`, by `TauCeti.kummerValue_zero`. -/
@[simp]
theorem kummerValueOfPow_zero : kummerValueOfPow n ζ (0 : F) = kummerValue n ζ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `0` has no zeroth root, and `D_ζ` is `1` at order zero, so both sides are `1`.
    simp [kummerValueOfPow, kummerValue_eq_powerClassHom (n := 0) (ζ := ζ) (x := 0) 1 (by simp)]
  have h : ∃ x : E, x ^ n = algebraMap F E 0 := ⟨0, by rw [map_zero, zero_pow hn]⟩
  rw [kummerValueOfPow_eq_kummerValue_choose h,
    (pow_eq_zero_iff hn).1 (h.choose_spec.trans (map_zero _))]

/-- At an `n`-th root of unity `ζ`, the Kummer value of `1` is trivial. -/
@[simp]
theorem kummerValueOfPow_one (hζ : ζ ^ n = 1) : kummerValueOfPow n ζ (1 : F) = 1 := by
  have h : ∃ x : E, x ^ n = algebraMap F E 1 := ⟨1, by simp⟩
  rw [kummerValueOfPow_eq_kummerValue_choose h]
  exact kummerValue_eq_one_of_pow_eq_one hζ (h.choose_spec.trans (map_one _))

/-- **Changing the root of unity.** For `a * b ≡ 1 [MOD n]`, the Kummer value at `ζ ^ a` is the
`b`-th power of the Kummer value at `ζ`. -/
theorem kummerValueOfPow_pow_eq_pow_of_mul_modEq_one (hζ : ζ ^ n = 1) {a b : ℕ}
    (hab : a * b ≡ 1 [MOD n]) (X : F) :
    kummerValueOfPow n (ζ ^ a) X = kummerValueOfPow n ζ X ^ b := by
  by_cases h : ∃ x : E, x ^ n = algebraMap F E X
  · simp only [kummerValueOfPow_eq_kummerValue_choose h]
    exact kummerValue_pow_eq_pow_of_mul_modEq_one hζ hab _
  · rw [kummerValueOfPow_eq_one_of_not_exists h, kummerValueOfPow_eq_one_of_not_exists h, one_pow]

end Semiring

section Ring

variable {F : Type*} [CommRing F] [Algebra F E]

/-- If `X` and `1 - X` have `n`-th roots `x` and `w` in `E`, the Kummer value of `X` is the value of
`TauCeti.kummerValue` at `x`. -/
theorem kummerValueOfPow_eq_kummerValue (hζ : ζ ^ n = 1) {X : F} {x w : E}
    (hx : x ^ n = algebraMap F E X) (hw : w ^ n = algebraMap F E (1 - X)) :
    kummerValueOfPow n ζ X = kummerValue n ζ x := by
  have h : ∃ x : E, x ^ n = algebraMap F E X := ⟨x, hx⟩
  rw [kummerValueOfPow_eq_kummerValue_choose h]
  exact kummerValue_eq_of_pow_eq hζ (h.choose_spec.trans hx.symm) w
    (by rw [hw, hx, map_sub, map_one])

/-- **Reducing the order of Kummer values.** For `m ∣ n` and a primitive `n`-th root of unity `ζ`,
the Kummer value `P_ζ(X)` of order `n` reduces modulo `m`-th powers to the Kummer value of `X` of
order `m` at `ζ ^ (n / m)`, for `X` such that `X` and `1 - X` have `n`-th roots in `E`. -/
theorem powerClassReduce_kummerValueOfPow {m : ℕ} (h : m ∣ n) (hζ : IsPrimitiveRoot ζ n) {X : F}
    {x w : E} (hx : x ^ n = algebraMap F E X) (hw : w ^ n = algebraMap F E (1 - X)) :
    powerClassReduce h (kummerValueOfPow n ζ X) = kummerValueOfPow m (ζ ^ (n / m)) X := by
  have hroot (y : E) : (y ^ (n / m)) ^ m = y ^ n := by rw [← pow_mul, Nat.div_mul_cancel h]
  rw [kummerValueOfPow_eq_kummerValue hζ.pow_eq_one hx hw, powerClassReduce_kummerValue h hζ,
    kummerValueOfPow_eq_kummerValue ((hroot ζ).trans hζ.pow_eq_one) ((hroot x).trans hx)
      ((hroot w).trans hw)]

/-- **Naturality of Kummer values.** For a commutative square formed by a homomorphism
`f : F →+* F'` of commutative rings and a homomorphism `g : E →+* E'` of fields, `g` carries
`P_ζ(X)` to `P_{g ζ}(f X)`, for `X` such that `X` and `1 - X` have `n`-th roots in `E`. -/
theorem powerClassMap_kummerValueOfPow {F' E' : Type*} [CommRing F'] [Field E'] [Algebra F' E']
    (hζ : ζ ^ n = 1) {f : F →+* F'} {g : E →+* E'}
    (hfg : g.comp (algebraMap F E) = (algebraMap F' E').comp f) {X : F} {x w : E}
    (hx : x ^ n = algebraMap F E X) (hw : w ^ n = algebraMap F E (1 - X)) :
    powerClassMap n (Units.map (g : E →* E')) (kummerValueOfPow n ζ X) =
      kummerValueOfPow n (g ζ) (f X) := by
  have hroot {a : F} {u : E} (hu : u ^ n = algebraMap F E a) :
      g u ^ n = algebraMap F' E' (f a) := by
    rw [← map_pow, hu]
    exact congr($hfg a)
  rw [kummerValueOfPow_eq_kummerValue hζ hx hw, powerClassMap_kummerValue,
    kummerValueOfPow_eq_kummerValue (by rw [← map_pow, hζ, map_one]) (hroot hx)
      (by rw [hroot hw, map_sub, map_one])]

end Ring

section Field

variable {F : Type*} [Field F] [Algebra F E]

/-- For `X ≠ 0` such that `1 - X` has an `n`-th root in `E`, the Kummer values of `X` and `X⁻¹` are
the Kummer values at `x` and `x⁻¹` for one unit `x`. If `X` has no `n`-th root in `E`, both are `1`,
and `x = 1` will do. -/
private theorem exists_kummerValueOfPow_eq_and_kummerValueOfPow_inv_eq (hζ : ζ ^ n = 1) {X : F}
    (hX : X ≠ 0) {w : E} (hw : w ^ n = algebraMap F E (1 - X)) :
    ∃ x : Eˣ, kummerValueOfPow n ζ X = kummerValue n ζ x ∧
      kummerValueOfPow n ζ X⁻¹ = kummerValue n ζ ↑x⁻¹ := by
  have hroot {u : E} {Y : F} (hu : u ^ n = algebraMap F E Y) :
      u⁻¹ ^ n = algebraMap F E Y⁻¹ := by rw [inv_pow, hu, map_inv₀]
  by_cases h : ∃ u : E, u ^ n = algebraMap F E X⁻¹
  · have hn : n ≠ 0 := by rintro rfl; exact hX (by simpa using hw.symm)
    have hu0 : h.choose ≠ 0 := by
      refine ne_zero_pow hn ?_
      rw [h.choose_spec]
      exact (map_ne_zero _).2 (inv_ne_zero hX)
    refine ⟨(Units.mk0 _ hu0)⁻¹, ?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact kummerValueOfPow_eq_kummerValue hζ (by simpa using hroot h.choose_spec) hw
    · rw [inv_inv, Units.val_mk0, kummerValueOfPow_eq_kummerValue_choose h]
  · refine ⟨1, ?_, ?_⟩
    · rw [kummerValueOfPow_eq_one_of_not_exists fun ⟨x, hx⟩ ↦ h ⟨x⁻¹, hroot hx⟩, Units.val_one,
        kummerValue_one]
    · rw [kummerValueOfPow_eq_one_of_not_exists h, inv_one, Units.val_one, kummerValue_one]

/-- **The inversion law of Kummer values up to squares**, `(P_ζ(X) * P_ζ(X⁻¹)) ^ 2 = 1`, for
`X ≠ 0` such that `1 - X` has an `n`-th root in `E`. The order `n` may be even. -/
theorem kummerValueOfPow_mul_kummerValueOfPow_inv_sq (hζ : ζ ^ n = 1) {X : F} (hX : X ≠ 0) {w : E}
    (hw : w ^ n = algebraMap F E (1 - X)) :
    (kummerValueOfPow n ζ X * kummerValueOfPow n ζ X⁻¹) ^ 2 = 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_kummerValueOfPow_eq_and_kummerValueOfPow_inv_eq hζ hX hw
  rw [hx, hx', kummerValue_mul_kummerValue_inv_sq hζ]

/-- **The inversion law of Kummer values at odd orders**, `P_ζ(X) * P_ζ(X⁻¹) = 1`, for `X ≠ 0` such
that `1 - X` has an `n`-th root in `E`. -/
theorem kummerValueOfPow_mul_kummerValueOfPow_inv_of_odd (hζ : ζ ^ n = 1) (hn : Odd n) {X : F}
    (hX : X ≠ 0) {w : E} (hw : w ^ n = algebraMap F E (1 - X)) :
    kummerValueOfPow n ζ X * kummerValueOfPow n ζ X⁻¹ = 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_kummerValueOfPow_eq_and_kummerValueOfPow_inv_eq hζ hX hw
  rw [hx, hx', kummerValue_mul_kummerValue_inv_of_odd hζ hn]

end Field

end BaseRing

end TauCeti
