/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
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

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, §2.2.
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
  -- The product is nonzero because the left side of `hq` is.
  have hc : ∏ k ∈ range s, (1 - ζ ^ k * x) ≠ 0 := ne_zero_pow hn.ne' <|
    right_ne_zero_of_mul (hq ▸ mul_ne_zero (pow_ne_zero s (hw ▸ w.ne_zero)) hDsx)
  have key : Units.mk0 _ (div_ne_zero hDsx hD1) * w ^ s =
      Units.mk0 _ (div_ne_zero hDx hD1) * Units.mk0 _ hc ^ n := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hw]
    rw [div_mul_eq_mul_div, mul_comm, hq, div_mul_eq_mul_div]
  rw [kummerValue_eq_powerClassHom_mk0 hDsx hD1, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    eq_mul_inv_iff_mul_eq, ← map_pow, ← map_mul, key]
  simp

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
  -- Both products are nonzero because the left sides of `h2` and `h1` are.
  have hc1 : ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * 1) ≠ 0 :=
    ne_zero_pow hn (right_ne_zero_of_mul (h2 ▸ mul_ne_zero hD1 hD1))
  have hcx : ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * (x : E)) ≠ 0 := ne_zero_pow hn <|
    right_ne_zero_of_mul (h1 ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _ x.ne_zero) hDx) hDx')
  have key : Units.mk0 _ (div_ne_zero hDx hD1) * Units.mk0 _ (div_ne_zero hDx' hD1) =
      (x ^ (n * (n - 1) / 2))⁻¹ * Units.mk0 _ (div_ne_zero hcx hc1) ^ n := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have hxT : (x : E) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ x.ne_zero
    generalize cyclicDilog n ζ x = A, cyclicDilog n ζ (x : E)⁻¹ = B, cyclicDilog n ζ 1 = C,
      ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * (x : E)) = P,
      ∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * 1) = Q, (x : E) ^ (n * (n - 1) / 2) = Y at *
    rw [div_mul_div_comm, div_pow, inv_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero hD1 hD1) (mul_ne_zero (pow_ne_zero _ hc1) hxT)]
    linear_combination Q ^ n * h1 - P ^ n * h2
  rw [Units.val_inv_eq_inv_val, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    kummerValue_eq_powerClassHom_mk0 hDx' hD1, ← map_mul, key]
  simp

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
  have hn : n ≠ 0 := fun h ↦ hx (by rw [h, pow_zero])
  obtain ⟨v, hv⟩ := exists_cyclicDilog_pow_eq_mul_pow hζ hab x
  obtain ⟨v', hv'⟩ := exists_cyclicDilog_pow_eq_mul_pow hζ hab 1
  have hD1 := cyclicDilog_one_ne_zero hp
  have hDx := cyclicDilog_ne_zero hζ hx
  have hD1a := cyclicDilog_one_ne_zero hζa
  have hDxa := cyclicDilog_ne_zero hζa.pow_eq_one hx
  -- `v` and `v'` are nonzero because the left sides of `hv` and `hv'` are.
  have hv0 : v ≠ 0 := ne_zero_pow hn (right_ne_zero_of_mul (hv ▸ pow_ne_zero b hDx))
  have hv'0 : v' ≠ 0 := ne_zero_pow hn (right_ne_zero_of_mul (hv' ▸ pow_ne_zero b hD1))
  have key : Units.mk0 _ (div_ne_zero hDx hD1) ^ b =
      Units.mk0 _ (div_ne_zero hDxa hD1a) * Units.mk0 _ (div_ne_zero hv0 hv'0) ^ n := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
    rw [div_pow, hv, hv', div_pow]
    field_simp
  rw [kummerValue_eq_powerClassHom_mk0 hDxa hD1a, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    ← map_pow, key]
  simp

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

end TauCeti
