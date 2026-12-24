/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.KummerValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.CyclicDilog.KMS
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The five-term relation of Kummer values

Let `ζ` be an `n`-th root of unity in a field `E`, and let `P_ζ(x)` be the Kummer value
`TauCeti.kummerValue`: for the cyclic dilogarithm `D_ζ`, it is the class of `D_ζ(x) / D_ζ(1)` in
`Eˣ ⧸ (Eˣ) ^ n`, and `1` where this quotient is zero; in particular it is `1` for every `x` if `ζ`
is not primitive. This file proves two relations between the Kummer values. For `x, y, z` on the
hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n`, with `x ≠ 0`, `x ^ n ≠ 1` and `x ^ n ≠ y ^ n`, the
*five-term relation* is

`P_ζ(x) / P_ζ(y) * P_ζ(y / x) / P_ζ(y z / x) * P_ζ(z) = 1`.

If `y ≠ 0`, then in terms of `X = x ^ n` and `Y = y ^ n` the last three arguments are `n`-th roots
of `Y / X`, `(1 - X⁻¹) / (1 - Y⁻¹)` and `(1 - X) / (1 - Y)`, so this is the five-term relation of
the pre-Bloch group. The *reflection law* is `P_ζ(x) * P_ζ(y) = P_ζ(0)` for `x ^ n + y ^ n = 1`. For
`y = 0` the five-term relation reduces to it.

Only primitive `ζ` need a proof. The reflection law comes from the denominator-free form
`IsPrimitiveRoot.kms_cleared` of the Kashaev–Mangazeev–Stroganov identity, at the points
`(0, x, y⁻¹)` of its hypersurface, which `IsPrimitiveRoot.kms` excludes.

For `y ≠ 0` the five-term relation follows from `IsPrimitiveRoot.kms` itself, whose hypergeometric
factor is an `n`-th power. The arguments `ζ y`, `ζ / z` and `ζ y / x` there have an additional
factor `ζ`. By quasi-periodicity the shifts contribute the class of
`(1 - Y) (1 - Z⁻¹) / (1 - Y / X) = -(x / z) ^ n`, which cancels against the class of
`ζ ^ (n (n - 1) / 2) = (-1) ^ (n + 1)`. The classes left over from inverting three of the arguments
cancel as well. So the relation holds at every order `n`, and it holds for every choice of the roots
`x, y, z`; no root of `1 - X` or `1 - Y` is needed.

## Main results

* `TauCeti.kummerValue_fiveTerm`: the five-term relation.
* `TauCeti.kummerValue_mul_kummerValue_of_pow_add_pow_eq_one`,
  `TauCeti.kummerValueOfPow_mul_kummerValueOfPow_one_sub`: the reflection law, for the Kummer values
  at points of `E` and for those of elements of a base field.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, §2.5. The five-term
  relation is deduced there for odd `n` from the Kashaev–Mangazeev–Stroganov identity.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A.
-/

public section

namespace TauCeti

open Finset

variable {E : Type*} [Field E] {n : ℕ} {ζ x y z : E}

/-- The reflection law before passing to classes: for `x ^ n + y ^ n = 1`, `D_ζ(x) * D_ζ(y)` is
`D_ζ(1)` up to `n`-th powers. -/
private theorem exists_cyclicDilog_mul_cyclicDilog_eq (hp : IsPrimitiveRoot ζ n) (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x ^ n + y ^ n = 1) :
    ∃ c d : E, d ≠ 0 ∧
      cyclicDilog n ζ x * cyclicDilog n ζ y * c ^ n = cyclicDilog n ζ 1 * d ^ n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hxn : 1 - x ^ n = y ^ n := by linear_combination -h
  have hyn : 1 - y ^ n = x ^ n := by linear_combination -h
  -- The cleared identity at the point `(0, x, y⁻¹)` of the hypersurface, without the common factors
  -- `H(0, 1)` and `y⁻¹ ^ (n (n - 1) / 2)`.
  have key := hp.kms_cleared (x := 0) (y := x) (z := y⁻¹)
    (by rw [inv_pow, hxn, zero_pow hn, sub_zero, mul_inv_cancel₀ (pow_ne_zero n hy)])
  have hH : cyclicDilogHomogenized n ζ 0 1 ≠ 0 :=
    cyclicDilogHomogenized_ne_zero hp.pow_eq_one (by simp [hn])
  have hH' := cyclicDilogHomogenized_mul_mul n ζ (ζ * x) 0 1
  rw [mul_zero, mul_one] at hH'
  have hD0 : cyclicDilog n ζ 0 = 1 := by simp [cyclicDilog_eq_prod]
  rw [hH', cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ (inv_ne_zero hy),
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ (mul_ne_zero hx (inv_ne_zero hy))] at key
  simp only [div_inv_eq_mul, zero_div, hD0, zero_pow hn, sub_zero, one_pow, mul_one,
    mul_pow x] at key
  set N := cyclicHypergeomNumerator n ζ 0 x y⁻¹
  have hT : (ζ * x) ^ (n * (n - 1) / 2) * (ζ * x) ^ (n * (n - 1) / 2) =
      ((ζ * x) ^ (n - 1)) ^ n := by
    rw [← pow_add, ← mul_two, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd, ← pow_mul,
      mul_comm n]
  have key' : N ^ n * cyclicDilog n ζ (ζ * x) * cyclicDilog n ζ (ζ * y) =
      cyclicDilog n ζ 1 * ((ζ * x) ^ (n - 1)) ^ n := by
    refine mul_right_cancel₀ (mul_ne_zero hH (pow_ne_zero (n * (n - 1) / 2) (inv_ne_zero hy))) ?_
    rw [← hT]
    linear_combination key
  have hqx := hp.one_sub_pow_mul_cyclicDilog_mul hn.pos x
  have hqy := hp.one_sub_pow_mul_cyclicDilog_mul hn.pos y
  rw [hxn] at hqx
  rw [hyn] at hqy
  refine ⟨N * (1 - x) * (1 - y), (ζ * x) ^ (n - 1) * x * y, mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero (hp.ne_zero hn) hx)) hx) hy, ?_⟩
  simp only [mul_pow _ _ n] at key' ⊢
  linear_combination x ^ n * y ^ n * key' - N ^ n * cyclicDilog n ζ y * (1 - y) ^ n * hqx -
    N ^ n * y ^ n * cyclicDilog n ζ (ζ * x) * hqy

/-- **The reflection law of Kummer values.** For an `n`-th root of unity `ζ` and
`x ^ n + y ^ n = 1`, the product `P_ζ(x) * P_ζ(y)` is `P_ζ(0)`. For primitive `ζ` this is the class
of `D_ζ(1)⁻¹`, by `TauCeti.kummerValue_zero`. -/
theorem kummerValue_mul_kummerValue_of_pow_add_pow_eq_one (hζ : ζ ^ n = 1)
    (h : x ^ n + y ^ n = 1) :
    kummerValue n ζ x * kummerValue n ζ y = kummerValue n ζ 0 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · simp only [kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp, mul_one]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [kummerValue_eq_one_of_pow_eq_one (x := y) hζ (by simpa [hn] using h), mul_one]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [kummerValue_eq_one_of_pow_eq_one (x := x) hζ (by simpa [hn] using h), one_mul]
  have hxn : 1 - x ^ n = y ^ n := by linear_combination -h
  have hyn : 1 - y ^ n = x ^ n := by linear_combination -h
  have hxn1 : x ^ n ≠ 1 := fun h1 ↦ pow_ne_zero n hy (by rw [← hxn, h1, sub_self])
  have hyn1 : y ^ n ≠ 1 := fun h1 ↦ pow_ne_zero n hx (by rw [← hyn, h1, sub_self])
  have hD1 := cyclicDilog_one_ne_zero hp
  have hDx := cyclicDilog_ne_zero hζ hxn1
  have hDy := cyclicDilog_ne_zero hζ hyn1
  obtain ⟨c, d, hd, hcd⟩ := exists_cyclicDilog_mul_cyclicDilog_eq hp hx hy h
  rw [kummerValue_zero (Units.mk0 _ hD1) rfl, kummerValue_eq_powerClassHom_mk0 hDx hD1,
    kummerValue_eq_powerClassHom_mk0 hDy hD1, ← map_mul, ← map_inv]
  refine Units.powerClassHom_eq_of_mul_pow_eq hd (c := c) ?_
  simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
  field_simp
  linear_combination hcd

/-- **The reflection law of Kummer values**, `P_ζ(X) * P_ζ(1 - X) = P_ζ(0)`, for `X` such that `X`
and `1 - X` have `n`-th roots in `E`. -/
theorem kummerValueOfPow_mul_kummerValueOfPow_one_sub {F : Type*} [Field F] [Algebra F E]
    (hζ : ζ ^ n = 1) {X : F} {x w : E}
    (hx : x ^ n = algebraMap F E X) (hw : w ^ n = algebraMap F E (1 - X)) :
    kummerValueOfPow n ζ X * kummerValueOfPow n ζ (1 - X) = kummerValue n ζ 0 := by
  rw [kummerValueOfPow_eq_kummerValue hζ hx hw,
    kummerValueOfPow_eq_kummerValue hζ hw (by rw [sub_sub_cancel, hx])]
  exact kummerValue_mul_kummerValue_of_pow_add_pow_eq_one hζ
    (by rw [hx, hw, ← map_add, add_sub_cancel, map_one])

/-- The Kashaev–Mangazeev–Stroganov identity with the shifts by `ζ` removed from the arguments by
quasi-periodicity. The remaining factors are `n`-th powers, except for `y ^ (n (n - 1) / 2)`. -/
private theorem cyclicDilog_kms (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxn : x ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ y * cyclicDilog n ζ z⁻¹ *
        (cyclicHypergeom n ζ x y z * (1 - y) * (1 - z⁻¹)) ^ n =
      y ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (y / x) *
        cyclicDilog n ζ (x / (y * z)) * (-1 * (1 - y / x) * (x / z)) ^ n := by
  have hn : n ≠ 0 := by rintro rfl; exact hxn (pow_zero x)
  have hz := ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel
  have hxn0 := pow_ne_zero n hx
  have hzn0 := pow_ne_zero n hz
  -- `-ζ ^ (n (n - 1) / 2)` is an `n`-th power.
  have hζT : ζ ^ (n * (n - 1) / 2) = (-1) ^ (n + 1) := by
    rw [← hζ.prod_range_pow_eq_neg_one_pow (Nat.pos_of_ne_zero hn), prod_pow_eq_pow_sum,
      sum_range_id]
  have key := hζ.kms hx hy hxn hrel
  have q1 := hζ.one_sub_pow_mul_cyclicDilog_mul hn.pos y
  have q2 := hζ.one_sub_pow_mul_cyclicDilog_mul hn.pos z⁻¹
  have q3 := hζ.one_sub_pow_mul_cyclicDilog_mul hn.pos (y / x)
  by_cases hQ : 1 - (y / x) ^ n = 0
  · -- Here `x ^ n = y ^ n` and `z ^ n = 1`, and both sides vanish.
    have hxy : y ^ n = x ^ n := by rwa [div_pow, sub_eq_zero, eq_comm, div_eq_one_iff_eq hxn0] at hQ
    have hzn : z ^ n = 1 :=
      mul_left_cancel₀ (sub_ne_zero.2 hxn.symm) (by linear_combination hrel + z ^ n * hxy)
    rw [hQ, zero_mul] at q3
    rw [inv_pow, hzn, inv_one, sub_self, zero_mul] at q2
    simp only [mul_pow _ _ n]
    linear_combination -cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ y * cyclicHypergeom n ζ x y z ^ n *
      (1 - y) ^ n * q2 + y ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 *
      cyclicDilog n ζ (x / (y * z)) * (-1) ^ n * (x / z) ^ n * q3
  have hAB : (1 - y ^ n) * (1 - z⁻¹ ^ n) = -(1 - (y / x) ^ n) * (x / z) ^ n := by
    rw [inv_pow, div_pow, div_pow]
    field_simp
    linear_combination hrel
  rw [div_eq_mul_inv ζ z, mul_div_assoc ζ y x, mul_pow ζ y, hζT] at key
  refine mul_right_cancel₀ hQ ?_
  simp only [mul_pow _ _ n]
  linear_combination
    (1 - y ^ n) * (1 - z⁻¹ ^ n) * (1 - (y / x) ^ n) * key -
    cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ z⁻¹ * cyclicHypergeom n ζ x y z ^ n * (1 - z⁻¹) ^ n *
      (1 - (y / x) ^ n) * q1 -
    cyclicDilog n ζ x⁻¹ * cyclicHypergeom n ζ x y z ^ n * (1 - y ^ n) *
      cyclicDilog n ζ (ζ * y) * (1 - (y / x) ^ n) * q2 +
    (1 - (y / x) ^ n) * (-1) ^ (n + 1) * y ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 *
      cyclicDilog n ζ (ζ * (y / x)) * cyclicDilog n ζ (x / (y * z)) * hAB +
    (1 - (y / x) ^ n) * (x / z) ^ n * (-1) ^ n * y ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 *
      cyclicDilog n ζ (x / (y * z)) * q3

/-- At a point `(x, y, z)` of the hypersurface with `x ^ n ≠ y ^ n`, neither `z ^ n` nor
`(y * z / x) ^ n` is `1`. -/
private theorem pow_ne_one_and_mul_div_pow_ne_one (hxy : x ^ n ≠ y ^ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) : z ^ n ≠ 1 ∧ (y * z / x) ^ n ≠ 1 := by
  have hzn : z ^ n ≠ 1 := fun h ↦ hxy (by linear_combination hrel - (1 - y ^ n) * h)
  refine ⟨hzn, ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have hn : n ≠ 0 := by rintro rfl; simp at hxy
    simp [hn]
  rw [div_pow, mul_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero n hx)]
  exact fun h ↦ hzn (by linear_combination hrel + h)

/-- The Kashaev–Mangazeev–Stroganov identity in terms of Kummer values. -/
private theorem kummerValue_kms (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxn : x ^ n ≠ 1) (hxy : x ^ n ≠ y ^ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    kummerValue n ζ x⁻¹ * kummerValue n ζ y * kummerValue n ζ z⁻¹ =
      powerClassHom Eˣ n (Units.mk0 y hy) ^ (n * (n - 1) / 2) * kummerValue n ζ (y / x) *
        kummerValue n ζ (x / (y * z)) := by
  obtain ⟨hzn, hwn⟩ := pow_ne_one_and_mul_div_pow_ne_one hxy hrel
  have hz := ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel
  have hyn : y ^ n ≠ 1 := fun h ↦ hxn (by linear_combination hrel + z ^ n * h)
  have hD1 := cyclicDilog_one_ne_zero hζ
  have h1 : cyclicDilog n ζ x⁻¹ ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [inv_pow, inv_ne_one])
  have h2 := cyclicDilog_ne_zero hζ.pow_eq_one hyn
  have h3 : cyclicDilog n ζ z⁻¹ ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [inv_pow, inv_ne_one])
  have h4 : cyclicDilog n ζ (y / x) ≠ 0 := cyclicDilog_ne_zero hζ.pow_eq_one
    (by rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero n hx)]; exact hxy.symm)
  have h5 : cyclicDilog n ζ (x / (y * z)) ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [← inv_div, inv_pow, inv_ne_one])
  have hyx : 1 - y / x ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hx]
    rintro rfl
    exact hxy rfl
  have hd : -1 * (1 - y / x) * (x / z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hyx) (div_ne_zero hx hz)
  have hcd := cyclicDilog_kms hζ hx hy hxn hrel
  generalize cyclicHypergeom n ζ x y z * (1 - y) * (1 - z⁻¹) = c,
    -1 * (1 - y / x) * (x / z) = d at hcd hd
  rw [kummerValue_eq_powerClassHom_mk0 h1 hD1, kummerValue_eq_powerClassHom_mk0 h2 hD1,
    kummerValue_eq_powerClassHom_mk0 h3 hD1, kummerValue_eq_powerClassHom_mk0 h4 hD1,
    kummerValue_eq_powerClassHom_mk0 h5 hD1]
  simp only [← map_mul, ← map_pow]
  refine Units.powerClassHom_eq_of_mul_pow_eq hd (c := c) ?_
  simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val,
    div_eq_mul_inv _ (cyclicDilog n ζ 1)]
  -- Dividing `hcd` by `D_ζ(1) ^ 3`.
  linear_combination (cyclicDilog n ζ 1)⁻¹ ^ 3 * hcd + y ^ (n * (n - 1) / 2) *
    cyclicDilog n ζ (y / x) * cyclicDilog n ζ (x / (y * z)) * d ^ n * (cyclicDilog n ζ 1)⁻¹ ^ 2 *
    mul_inv_cancel₀ hD1

/-- **The five-term relation of Kummer values.** Let `ζ` be an `n`-th root of unity in a field. If
`(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ≠ 0`, `x ^ n ≠ 1` and `x ^ n ≠ y ^ n`, then
`P_ζ(x) / P_ζ(y) * P_ζ(y / x) / P_ζ(y z / x) * P_ζ(z) = 1`. The order `n` may be even. -/
theorem kummerValue_fiveTerm (hζ : ζ ^ n = 1) (hx : x ≠ 0) (hxn : x ^ n ≠ 1)
    (hxy : x ^ n ≠ y ^ n) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    kummerValue n ζ x / kummerValue n ζ y * kummerValue n ζ (y / x) /
        kummerValue n ζ (y * z / x) * kummerValue n ζ z = 1 := by
  have hn : n ≠ 0 := by rintro rfl; exact hxn (pow_zero x)
  by_cases hp : IsPrimitiveRoot ζ n
  swap
  · simp only [kummerValue_eq_one_of_not_isPrimitiveRoot hζ hp, div_one, mul_one]
  rcases eq_or_ne y 0 with rfl | hy
  · -- The relation is now `P_ζ(x) * P_ζ(z) = P_ζ(0)`, with `x ^ n + z ^ n = 1`.
    rw [zero_pow hn, sub_zero, one_mul] at hrel
    rw [zero_mul, zero_div, div_mul_cancel, div_mul_eq_mul_div,
      kummerValue_mul_kummerValue_of_pow_add_pow_eq_one hζ (by rw [hrel]; ring), div_self']
  have hz := ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel
  obtain ⟨hzn, hwn⟩ := pow_ne_one_and_mul_div_pow_ne_one hxy hrel
  have key := kummerValue_kms hp hx hy hxn hxy hrel
  have ix := kummerValue_mul_kummerValue_inv hp (Units.mk0 x hx) hxn
  have hT := kummerValue_mul_kummerValue_inv_sq hζ (Units.mk0 x hx)
  rw [ix, inv_pow, inv_eq_one, sq] at hT
  have iz := kummerValue_mul_kummerValue_inv hp (Units.mk0 z hz) hzn
  have iw := kummerValue_mul_kummerValue_inv hp
    (Units.mk0 y hy * Units.mk0 z hz / Units.mk0 x hx) (by simpa using hwn)
  simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val,
    inv_div, map_mul, map_div, mul_pow, div_pow] at ix iz iw
  apply Additive.ofMul.injective
  replace key := congrArg Additive.ofMul key
  replace ix := congrArg Additive.ofMul ix
  replace iz := congrArg Additive.ofMul iz
  replace iw := congrArg Additive.ofMul iw
  replace hT := congrArg Additive.ofMul hT
  simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one] at key ix iz iw hT ⊢
  linear_combination (norm := abel) ix + iz - iw - key - hT

end TauCeti
