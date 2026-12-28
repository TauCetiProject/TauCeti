/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential

/-!
# The Vélu isogeny is normalized

Let `W` be an elliptic curve over a field `F`, let `Φ` be a finite subgroup of `W(F)`, and let
`π : W → W / Φ` be the Vélu isogeny. This file proves that `π` is **normalized**: it pulls the
invariant differential `dx / (2y + a₁x + a₃)` of `W / Φ` back to that of `W`. This holds in every
characteristic, including when the characteristic divides `#Φ`.

An isogeny `φ` with kernel `Φ` and degree `#Φ` is therefore `π` followed by a change of variables,
whose scaling factor `u` is the constant `c` in `φ^* ω = c ω`. This is what makes a function of
Weierstrass equations of weight `k` transform by a definite power of `c` under such isogenies.

## The proof

The pullback constant of an isogeny is the linear coefficient of its formal series, the expansion
of `-X / Y` in the parameter `-x / y` at infinity. Vélu's coordinates `X` and `Y` differ from `x`
and `y` by functions vanishing at infinity, so `-X / Y` and `-x / y` agree modulo the square of the
maximal ideal, and the coefficient is `1`.

## Main results

* `WeierstrassCurve.Affine.coeff_one_formalSeries_veluIsogeny`: the formal series of the Vélu
  isogeny has linear coefficient `1`.
* `WeierstrassCurve.Affine.pullbackDifferential_veluIsogeny_invariantDifferential`: the Vélu
  isogeny pulls the invariant differential back to the invariant differential.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12, III.5 and IV.4.
-/

public section

open TauCeti WithZero

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]

/-- The quotients `x / y` and `X / Y` agree to second order at infinity. -/
private theorem infinityPlace_veluX_div_veluY_sub_lt :
    W.infinityPlace (-veluX W Φ / veluY W Φ - -W.genericX / W.genericY) < exp (-1 : ℤ) := by
  have hY : veluY W Φ ≠ 0 := fun h ↦ by
    have := infinityPlace_veluY W Φ
    rw [h, map_zero] at this
    exact exp_ne_zero this.symm
  have hy : W.genericY ≠ 0 := W.genericY_ne_zero
  have h : -veluX W Φ / veluY W Φ - -W.genericX / W.genericY =
      (W.genericX * (veluY W Φ - W.genericY) - (veluX W Φ - W.genericX) * W.genericY) /
        (veluY W Φ * W.genericY) := by
    field_simp
    ring
  rw [h, map_div₀, map_mul, infinityPlace_veluY, infinityPlace_genericY, ← exp_add,
    div_lt_iff₀ (by simp), ← exp_add]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, infinityPlace_genericX]
    refine (mul_lt_mul_of_pos_left (infinityPlace_veluY_sub_genericY_lt_one W Φ)
      (by simp)).trans_le ?_
    simp
  · rw [map_mul, infinityPlace_genericY]
    refine (mul_lt_mul_of_pos_right (infinityPlace_veluX_sub_genericX_lt_one W Φ)
      (by simp)).trans_le ?_
    simp

/-- The formal series of the Vélu isogeny, the expansion of `-X / Y` in `-x / y` at infinity, has
linear coefficient `1`. -/
@[simp]
theorem coeff_one_formalSeries_veluIsogeny :
    PowerSeries.coeff 1 (Isogeny.formalSeries (W₁ := W) (W₂ := veluCurve W Φ)
      (veluIsogeny W Φ)) = 1 := by
  have h := infinityPlace_veluX_div_veluY_sub_lt W Φ
  rw [← fieldPullback_veluIsogeny_genericX, ← fieldPullback_veluIsogeny_genericY, ← map_neg,
    ← map_div₀, ← WeierstrassCurve.valuation_functionFieldLaurentExpansion, map_sub,
    ← Isogeny.coe_formalSeries (W₁ := W) (W₂ := veluCurve W Φ),
    WeierstrassCurve.functionFieldLaurentExpansion_neg_genericX_div_genericY] at h
  have hle : ∀ v : ℤᵐ⁰, v < exp (-1 : ℤ) → v ≤ exp (-2 : ℤ) := fun v hv ↦ by
    rcases eq_or_ne v 0 with rfl | h0
    · exact zero_le
    · rw [← log_le_iff_le_exp h0]
      have := (log_lt_iff_lt_exp h0).mpr hv
      omega
  have h' := LaurentSeries.eq_coeff_of_valuation_sub_lt F (n := 1) (hle _ h) one_lt_two
  rwa [← Nat.cast_one, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_one_X] at h'

/-- **The Vélu isogeny is normalized**: it pulls the invariant differential of `W / Φ` back to the
invariant differential of `W`, in every characteristic. -/
@[simp]
theorem pullbackDifferential_veluIsogeny_invariantDifferential :
    (veluIsogeny W Φ).pullbackDifferential (invariantDifferential (veluCurve W Φ).toAffine) =
      invariantDifferential W := by
  rw [Isogeny.pullbackDifferential_invariantDifferential_eq_smul (W₁ := W)
    (W₂ := veluCurve W Φ), coeff_one_formalSeries_veluIsogeny, one_smul]

end WeierstrassCurve.Affine

end
