/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Quotient
import TauCeti.NumberTheory.Padics.Exp.Disc

/-!
# `p`-adic powers of the principal part of a `p`-adic unit

Put `q = p` for odd `p` and `q = 4` for `p = 2`. Every unit `x ∈ ℤ_pˣ` is uniquely
`x = ω(x) ⟨x⟩` with `ω(x)` a root of unity, the Teichmüller part
`TauCeti.padicUnitsTeichmullerPart p x`, and `⟨x⟩ ∈ 1 + qℤ_p`. The logarithmic isomorphism
`TauCeti.unitsPrincipalLogEquiv p : 1 + qℤ_p ≃ₜ* ℤ_p` makes `1 + qℤ_p` a `ℤ_p`-module, so `⟨x⟩`
has a power `⟨x⟩ ^ a` for every `a ∈ ℤ_p`. As a function of `x` this is the continuous
homomorphism

`TauCeti.padicUnitsPrincipalPartPow p a : ℤ_pˣ →* ℤ_pˣ`,  `x ↦ ⟨x⟩ ^ a`,

which the decomposition `TauCeti.padicIntUnitsEquivZModUnitsProd p : ℤ_pˣ ≃ₜ* (ℤ/qℤ)ˣ × ℤ_p`
sends to `(1, a s)` when `x` goes to `(δ, s)`
(`TauCeti.padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow`). For `a = 1` it is the
principal part itself, `x = ω(x) ⟨x⟩`
(`TauCeti.padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one`), trivial exactly on the
torsion of `ℤ_pˣ` (`TauCeti.padicUnitsPrincipalPartPow_eq_one_iff`), and for an integer `a` it
is the ordinary power of `⟨x⟩`.

Composed with a character `χ` with values in `ℤ_pˣ`, such as the cyclotomic character, this
gives the characters `⟨χ⟩ ^ a`, in terms of which the continuous characters of `Gal(ℚ^alg/ℚ)` with
values in `ℤ_pˣ` are described.

## Main declarations

* `TauCeti.padicUnitsPrincipalPartPow p a`: the homomorphism `x ↦ ⟨x⟩ ^ a`, with its
  coordinates `TauCeti.padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow`,
  `TauCeti.padicUnitsPrincipalPartPow_mem_unitsPrincipal` and
  `TauCeti.continuous_padicUnitsPrincipalPartPow`.
* `TauCeti.padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one`: `x = ω(x) ⟨x⟩`,
  `TauCeti.padicUnitsPrincipalPartPow_one_eq_self_iff`: `⟨x⟩ = x` exactly on `1 + qℤ_p`, and
  `TauCeti.padicUnitsPrincipalPartPow_eq_one_iff`: `⟨x⟩ ^ a = 1`, for `a ≠ 0`, exactly when `x`
  has finite order.
* `TauCeti.addChar_of_value_at_one_eq_padicUnitsPrincipalPartPow_of_mem`: on `1 + qℤ_p`
  these powers agree with the binomial character.
* `TauCeti.padicUnitsPrincipalPartPow_zero`, `TauCeti.padicUnitsPrincipalPartPow_add`,
  `TauCeti.padicUnitsPrincipalPartPow_comp`, `TauCeti.padicUnitsPrincipalPartPow_intCast`: the
  exponent laws.

## References

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), §4, p. 360, for the notation `⟨x⟩`.
* L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §5.1.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **The `a`-th power of the principal part of a `p`-adic unit**, `x ↦ ⟨x⟩ ^ a` for `a ∈ ℤ_p`.
Here `x = ω(x) ⟨x⟩` with `ω(x)` a root of unity and `⟨x⟩ ∈ 1 + qℤ_p`, `q = p` for odd `p` and
`q = 4` for `p = 2`, and the power is taken in the `ℤ_p`-module structure that the logarithmic
isomorphism `TauCeti.unitsPrincipalLogEquiv p : 1 + qℤ_p ≃ₜ* ℤ_p` gives `1 + qℤ_p`. -/
noncomputable def padicUnitsPrincipalPartPow (a : ℤ_[p]) : ℤ_[p]ˣ →* ℤ_[p]ˣ :=
  (unitsPrincipal p (padicUnitsDepth p)).subtype.comp <|
    (unitsPrincipalLogEquiv p).symm.toMulEquiv.toMonoidHom.comp <|
      (AddMonoidHom.mulLeft a).toMultiplicative.comp <|
        (MonoidHom.snd _ _).comp (padicIntUnitsEquivZModUnitsProd p).toMulEquiv.toMonoidHom

variable {p}

/-- `⟨x⟩ ^ a` is the principal unit with logarithmic coordinate `a s`, where `s` is the
logarithmic coordinate of `x`. -/
theorem padicUnitsPrincipalPartPow_apply (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicUnitsPrincipalPartPow p a x = ((unitsPrincipalLogEquiv p).symm
      (.ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)) : ℤ_[p]ˣ) :=
  (rfl)

/-- **The coordinates of `⟨x⟩ ^ a`.** If the decomposition `ℤ_pˣ ≃ₜ* (ℤ/qℤ)ˣ × ℤ_p` sends `x` to
`(δ, s)`, it sends `⟨x⟩ ^ a` to `(1, a s)`. -/
@[simp]
theorem padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicIntUnitsEquivZModUnitsProd p (padicUnitsPrincipalPartPow p a x) =
      (1, .ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)) := by
  rw [← (padicIntUnitsEquivZModUnitsProd p).apply_symm_apply
    (1, .ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)),
    padicIntUnitsEquivZModUnitsProd_symm_apply, map_one, one_mul,
    padicUnitsPrincipalPartPow_apply]

/-- `⟨x⟩ ^ a` is a principal unit, in `1 + qℤ_p`. -/
theorem padicUnitsPrincipalPartPow_mem_unitsPrincipal (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicUnitsPrincipalPartPow p a x ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [padicUnitsPrincipalPartPow_apply]
  exact SetLike.coe_mem _

/-- `x ↦ ⟨x⟩ ^ a` is continuous. -/
theorem continuous_padicUnitsPrincipalPartPow (a : ℤ_[p]) :
    Continuous (padicUnitsPrincipalPartPow p a) := by
  rw [funext (padicUnitsPrincipalPartPow_apply a)]
  exact continuous_subtypeVal.comp <| (unitsPrincipalLogEquiv p).symm.continuous.comp <|
    continuous_ofAdd.comp <| continuous_const.mul <| continuous_toAdd.comp <|
      continuous_snd.comp (padicIntUnitsEquivZModUnitsProd p).continuous

/-- **`x = ω(x) ⟨x⟩`**: a unit is the product of its Teichmüller part, the root of unity
`ω(x mod q)`, and its principal part `⟨x⟩ = ⟨x⟩ ^ 1`. -/
@[simp]
theorem padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one (x : ℤ_[p]ˣ) :
    padicUnitsTeichmullerPart p x * padicUnitsPrincipalPartPow p 1 x = x :=
  (padicIntUnitsEquivZModUnitsProd p).injective <| by
    simp [Prod.ext_iff]

/-- On principal units `x ∈ 1 + qℤ_p`, the principal part is the identity: `⟨x⟩ = x`. -/
@[simp]
theorem padicUnitsPrincipalPartPow_one_apply_of_mem {x : ℤ_[p]ˣ}
    (hx : x ∈ unitsPrincipal p (padicUnitsDepth p)) : padicUnitsPrincipalPartPow p 1 x = x := by
  simpa [padicUnitsTeichmullerPart_eq_one_iff.2 hx] using
    padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one x

/-- The principal part `⟨x⟩` is `x` itself exactly when `x` is a principal unit, in `1 + qℤ_p`. -/
theorem padicUnitsPrincipalPartPow_one_eq_self_iff {x : ℤ_[p]ˣ} :
    padicUnitsPrincipalPartPow p 1 x = x ↔ x ∈ unitsPrincipal p (padicUnitsDepth p) :=
  ⟨fun h ↦ h ▸ padicUnitsPrincipalPartPow_mem_unitsPrincipal 1 x,
    padicUnitsPrincipalPartPow_one_apply_of_mem⟩

/-- For `a ≠ 0`, the power `⟨x⟩ ^ a` of the principal part is trivial exactly when `x` has finite
order, that is, when `x` is a root of unity. -/
theorem padicUnitsPrincipalPartPow_eq_one_iff {a : ℤ_[p]} (ha : a ≠ 0) {x : ℤ_[p]ˣ} :
    padicUnitsPrincipalPartPow p a x = 1 ↔ IsOfFinOrder x := by
  rw [← CommGroup.mem_torsion, mem_torsion_padicIntUnits_iff,
    ← (padicIntUnitsEquivZModUnitsProd p).injective.eq_iff, map_one,
    padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow]
  simp [Prod.ext_iff, ha, ← toAdd_eq_zero]

/-- For a principal unit `x ∈ 1 + qℤ_p`, the binomial character with value `x` at one
computes the principal power `x ^ s` for every `s ∈ ℤ_p`. -/
theorem addChar_of_value_at_one_eq_padicUnitsPrincipalPartPow_of_mem {x : ℤ_[p]ˣ}
    (hx : x ∈ unitsPrincipal p (padicUnitsDepth p)) (s : ℤ_[p]) :
    PadicInt.addChar_of_value_at_one (((x : ℤ_[p]) : ℚ_[p]) - 1)
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          ((norm_coe_sub_one_lt_amiceRadius_zero_of_mem_unitsPrincipal hx).trans
            (amiceRadius_lt_one 0))) s =
      ((padicUnitsPrincipalPartPow p s x : ℤ_[p]) : ℚ_[p]) := by
  rw [addChar_of_value_at_one_eq_exp_smul_log
    (norm_coe_sub_one_lt_amiceRadius_zero_of_mem_unitsPrincipal hx), add_sub_cancel, smul_eq_mul]
  rw [padicUnitsPrincipalPartPow_apply, coe_unitsPrincipalLogEquiv_symm_apply, toAdd_ofAdd,
    PadicInt.coe_mul, mul_left_comm]
  simp [unitsToZModPow_eq_one_iff.mpr hx, mul_div_cancel₀ _ pow_padicUnitsDepth_ne_zero]

/-- `⟨x⟩ ^ 0 = 1`. -/
@[simp]
theorem padicUnitsPrincipalPartPow_zero : padicUnitsPrincipalPartPow p 0 = 1 :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by simp

/-- `⟨x⟩ ^ (a + b) = ⟨x⟩ ^ a ⟨x⟩ ^ b`. -/
theorem padicUnitsPrincipalPartPow_add (a b : ℤ_[p]) :
    padicUnitsPrincipalPartPow p (a + b) =
      padicUnitsPrincipalPartPow p a * padicUnitsPrincipalPartPow p b :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by
    simp only [padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow, mul_apply,
      map_mul, Prod.mk_mul_mk, mul_one, add_mul, ofAdd_add]

/-- `⟨⟨x⟩ ^ b⟩ ^ a = ⟨x⟩ ^ (a b)`. -/
@[simp]
theorem padicUnitsPrincipalPartPow_comp (a b : ℤ_[p]) :
    (padicUnitsPrincipalPartPow p a).comp (padicUnitsPrincipalPartPow p b) =
      padicUnitsPrincipalPartPow p (a * b) :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by simp [mul_assoc]

/-- For an integer `k`, `⟨x⟩ ^ k` is the ordinary `k`-th power of `⟨x⟩`. -/
theorem padicUnitsPrincipalPartPow_intCast (k : ℤ) :
    padicUnitsPrincipalPartPow p k = padicUnitsPrincipalPartPow p 1 ^ k :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by
    simp only [padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow, pow_apply,
      map_zpow, Prod.pow_mk, one_zpow, one_mul, ofAdd_toAdd, Prod.mk.injEq, true_and]
    rw [← ofAdd_toAdd (_ ^ k), toAdd_zpow, zsmul_eq_mul]

end TauCeti
