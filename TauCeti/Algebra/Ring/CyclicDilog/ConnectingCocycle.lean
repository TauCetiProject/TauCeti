/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.KummerValue
public import TauCeti.FieldTheory.Kummer.PowerClassDescent
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.FieldTheory.KummerExtension
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Kummer.Exponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The connecting cocycle of a Kummer value

Let `ζ ∈ L` be a primitive `n`-th root of unity and let `E/L` be an extension containing `x ≠ 0`
and an `n`-th root `w` of `1 - x ^ n ≠ 0`. The automorphisms `σ ∈ Gal(E/L)` act by
`σ x = ζ ^ s σ * x` and `σ w = ζ ^ t σ * w` for some `s σ, t σ ∈ ℤ/n`. The Kummer value `P_ζ(x)`,
the class of `D_ζ(x) / D_ζ(1)` in `Eˣ ⧸ (Eˣ) ^ n` (`TauCeti.kummerValue`), is fixed by `Gal(E/L)`,
and the quasi-periodicity of the cyclic dilogarithm says by how much a representative moves:
`σ D_ζ(x) = D_ζ(ζ ^ s σ * x) = D_ζ(x) * v σ ^ n` with

`v σ = ∏ k < s σ, (1 - ζ ^ k * x) / w ^ s σ`.

A full period of the product is `1 - x ^ n = w ^ n`, so `v σ` only depends on `s σ ∈ ℤ/n`, and
`v σ * σ (v τ) = v (σ * τ) * ζ ^ (-t σ * s τ)`. Thus `P_ζ(x)` gives the `2`-cocycle
`(σ, τ) ↦ ζ ^ (-t σ * s τ)` in the sense of `TauCeti.IsConnectingCocycle`: it represents the image
of `P_ζ(x)` under the connecting homomorphisms `H⁰(Eˣ ⧸ (Eˣ) ^ n) → H¹((Eˣ) ^ n) → H²(μ_n)`, and it
is the cup product of the Kummer characters `t` of `1 - x ^ n` and `s` of `x ^ n`, up to sign.

For odd `n`, changing `v σ` by `ζ ^ (-s σ * t σ / 2)` gives the alternating cocycle
`(σ, τ) ↦ ζ ^ ((s σ * t τ - s τ * t σ) / 2)`. This is the form that is additive along the exterior
boundary `x ^ n ∧ (1 - x ^ n)`. At even orders a degree-one cup product need not be cohomologous to
an alternating one.

## Main results

* `TauCeti.isConnectingCocycle_kummerValue`: the Kummer value gives the cocycle
  `(σ, τ) ↦ ζ ^ (-t σ * s τ)`, at every order.
* `TauCeti.isConnectingCocycle_kummerValue_of_odd`: at odd orders it gives the alternating cocycle
  `(σ, τ) ↦ ζ ^ ((s σ * t τ - s τ * t σ) / 2)`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Lemma 2.3 and
  Proposition 2.5.
-/

public section

open Finset Additive Polynomial

namespace TauCeti

section Period

variable {E : Type*} [Field E] {n : ℕ} {ζ x w : E}

/-- The quotient `∏ k < m, (1 - ζ ^ k * x) / w ^ m` by which `D_ζ(ζ ^ m * x)` differs from `D_ζ(x)`,
up to an `n`-th power. -/
private noncomputable def kummerPeriod (ζ x w : E) (m : ℕ) : E :=
  (∏ k ∈ range m, (1 - ζ ^ k * x)) / w ^ m

/-- The product over `k < a + b` splits at `a`. -/
private theorem kummerPeriod_add (a b : ℕ) :
    kummerPeriod ζ x w (a + b) = kummerPeriod ζ x w a * kummerPeriod ζ (ζ ^ a * x) w b := by
  rw [kummerPeriod, kummerPeriod, kummerPeriod, prod_range_add, pow_add, mul_div_mul_comm]
  congr 2
  exact prod_congr rfl fun k _ ↦ by ring

/-- A full period of the product is `1 - x ^ n = w ^ n`, so `kummerPeriod` has period `n`. -/
private theorem kummerPeriod_add_self (hζ : IsPrimitiveRoot ζ n) (hw : w ^ n = 1 - x ^ n)
    (hw0 : w ≠ 0) (m : ℕ) : kummerPeriod ζ x w (m + n) = kummerPeriod ζ x w m := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [add_zero]
  have h := congrArg (eval 1) (X_pow_sub_C_eq_prod hζ hn (α := ζ ^ m * x) (a := x ^ n)
    (pow_mul_pow_eq_pow_of_pow_eq_one hζ.pow_eq_one m x))
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at h
  rw [kummerPeriod_add, show kummerPeriod ζ (ζ ^ m * x) w n = 1 by
    rw [kummerPeriod, ← h, ← hw, div_self (pow_ne_zero _ hw0)], mul_one]

private theorem kummerPeriod_mod (hζ : IsPrimitiveRoot ζ n) (hw : w ^ n = 1 - x ^ n)
    (hw0 : w ≠ 0) (m : ℕ) : kummerPeriod ζ x w m = kummerPeriod ζ x w (m % n) := by
  conv_lhs => rw [← Nat.mod_add_div m n]
  induction m / n with
  | zero => rw [mul_zero, add_zero]
  | succ q ih => rw [mul_add_one, ← add_assoc, kummerPeriod_add_self hζ hw hw0, ih]

/-- An `n`-th root of `1 - x ^ n` is nonzero when `x ^ n ≠ 1`. -/
private theorem ne_zero_of_pow_eq_one_sub [NeZero n] (hX : x ^ n ≠ 1) (hw : w ^ n = 1 - x ^ n) :
    w ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne n), eq_comm, sub_eq_zero] at hw
  exact hX hw.symm

private theorem kummerPeriod_ne_zero (hζ : ζ ^ n = 1) (hX : x ^ n ≠ 1) (hw0 : w ≠ 0) (m : ℕ) :
    kummerPeriod ζ x w m ≠ 0 :=
  div_ne_zero (prod_ne_zero_iff.2 fun k _ ↦ sub_ne_zero.2 fun h ↦ hX <| by
    rw [← pow_mul_pow_eq_pow_of_pow_eq_one hζ k x, ← h, one_pow]) (pow_ne_zero _ hw0)

/-- Ring homomorphisms commute with `kummerPeriod`. -/
private theorem map_kummerPeriod {E' : Type*} [Field E'] (f : E →+* E') (m : ℕ) :
    f (kummerPeriod ζ x w m) = kummerPeriod (f ζ) (f x) (f w) m := by
  simp [kummerPeriod, map_prod]

private theorem kummerPeriod_mul_right (c : E) (m : ℕ) :
    kummerPeriod ζ x (c * w) m = kummerPeriod ζ x w m / c ^ m := by
  rw [kummerPeriod, kummerPeriod, mul_pow, div_div, mul_comm (c ^ m)]

/-- Quasi-periodicity of the cyclic dilogarithm in terms of `kummerPeriod`. -/
private theorem cyclicDilog_pow_mul (hζ : IsPrimitiveRoot ζ n) (hw : w ^ n = 1 - x ^ n)
    (hw0 : w ≠ 0) (m : ℕ) :
    cyclicDilog n ζ (ζ ^ m * x) = cyclicDilog n ζ x * kummerPeriod ζ x w m ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cyclicDilog_eq_prod]
  have hq := cyclicDilog_quasiPeriodicity hζ hn m x
  rw [kummerPeriod, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hw0)),
    ← pow_mul, mul_comm m n, pow_mul, hw, mul_comm]
  exact hq

end Period

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {n : ℕ} [NeZero n] {ζ : Lˣ}

private theorem algebraMap_rootHom (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) :
    algebraMap L E ((hζ.rootHom k).toMul : Lˣ) = algebraMap L E ζ ^ k.val := by
  rw [← ZMod.natCast_zmod_val k, hζ.rootHom_natCast, toMul_nsmul, toMul_ofMul,
    Units.val_pow_eq_pow_val, map_pow, ZMod.val_natCast_of_lt (ZMod.val_lt k)]

/-- If every `σ` multiplies `y ≠ 0` by `ζ ^ u σ`, then `u` is additive. -/
private theorem map_mul_of_apply_eq (hζ : IsPrimitiveRoot ζ n) {y : E} (hy : y ≠ 0)
    {u : Gal(E/L) → ZMod n} (hu : ∀ σ, σ y = algebraMap L E ((hζ.rootHom (u σ)).toMul : Lˣ) * y)
    (σ τ : Gal(E/L)) : u (σ * τ) = u σ + u τ := by
  have hζE : IsPrimitiveRoot (algebraMap L E ζ) n := hζ.algebraMap_units
  simp only [algebraMap_rootHom hζ] at hu
  have h := hu (σ * τ)
  rw [AlgEquiv.mul_apply, hu τ, map_mul, map_pow, AlgEquiv.commutes, hu σ, ← mul_assoc,
    ← pow_add, mul_left_inj' hy, hζE.pow_eq_pow_iff_natCast_eq (NeZero.ne n)] at h
  simpa [add_comm] using h.symm

/-- **The connecting cocycle of a Kummer value.** Let `ζ ∈ L` be a primitive `n`-th root of unity
and let `x, w ∈ E` with `x ≠ 0` and `w ^ n = 1 - x ^ n ≠ 0`. If `σ x = ζ ^ s σ * x` and
`σ w = ζ ^ t σ * w` for `σ ∈ Gal(E/L)`, with `s` locally constant, the Kummer value `P_ζ(x)` gives
the cocycle `(σ, τ) ↦ ζ ^ (-t σ * s τ)`. -/
theorem isConnectingCocycle_kummerValue (hζ : IsPrimitiveRoot ζ n) {x w : E} (hx0 : x ≠ 0)
    (hX : x ^ n ≠ 1) (hw : w ^ n = 1 - x ^ n) {s t : Gal(E/L) → ZMod n} (hs : IsLocallyConstant s)
    (hsx : ∀ σ, σ x = algebraMap L E ((hζ.rootHom (s σ)).toMul : Lˣ) * x)
    (htw : ∀ σ, σ w = algebraMap L E ((hζ.rootHom (t σ)).toMul : Lˣ) * w) :
    IsConnectingCocycle n (kummerValue n (algebraMap L E ζ) x)
      fun σ τ ↦ (hζ.rootHom (-(t σ * s τ))).toMul := by
  have hζE : IsPrimitiveRoot (algebraMap L E ζ) n := hζ.algebraMap_units
  have hw0 : w ≠ 0 := ne_zero_of_pow_eq_one_sub hX hw
  have hs' := map_mul_of_apply_eq hζ hx0 hsx
  simp only [algebraMap_rootHom hζ] at hsx htw
  have hD1 := cyclicDilog_one_ne_zero hζE
  have hDx := cyclicDilog_ne_zero hζE.pow_eq_one hX
  refine isConnectingCocycle_iff.2 ⟨Units.mk0 _ (div_ne_zero hDx hD1),
    fun σ ↦ Units.mk0 _ (kummerPeriod_ne_zero hζE.pow_eq_one hX hw0 (s σ).val),
    hs.comp fun k : ZMod n ↦ Units.mk0 _ (kummerPeriod_ne_zero hζE.pow_eq_one hX hw0 k.val),
    (kummerValue_eq_powerClassHom_mk0 hDx hD1).symm, fun σ ↦ Units.ext ?_,
    fun σ τ ↦ Units.ext ?_⟩
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [AlgEquiv.smul_units_def, Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass, map_div₀,
      map_cyclicDilog, map_cyclicDilog, AlgEquiv.commutes, map_one, hsx,
      cyclicDilog_pow_mul hζE hw hw0, div_mul_eq_mul_div]
  · simp only [Units.val_mul, Units.val_mk0, AlgEquiv.smul_units_def, Units.coe_map,
      MonoidHom.coe_ofClass, algebraMap_rootHom hζ]
    have h1 : algebraMap L E ζ ^ (-(t σ * s τ)).val * (algebraMap L E ζ ^ (t σ).val) ^ (s τ).val =
        1 := by
      rw [← pow_mul, ← pow_add, hζE.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
    rw [show σ (kummerPeriod _ x w (s τ).val) = _ from map_kummerPeriod (σ : E →+* E) _,
      RingHom.coe_coe, AlgEquiv.commutes, hsx, htw, kummerPeriod_mul_right, ← mul_div_assoc,
      ← kummerPeriod_add, kummerPeriod_mod hζE hw hw0, hs', ZMod.val_add, div_eq_iff
      (pow_ne_zero _ (pow_ne_zero _ (hζE.ne_zero (NeZero.ne n)))), mul_assoc, h1, mul_one]

/-- **The connecting cocycle of a Kummer value, at odd order.** In the situation of
`TauCeti.isConnectingCocycle_kummerValue`, let `n` be odd and `t` locally constant too. Then the
Kummer value `P_ζ(x)` gives the cocycle `(σ, τ) ↦ ζ ^ ((s σ * t τ - s τ * t σ) / 2)`, which is
alternating in `σ` and `τ`. -/
theorem isConnectingCocycle_kummerValue_of_odd (hn : Odd n) (hζ : IsPrimitiveRoot ζ n) {x w : E}
    (hx0 : x ≠ 0) (hX : x ^ n ≠ 1) (hw : w ^ n = 1 - x ^ n) {s t : Gal(E/L) → ZMod n}
    (hs : IsLocallyConstant s) (ht : IsLocallyConstant t)
    (hsx : ∀ σ, σ x = algebraMap L E ((hζ.rootHom (s σ)).toMul : Lˣ) * x)
    (htw : ∀ σ, σ w = algebraMap L E ((hζ.rootHom (t σ)).toMul : Lˣ) * w) :
    IsConnectingCocycle n (kummerValue n (algebraMap L E ζ) x)
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * (s σ * t τ - s τ * t σ))).toMul := by
  have hw0 : w ≠ 0 := ne_zero_of_pow_eq_one_sub hX hw
  have hs' := map_mul_of_apply_eq hζ hx0 hsx
  have ht' := map_mul_of_apply_eq hζ hw0 htw
  have h2 : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_two_iff.2 hn)
  convert (isConnectingCocycle_kummerValue hζ hx0 hX hw hs hsx htw).mul_coboundary
    (w := fun σ ↦ (hζ.rootHom (-(2⁻¹ * (s σ * t σ)))).toMul)
    (hs.comp₂ ht fun a b ↦ (hζ.rootHom (-(2⁻¹ * (a * b)))).toMul)
    (fun σ ↦ by rw [← toMul_nsmul, hζ.nsmul_rootHom, toMul_zero]) using 1
  funext σ τ
  refine ofMul.injective ?_
  simp only [ofMul_mul, ofMul_div, ofMul_toMul, ← map_add, ← map_sub, hs', ht']
  congr 1
  linear_combination -(s τ * t σ) * h2

end TauCeti
