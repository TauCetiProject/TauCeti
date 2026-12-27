/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.KummerValue
public import TauCeti.FieldTheory.Kummer.Exponent
public import TauCeti.FieldTheory.Kummer.PowerClassDescent
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.Data.Nat.Periodic
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Ring.QPochhammer.CyclicHypergeom
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The connecting cocycle of a Kummer value

Let `ζ ∈ L` be a primitive `n`-th root of unity, let `X ∈ L` with `X ≠ 0` and `1 - X ≠ 0`, and let
`E/L` be an extension containing `n`-th roots `x` of `X` and `w` of `1 - X`. The automorphisms
`σ ∈ Gal(E/L)` act by `σ x = ζ ^ s σ * x` and `σ w = ζ ^ t σ * w` for some `s σ, t σ ∈ ℤ/n`. The
functions `s` and `t` are locally constant, since `x` and `w` are algebraic over `L`. The theorems
below do not mention `X`: they take these formulas, and the local constancy they need, as
hypotheses. They also hold for `X = 0` and `X = 1`, where the Kummer value comes from `L` and the
cocycles are trivial.

The Kummer value `P_ζ(x)`, the class of `D_ζ(x) / D_ζ(1)` in `Eˣ ⧸ (Eˣ) ^ n`
(`TauCeti.kummerValue`), is fixed by `Gal(E/L)`, and the quasi-periodicity of the cyclic dilogarithm
says by how much a representative moves: `σ D_ζ(x) = D_ζ(ζ ^ s σ * x) = D_ζ(x) * v σ ^ n` with

`v σ = (∏ k < s σ, (1 - ζ ^ k * x)) / w ^ s σ`.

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

* `TauCeti.isConnectingCocycle_kummerValue`: if `s` is locally constant, the Kummer value gives the
  cocycle `(σ, τ) ↦ ζ ^ (-t σ * s τ)`, at every order.
* `TauCeti.isConnectingCocycle_kummerValue_of_odd`: if `s` and `t` are locally constant, at odd
  orders it gives the alternating cocycle `(σ, τ) ↦ ζ ^ ((s σ * t τ - s τ * t σ) / 2)`.
* `TauCeti.isConnectingCocycle_kummerValueOfPow`: for units `u + v = 1` of a ring `F` whose units
  have `n`-th roots in `E`, the Kummer value at `u` gives, at odd orders, the cocycle
  `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(u ∧ v) / 2)` of the pairing `IsPrimitiveRoot.kummerExteriorPairing`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Lemma 2.3 and
  Proposition 2.5.
-/

public section

open Finset Additive

namespace TauCeti

section Period

variable {E : Type*} [Field E] {n : ℕ} {ζ x w : E}

/-- The quotient `(∏ k < m, (1 - ζ ^ k * x)) / w ^ m`, whose `n`-th power is the ratio
`D_ζ(ζ ^ m * x) / D_ζ(x)` when `w ^ n = 1 - x ^ n ≠ 0`. The numerator is the finite
q-Pochhammer product `(x; ζ)_m`. -/
private noncomputable def kummerPeriod (ζ x w : E) (m : ℕ) : E :=
  qPochhammer x ζ m / w ^ m

/-- The product over `k < a + b` splits at `a`. -/
private theorem kummerPeriod_add (a b : ℕ) :
    kummerPeriod ζ x w (a + b) = kummerPeriod ζ x w a * kummerPeriod ζ (ζ ^ a * x) w b := by
  rw [kummerPeriod, kummerPeriod, kummerPeriod, qPochhammer_add, pow_add, mul_div_mul_comm,
    mul_comm x]

/-- A full period of the product is `1 - x ^ n = w ^ n`, so `kummerPeriod` has period `n`. -/
private theorem periodic_kummerPeriod (hζ : IsPrimitiveRoot ζ n) (hw : w ^ n = 1 - x ^ n)
    (hw0 : w ≠ 0) : Function.Periodic (kummerPeriod ζ x w) n := fun m ↦ by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [add_zero]
  rw [kummerPeriod_add, kummerPeriod.eq_1 _ (_ * _), hζ.qPochhammer_eq_one_sub_pow hn,
    pow_mul_pow_eq_pow_of_pow_eq_one hζ.pow_eq_one, ← hw, div_self (pow_ne_zero _ hw0), mul_one]

/-- Ring homomorphisms commute with `kummerPeriod`. -/
private theorem map_kummerPeriod {E' G : Type*} [Field E'] [FunLike G E E'] [RingHomClass G E E']
    (f : G) (m : ℕ) : f (kummerPeriod ζ x w m) = kummerPeriod (f ζ) (f x) (f w) m := by
  simp [kummerPeriod, map_qPochhammer]

private theorem kummerPeriod_mul_right (c : E) (m : ℕ) :
    kummerPeriod ζ x (c * w) m = kummerPeriod ζ x w m / c ^ m := by
  rw [kummerPeriod, kummerPeriod, mul_pow, div_div, mul_comm (c ^ m)]

/-- The cocycle identity of `kummerPeriod`, for exponents in `ℤ/n`: moving `x` by `ζ ^ k` and `w` by
`ζ ^ m` in the second factor turns the product into the value at `k + l`, up to `ζ ^ (-(m * l))`. -/
private theorem kummerPeriod_val_mul (hζ : IsPrimitiveRoot ζ n)
    (hw : w ^ n = 1 - x ^ n) (hw0 : w ≠ 0) (k l m : ZMod n) :
    kummerPeriod ζ x w k.val * kummerPeriod ζ (ζ ^ k.val * x) (ζ ^ m.val * w) l.val =
      kummerPeriod ζ x w (k + l).val * ζ ^ (-(m * l)).val := by
  have : NeZero n := ⟨by rintro rfl; simp at hw⟩
  have h : ζ ^ (-(m * l)).val * (ζ ^ m.val) ^ l.val = 1 := by
    rw [← pow_mul, ← pow_add, hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    simp
  have h0 : (ζ ^ m.val) ^ l.val ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne n)))
  rw [kummerPeriod_mul_right, ← mul_div_assoc, ← kummerPeriod_add,
    ← (periodic_kummerPeriod hζ hw hw0).map_mod_nat, ← ZMod.val_add, div_eq_iff h0,
    mul_assoc, h, mul_one]

/-- Quasi-periodicity of the cyclic dilogarithm in terms of `kummerPeriod`. -/
private theorem cyclicDilog_pow_mul (hζ : IsPrimitiveRoot ζ n) (hw : w ^ n = 1 - x ^ n)
    (hw0 : w ≠ 0) (m : ℕ) :
    cyclicDilog n ζ (ζ ^ m * x) = cyclicDilog n ζ x * kummerPeriod ζ x w m ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cyclicDilog_eq_prod]
  have hq := cyclicDilog_quasiPeriodicity hζ hn m x
  have hx : ∏ k ∈ range m, (1 - ζ ^ k * x) = qPochhammer x ζ m := by
    rw [qPochhammer_def]
    exact prod_congr rfl fun k _ ↦ by rw [mul_comm x]
  rw [hx, ← hw, pow_right_comm] at hq
  rw [kummerPeriod, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hw0)), ← hq,
    mul_comm]

end Period

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {n : ℕ} [NeZero n] {ζ : Lˣ}

/-- The degenerate cases `x = 0` and `x ^ n = 1`: the Kummer value `P_ζ(x)` comes from `L`, and one
of the exponents `s` of `x` and `t` of `w` vanishes, since `w` or `x` is an `n`-th root of unity. -/
private theorem kummerValue_mem_range_and_mul_eq_zero (hζ : IsPrimitiveRoot ζ n) {x w : E}
    (hx : x = 0 ∨ x ^ n = 1) (hw : w ^ n = 1 - x ^ n) {s t : Gal(E/L) → ZMod n}
    (hsx : ∀ σ, σ x = algebraMap L E ((hζ.rootHom (s σ)).toMul : Lˣ) * x)
    (htw : ∀ σ, σ w = algebraMap L E ((hζ.rootHom (t σ)).toMul : Lˣ) * w) :
    kummerValue n (algebraMap L E ζ) x ∈
        (powerClassMap n (Units.map (algebraMap L E : L →* E))).range ∧
      ∀ σ τ, s σ * t τ = 0 := by
  have : HasEnoughRootsOfUnity L n := ⟨⟨ζ, IsPrimitiveRoot.coe_units_iff.2 hζ⟩, inferInstance⟩
  have hL {y : E} (hy : y ^ n = 1) : ∃ c : L, algebraMap L E c = y := by
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := L) (hy.trans (one_pow n).symm)
    exact ⟨c, by rw [hc, mul_one]⟩
  have h0 {y : E} (hy : y ^ n = 1) {u : Gal(E/L) → ZMod n}
      (hu : ∀ σ, σ y = algebraMap L E ((hζ.rootHom (u σ)).toMul : Lˣ) * y) (σ : Gal(E/L)) :
      u σ = 0 := by
    refine hζ.injective_map_rootHom_mul (algebraMap L E).injective
      (IsRegular.of_ne_zero (ne_zero_pow (NeZero.ne n) (hy ▸ one_ne_zero))).right ?_
    obtain ⟨c, rfl⟩ := hL hy
    simp [← hu]
  obtain ⟨c, rfl⟩ : ∃ c : L, algebraMap L E c = x := hx.elim (fun h ↦ ⟨0, by simp [h]⟩) hL
  refine ⟨⟨kummerValue n (ζ : L) c, powerClassMap_kummerValue _⟩, fun σ τ ↦ ?_⟩
  rcases hx with hx | hx
  · rw [h0 (by simpa [hx, NeZero.ne n] using hw) htw, mul_zero]
  · rw [h0 hx hsx, zero_mul]

/-- **The connecting cocycle of a Kummer value.** Let `ζ ∈ L` be a primitive `n`-th root of unity
and let `x, w ∈ E` with `w ^ n = 1 - x ^ n`. If `σ x = ζ ^ s σ * x` and `σ w = ζ ^ t σ * w` for
`σ ∈ Gal(E/L)`, with `s` locally constant, the Kummer value `P_ζ(x)` gives the cocycle
`(σ, τ) ↦ ζ ^ (-t σ * s τ)`. -/
theorem isConnectingCocycle_kummerValue (hζ : IsPrimitiveRoot ζ n) {x w : E}
    (hw : w ^ n = 1 - x ^ n) {s t : Gal(E/L) → ZMod n} (hs : IsLocallyConstant s)
    (hsx : ∀ σ, σ x = algebraMap L E ((hζ.rootHom (s σ)).toMul : Lˣ) * x)
    (htw : ∀ σ, σ w = algebraMap L E ((hζ.rootHom (t σ)).toMul : Lˣ) * w) :
    IsConnectingCocycle n (kummerValue n (algebraMap L E ζ) x)
      fun σ τ ↦ (hζ.rootHom (-(t σ * s τ))).toMul := by
  by_cases hx : x = 0 ∨ x ^ n = 1
  · obtain ⟨hr, h0⟩ := kummerValue_mem_range_and_mul_eq_zero hζ hx hw hsx htw
    simpa only [mul_comm (t _), h0, neg_zero, map_zero, toMul_zero, Pi.one_def] using
      IsConnectingCocycle.one_of_mem_range hr
  obtain ⟨hx0, hX⟩ := not_or.1 hx
  have hζE : IsPrimitiveRoot (algebraMap L E ζ) n := hζ.algebraMap_units
  have hw0 : w ≠ 0 :=
    ne_zero_of_one_sub_pow_mul_pow_eq (y := 0) hX (by simpa [NeZero.ne n] using hw)
  have hs' := hζ.apply_mul_eq_add_of_forall_apply_eq hx0 hsx
  simp only [hζ.coe_toMul_rootHom, map_pow] at hsx htw
  have hD1 := cyclicDilog_one_ne_zero hζE
  have hDx := cyclicDilog_ne_zero hζE.pow_eq_one hX
  have hk (k : ZMod n) : kummerPeriod (algebraMap L E ζ) x w k.val ≠ 0 :=
    div_ne_zero (qPochhammer_ne_zero_of_pow_ne_one hζE.pow_eq_one hX _) (pow_ne_zero _ hw0)
  refine isConnectingCocycle_iff.2 ⟨Units.mk0 _ (div_ne_zero hDx hD1),
    fun σ ↦ Units.mk0 _ (hk (s σ)),
    hs.comp fun k : ZMod n ↦ Units.mk0 _ (hk k),
    (kummerValue_eq_powerClassHom_mk0 hDx hD1).symm, fun σ ↦ Units.ext ?_,
    fun σ τ ↦ Units.ext ?_⟩
  · simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_mk0, map_div₀, map_cyclicDilog, AlgEquiv.commutes,
      map_one, hsx, cyclicDilog_pow_mul hζE hw hw0, div_mul_eq_mul_div]
  · simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_mk0, map_kummerPeriod, AlgEquiv.commutes, hsx, htw, hs', hζ.coe_toMul_rootHom,
      map_pow]
    exact kummerPeriod_val_mul hζE hw hw0 (s σ) (s τ) (t σ)

/-- **The connecting cocycle of a Kummer value, at odd order.** In the situation of
`TauCeti.isConnectingCocycle_kummerValue`, let `n` be odd and `t` locally constant too. Then the
Kummer value `P_ζ(x)` gives the cocycle `(σ, τ) ↦ ζ ^ ((s σ * t τ - s τ * t σ) / 2)`, which is
alternating in `σ` and `τ`. -/
theorem isConnectingCocycle_kummerValue_of_odd (hn : Odd n) (hζ : IsPrimitiveRoot ζ n) {x w : E}
    (hw : w ^ n = 1 - x ^ n) {s t : Gal(E/L) → ZMod n} (hs : IsLocallyConstant s)
    (ht : IsLocallyConstant t)
    (hsx : ∀ σ, σ x = algebraMap L E ((hζ.rootHom (s σ)).toMul : Lˣ) * x)
    (htw : ∀ σ, σ w = algebraMap L E ((hζ.rootHom (t σ)).toMul : Lˣ) * w) :
    IsConnectingCocycle n (kummerValue n (algebraMap L E ζ) x)
      fun σ τ ↦ (hζ.rootHom (2⁻¹ * (s σ * t τ - s τ * t σ))).toMul := by
  by_cases hx : x = 0 ∨ x ^ n = 1
  · obtain ⟨hr, h0⟩ := kummerValue_mem_range_and_mul_eq_zero hζ hx hw hsx htw
    simpa only [h0, sub_zero, mul_zero, map_zero, toMul_zero, Pi.one_def] using
      IsConnectingCocycle.one_of_mem_range hr
  obtain ⟨hx0, hX⟩ := not_or.1 hx
  have hw0 : w ≠ 0 :=
    ne_zero_of_one_sub_pow_mul_pow_eq (y := 0) hX (by simpa [NeZero.ne n] using hw)
  have hs' := hζ.apply_mul_eq_add_of_forall_apply_eq hx0 hsx
  have ht' := hζ.apply_mul_eq_add_of_forall_apply_eq hw0 htw
  have h2 : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_two_iff.2 hn)
  convert (isConnectingCocycle_kummerValue hζ hw hs hsx htw).mul_coboundary
    (w := fun σ ↦ (hζ.rootHom (-(2⁻¹ * (s σ * t σ)))).toMul)
    (hs.comp₂ ht fun a b ↦ (hζ.rootHom (-(2⁻¹ * (a * b)))).toMul)
    (fun σ ↦ by rw [← toMul_nsmul, hζ.nsmul_rootHom, toMul_zero]) using 1
  funext σ τ
  refine ofMul.injective ?_
  simp only [ofMul_mul, ofMul_div, ofMul_toMul, ← map_add, ← map_sub, hs', ht']
  congr 1
  linear_combination -(s τ * t σ) * h2

/-- **The connecting cocycle of a Kummer value is the cup product of its boundary.** Let `n` be odd,
`ζ ∈ L` a primitive `n`-th root of unity and `E/L` an extension in which every unit of `F` has an
`n`-th root. For units `u, v` of `F` with `u + v = 1`, the Kummer value `P_ζ(u)` gives the cocycle
`(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(u ∧ v) / 2)` of the Kummer pairing. -/
theorem isConnectingCocycle_kummerValueOfPow {F : Type*} [CommRing F] [Algebra F L]
    [Algebra F E] [IsScalarTower F L E] (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) {u v : Fˣ}
    (huv : (u : F) + v = 1) :
    IsConnectingCocycle n (kummerValueOfPow n (algebraMap L E ζ) (u : F)) fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ
        (exteriorPower.ιMulti ℤ 2 ![ofMul u, ofMul v]))).toMul := by
  have hv : (v : F) = 1 - u := eq_sub_of_add_eq' huv
  obtain ⟨x, hx⟩ := hE u u.isUnit
  obtain ⟨w, hw⟩ := hE v v.isUnit
  have hw' : w ^ n = 1 - x ^ n := by rw [hw, hx, hv, map_sub, map_one]
  rw [kummerValueOfPow_eq_kummerValue hζ.algebraMap_units.pow_eq_one hx (hv ▸ hw)]
  convert isConnectingCocycle_kummerValue_of_odd hn hζ hw'
    (hζ.isLocallyConstant_kummerExponent hE (ofMul u))
    (hζ.isLocallyConstant_kummerExponent hE (ofMul v))
    (fun σ ↦ hζ.apply_eq_rootHom_kummerExponent_mul hE σ hx)
    (fun σ ↦ hζ.apply_eq_rootHom_kummerExponent_mul hE σ hw) using 1
  funext σ τ
  rw [IsPrimitiveRoot.kummerExteriorPairing_ιMulti]

end TauCeti
