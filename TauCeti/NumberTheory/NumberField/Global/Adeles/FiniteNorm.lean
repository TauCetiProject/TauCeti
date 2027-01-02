/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# The norm on the finite adele ring is multiplicative

Mathlib's norm on the finite adele ring `𝔸_f` of a Dedekind domain `R` with finite quotients and
fraction field `K` is the product `‖x‖ = ∏_v ‖x_v‖` of the local norms when `x` is a unit, and `0`
otherwise (`NumberField.FiniteAdeleRing.norm_def`). A product of finite adeles is a unit exactly
when both factors are, and on units the product is a finite one, so the norm is multiplicative on
all of `𝔸_f` and sends `1` to `1`. Since `‖u‖ ‖u⁻¹‖ = ‖1‖ = 1` for a unit `u`, a finite adele is
a unit exactly when its norm is nonzero.

The norms of the components of a finite idele `t` also describe its fractional ideal: its elements
are the `a ∈ K` with `‖a‖_v ≤ ‖t_v‖` for every `v`, and its absolute norm is `(∏_v ‖t_v‖)⁻¹`.

Let `R` be finitely generated over `ℤ` as a module and of characteristic zero, for instance the ring
of integers of a number field, or `ℤ` itself. The norm of the image of `x ∈ K` in `𝔸_f` is then
`|N_{K/ℚ} x|⁻¹`, for every `x`. For `x ≠ 0` this is the formula above for the absolute norm, applied
to the principal fractional ideal `x R`, and at `x = 0` both sides vanish. For a rational number `q`
it reads `|q|^{-[K : ℚ]}`. Mathlib has the case of `x ≠ 0` and the ring of integers of a number
field (`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`).

## Main results

* `NumberField.FiniteAdeleRing.instNormMulClass`: `‖x * y‖ = ‖x‖ * ‖y‖` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.instNormOneClass`: `‖1‖ = 1` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.isUnit_iff_norm_ne_zero`,
  `NumberField.FiniteAdeleRing.norm_pos_iff`: a finite adele is a unit exactly when its norm is
  nonzero, equivalently positive.
* `NumberField.FiniteAdeleRing.finprod_norm_units_pos`: `0 < ∏ᶠ v, ‖t_v‖` for a finite idele `t`.
* `NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_finprod_norm`: the fractional ideal
  of a finite idele `t` has absolute norm `(∏ᶠ v, ‖t_v‖)⁻¹`. In terms of the norm on `𝔸_f` this is
  `NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_norm`.
* `NumberField.FiniteAdeleRing.norm_eq_one_of_mem_integralUnits`: a finite idele that is a unit at
  every finite place has norm `1`.
* `NumberField.FiniteAdeleRing.continuous_norm_units`: the norm is continuous on the finite ideles.
* `NumberField.FiniteAdeleRing.mem_finiteAdelicIdeal_iff_forall_norm_le`: a finite adele `x` lies in
  the adelic extension of the fractional ideal of `t` exactly when `‖x_v‖ ≤ ‖t_v‖` at every finite
  place `v`.
* `NumberField.FiniteAdeleRing.mem_toFractionalIdeal_iff_forall_norm_le`: `a` lies in the
  fractional ideal of `t` exactly when `‖a‖_v ≤ ‖t_v‖` at every finite place `v`.
* `NumberField.FiniteAdeleRing.norm_zero`, `NumberField.FiniteAdeleRing.norm_neg`,
  `NumberField.FiniteAdeleRing.norm_pow`, `NumberField.FiniteAdeleRing.norm_prod`: the norm of `0`,
  of `-x`, of `x ^ n` and of a finite product. Mathlib's root lemmas of these names need a
  seminormed ring, which `𝔸_f` is not.
* `NumberField.FiniteAdeleRing.norm_algebraMap_eq_inv_abs_norm`: `‖x‖ = |N_{K/ℚ} x|⁻¹` for every
  `x ∈ K`, if `R` is finitely generated over `ℤ` as a module and of characteristic zero.
* `NumberField.FiniteAdeleRing.norm_algebraMap_ratCast`,
  `NumberField.FiniteAdeleRing.norm_intCast`, `NumberField.FiniteAdeleRing.norm_natCast`,
  `NumberField.FiniteAdeleRing.norm_ofNat`: the norm of a rational number, an integer, a natural
  number or a numeral `q` is `|q|^{-[K : ℚ]}`, under the same hypothesis on `R`.
* `NumberField.FiniteAdeleRing.norm_algebraMap_int_rat`: `‖q‖ = |q|⁻¹` for the finite adeles of `ℚ`
  over `ℤ`.

## Attribution

The proof of `absNorm_toFractionalIdeal_eq_inv_finprod_norm` is adapted from
https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped AdeleRing nonZeroDivisors

section Dedekind

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The norm on the finite adele ring is multiplicative. -/
instance instNormMulClass : NormMulClass 𝔸ᶠ[R, K] where
  norm_mul x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · rw [norm_eq_finprod_of_isUnit (hx.mul hy), norm_eq_finprod_of_isUnit hx,
          norm_eq_finprod_of_isUnit hy,
          ← finprod_mul_distrib (by exact hasFiniteMulSupport_norm hx.unit)
            (by exact hasFiniteMulSupport_norm hy.unit)]
        exact finprod_congr fun v ↦ by rw [FiniteAdeleRing.mul_apply, norm_mul]
      · rw [norm_eq_zero_of_not_isUnit fun h ↦ hy (isUnit_of_mul_isUnit_right h),
          norm_eq_zero_of_not_isUnit hy, mul_zero]
    · rw [norm_eq_zero_of_not_isUnit fun h ↦ hx (isUnit_of_mul_isUnit_left h),
        norm_eq_zero_of_not_isUnit hx, zero_mul]

/-- The norm of `1` in the finite adele ring is `1`. -/
instance instNormOneClass : NormOneClass 𝔸ᶠ[R, K] where
  norm_one := by
    rw [norm_eq_finprod_of_isUnit isUnit_one]
    simp only [FiniteAdeleRing.one_apply, norm_one, finprod_one]

/-- The norm on the finite adele ring is nonnegative. -/
protected theorem norm_nonneg (x : 𝔸ᶠ[R, K]) : 0 ≤ ‖x‖ := by
  by_cases hx : IsUnit x
  · rw [norm_eq_finprod_of_isUnit hx]
    exact finprod_nonneg fun v ↦ norm_nonneg (x v)
  · rw [norm_eq_zero_of_not_isUnit hx]

/-- A finite adele is a unit exactly when its norm is nonzero. -/
theorem isUnit_iff_norm_ne_zero {x : 𝔸ᶠ[R, K]} : IsUnit x ↔ ‖x‖ ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h ↦ ?_, fun h ↦ ?_⟩
  · have hu1 := congrArg norm u.mul_inv
    rw [norm_mul, hu, h, zero_mul, norm_one] at hu1
    exact zero_ne_one hu1
  · by_contra hx
    exact h (norm_eq_zero_of_not_isUnit hx)

/-- A finite adele is a unit exactly when its norm is positive. -/
protected theorem norm_pos_iff {x : 𝔸ᶠ[R, K]} : 0 < ‖x‖ ↔ IsUnit x := by
  rw [isUnit_iff_norm_ne_zero, (FiniteAdeleRing.norm_nonneg x).lt_iff_ne']

/-- The product of the norms of the components of a finite idele is positive. -/
theorem finprod_norm_units_pos (t : 𝔸ᶠ[R, K]ˣ) : 0 < ∏ᶠ v, ‖(t : 𝔸ᶠ[R, K]) v‖ := by
  rw [← norm_eq_finprod_of_unit]
  exact FiniteAdeleRing.norm_pos_iff.2 t.isUnit

/-- **The absolute norm of the fractional ideal of a finite idele** `t` is `(∏ᶠ v, ‖t_v‖)⁻¹`. -/
theorem absNorm_toFractionalIdeal_eq_inv_finprod_norm (t : 𝔸ᶠ[R, K]ˣ) :
    (FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal R⁰ K) : ℝ) =
      (∏ᶠ v, ‖(t : 𝔸ᶠ[R, K]) v‖)⁻¹ := by
  have hnorm (v : HeightOneSpectrum R) :
      ‖(t : 𝔸ᶠ[R, K]) v‖ = ((Nat.card (R ⧸ v.asIdeal) : ℝ) ^ adicOrd t v)⁻¹ := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (coe_units_apply_ne_zero t v),
      adicOrd_def, zpow_neg, inv_inv, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  rw [← FractionalIdeal.finprod_zpow_count_units_eq_absNorm (toFractionalIdeal t),
    ← Rat.coe_castHom,
    map_finprod (Rat.castHom ℝ) (FractionalIdeal.hasFiniteMulSupport_zpow_count _ _),
    finprod_congr hnorm, finprod_inv_distrib, inv_inv]
  simp

/-- **Membership in the adelic ideal of a finite idele, through norms.** A finite adele `x` lies in
the finite adelic extension of the fractional ideal of the finite idele `t` exactly when
`‖x_v‖ ≤ ‖t_v‖` at every finite place `v`. -/
theorem mem_finiteAdelicIdeal_iff_forall_norm_le (t : 𝔸ᶠ[R, K]ˣ) {x : 𝔸ᶠ[R, K]} :
    x ∈ finiteAdelicIdeal (toFractionalIdeal t) ↔
      ∀ v : HeightOneSpectrum R, ‖x v‖ ≤ ‖(t : 𝔸ᶠ[R, K]) v‖ := by
  rw [mem_finiteAdelicIdeal_iff t rfl, mem_integralAdeles]
  refine forall_congr' fun v ↦ ?_
  have ht : 0 < ‖(t : 𝔸ᶠ[R, K]) v‖ := norm_pos_iff.2 (coe_units_apply_ne_zero t v)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff,
    IsDedekindDomain.FiniteAdeleRing.mul_apply, coe_units_inv_apply, norm_mul, norm_inv,
    inv_mul_le_iff₀ ht, mul_one]

/-- **Membership in the fractional ideal of a finite idele, through norms.** An element `a` of `K`
lies in the fractional ideal of the finite idele `t` exactly when `‖a‖_v ≤ ‖t_v‖` in the
completion at every finite place `v`. -/
theorem mem_toFractionalIdeal_iff_forall_norm_le (t : 𝔸ᶠ[R, K]ˣ) {a : K} :
    a ∈ (toFractionalIdeal t : FractionalIdeal R⁰ K) ↔
      ∀ v : HeightOneSpectrum R, ‖(a : v.adicCompletion K)‖ ≤ ‖(t : 𝔸ᶠ[R, K]) v‖ := by
  simp_rw [← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff_forall_norm_le,
    algebraMap_apply]

/-- The norm of `0` in a nontrivial finite adele ring is `0`. -/
@[simp]
protected theorem norm_zero [Nontrivial 𝔸ᶠ[R, K]] : ‖(0 : 𝔸ᶠ[R, K])‖ = 0 :=
  norm_eq_zero_of_not_isUnit not_isUnit_zero

/-- The norm on the finite adele ring is invariant under negation. -/
@[simp]
protected theorem norm_neg (x : 𝔸ᶠ[R, K]) : ‖-x‖ = ‖x‖ := by
  by_cases hx : IsUnit x
  · rw [norm_eq_finprod_of_isUnit hx.neg, norm_eq_finprod_of_isUnit hx]
    exact finprod_congr fun v ↦ by rw [FiniteAdeleRing.neg_apply, norm_neg]
  · rw [norm_eq_zero_of_not_isUnit hx,
      norm_eq_zero_of_not_isUnit (by rwa [IsUnit.neg_iff])]

/-- The norm of a power of a finite adele is the power of its norm. -/
@[simp]
protected theorem norm_pow (x : 𝔸ᶠ[R, K]) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one]
  | succ n ih => rw [pow_succ, pow_succ, norm_mul, ih]

/-- The norm of a finite product of finite adeles is the product of their norms. -/
@[simp]
protected theorem norm_prod {ι : Type*} (s : Finset ι) (f : ι → 𝔸ᶠ[R, K]) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, norm_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, norm_mul, ih]

/-- **The absolute norm of the fractional ideal of a finite idele** is the inverse of the norm of
the idele. -/
theorem absNorm_toFractionalIdeal_eq_inv_norm (t : 𝔸ᶠ[R, K]ˣ) :
    (FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal R⁰ K) : ℝ) =
      ‖(t : 𝔸ᶠ[R, K])‖⁻¹ := by
  rw [absNorm_toFractionalIdeal_eq_inv_finprod_norm, norm_eq_finprod_of_unit]

/-- A finite idele that is a unit at every finite place has norm `1`. -/
theorem norm_eq_one_of_mem_integralUnits {t : 𝔸ᶠ[R, K]ˣ} (ht : t ∈ integralUnits R K) :
    ‖(t : 𝔸ᶠ[R, K])‖ = 1 := by
  rw [← inv_inj, ← absNorm_toFractionalIdeal_eq_inv_norm,
    MonoidHom.mem_ker.1 (ker_toFractionalIdeal (R := R) (K := K) ▸ ht)]
  simp

/-- The norm is continuous on the finite ideles. -/
theorem continuous_norm_units : Continuous fun t : 𝔸ᶠ[R, K]ˣ ↦ ‖(t : 𝔸ᶠ[R, K])‖ := by
  let φ : 𝔸ᶠ[R, K]ˣ →* ℝ :=
    { toFun := fun t ↦ ‖(t : 𝔸ᶠ[R, K])‖
      map_one' := by simp
      map_mul' := fun s t ↦ by simp }
  -- It is constant on the open subgroup of the ideles that are units at every place.
  refine continuous_of_continuousAt_one φ <| (continuousAt_const (y := (1 : ℝ))).congr ?_
  filter_upwards [(TauCeti.isOpen_integralUnits R K).mem_nhds (one_mem _)] with t ht
  exact (norm_eq_one_of_mem_integralUnits ht).symm

/-- **The product formula.** Let `R` be a Dedekind domain of characteristic zero that is finitely
generated over `ℤ` as a module, for instance the ring of integers of a number field. The norm of the
image of `x ∈ K` in the finite adeles is `|N_{K/ℚ} x|⁻¹`. Unlike
`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`, this includes `x = 0`, where both sides are
`0`. -/
theorem norm_algebraMap_eq_inv_abs_norm [Module.Finite ℤ R] [Algebra ℚ K] (x : K) :
    ‖algebraMap K 𝔸ᶠ[R, K] x‖ = |Algebra.norm ℚ x|⁻¹ := by
  have : CharZero K := algebraRat.charZero K
  have : CharZero R := (algebraMap R K).charZero
  have : Module.Free ℤ R := inferInstance
  rcases eq_or_ne x 0 with rfl | hx
  · have hR : ¬ IsField R := fun h ↦ Int.not_isField <|
      isField_of_isIntegral_of_isField (S := R) (FaithfulSMul.algebraMap_injective ℤ R) h
    have : Nontrivial 𝔸ᶠ[R, K] := (algebraMap_injective (R := R) K hR).nontrivial
    have h0 : |Algebra.norm ℚ (0 : K)| = 0 := by
      rw [← FractionalIdeal.absNorm_span_singleton R, map_zero, map_zero]
    rw [map_zero, FiniteAdeleRing.norm_zero, h0, inv_zero, Rat.cast_zero]
  · have h := absNorm_toFractionalIdeal_eq_inv_norm (unitEmbedding R K (Units.mk0 x hx))
    rw [toFractionalIdeal_unitEmbedding, unitEmbedding_apply, Units.val_mk0] at h
    rw [← inv_inj, ← h]
    simp

variable [Module.Finite ℤ R] [Algebra ℚ K]

/-- The norm of a rational number `q` in the finite adeles of `K` is `|q|^{-[K : ℚ]}`. -/
@[simp]
theorem norm_algebraMap_ratCast (q : ℚ) :
    ‖algebraMap K 𝔸ᶠ[R, K] q‖ = (|(q : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  rw [norm_algebraMap_eq_inv_abs_norm, ← map_ratCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  simp

/-- The norm of an integer `m` in the finite adeles of `K` is `|m|^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_intCast (m : ℤ) :
    ‖(m : 𝔸ᶠ[R, K])‖ = (|(m : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  simpa using norm_algebraMap_ratCast (R := R) (K := K) m

/-- The norm of a natural number `n` in the finite adeles of `K` is `n^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_natCast (n : ℕ) :
    ‖(n : 𝔸ᶠ[R, K])‖ = ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  simpa using FiniteAdeleRing.norm_intCast (R := R) (K := K) n

/-- The norm of a numeral `n` in the finite adeles of `K` is `n^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_ofNat (n : ℕ) [n.AtLeastTwo] :
    ‖(ofNat(n) : 𝔸ᶠ[R, K])‖ = ((ofNat(n) : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  simpa only [Nat.cast_ofNat] using FiniteAdeleRing.norm_natCast (R := R) (K := K) ofNat(n)

end Dedekind

/-- The norm of a rational number `q` in the finite adeles of `ℚ` over `ℤ` is `|q|⁻¹`. This is
`NumberField.FiniteAdeleRing.norm_algebraMap_ratCast` for `K = ℚ`, where `simp` removes the cast of
`q` to `K`. -/
@[simp]
theorem norm_algebraMap_int_rat (q : ℚ) : ‖algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] q‖ = |(q : ℝ)|⁻¹ := by
  simpa using norm_algebraMap_ratCast (R := ℤ) (K := ℚ) q

end NumberField.FiniteAdeleRing
