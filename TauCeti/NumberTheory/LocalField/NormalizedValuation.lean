/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import TauCeti.Data.Int.WithZero
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup

/-!
# The normalized valuation of a nonarchimedean local field

Mathlib equips a nonarchimedean local field `K` with a valuation `ValuativeRel.valuation K`
taking values in an abstract value group `ValueGroupWithZero K`, together with an order
isomorphism `IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt` of that group with `ℤᵐ⁰`.
The valuation is discrete of rank one, and the additively normalized valuation of `K` is the
associated homomorphism `Valuation.normalizedValuation`,

`normalizedValuation K : Kˣ →* Multiplicative ℤ`,

whose value at a uniformizer is `Multiplicative.ofAdd 1`. An integer is recovered from a value by
decoding with `Multiplicative.toAdd`. This file expresses `normalizedValuation K` through
`valueGroupWithZeroIsoInt`, and uses that isomorphism to define the zero-preserving extension
`normalizedValuationWithZero K : K →*₀ ℤᵐ⁰`. The associated rational-valued absolute value is

`normalizedAbsoluteValue K : AbsoluteValue K ℚ≥0`.

Its value at a nonzero `x` is `q ^ (-v_K(x))`, where `q` is the cardinality of the residue field.

## Main definitions

* `TauCeti.normalizedValuation`: the normalized valuation `v_K^×` of a nonarchimedean local
  field, as a homomorphism from the unit group to `Multiplicative ℤ`.
* `TauCeti.normalizedValuationWithZero`: its zero-preserving extension to all of the field.
* `TauCeti.normalizedValuationMod`: the normalized valuation reduced modulo `n`, as an additive
  homomorphism `Additive Kˣ →+ ZMod n`.
* `TauCeti.normalizedAbsoluteValue`: the normalized `ℚ≥0`-valued absolute value associated to
  `normalizedValuation`.

## Main results

* `TauCeti.finite_residueField_valuationSubring`: the residue field of the valuation subring of
  `valuation K` is finite.
* `TauCeti.normalizedValuation_eq_normalizedValuation_valuation`: the defining formula of
  `TauCeti.normalizedValuation`.
* `TauCeti.toAdd_normalizedValuation_eq_neg_log`: the description of the normalized valuation by
  `ValuativeRel.valuation K` and `valueGroupWithZeroIsoInt`.
* `TauCeti.normalizedValuation_surjective`: the normalized value group is all of `ℤ`.
* `TauCeti.IsNonarchimedeanLocalField.not_perfectField_of_charP`: a local field of positive
  characteristic is imperfect.
* `TauCeti.normalizedValuationMod_surjective`: every residue modulo `n` is the normalized
  valuation of a unit.
* `TauCeti.normalizedValuation_irreducible`: an irreducible element of `𝒪[K]` has normalized
  valuation `1`; that is, uniformizers are exactly where the normalization is pinned.
* `TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow` and its two one-sided forms: the
  powers of a uniformizer translate the additive normalization into `ValuativeRel.valuation`.
* `TauCeti.normalizedValuationWithZero_eq_ordFrac`: the zero-preserving normalized valuation is
  Mathlib's order-of-vanishing map `Ring.ordFrac 𝒪[K]`, which is where the discrete-valuation-ring
  API for it comes from.
* `Valuation.normalizedValuationWithZero_eq_inv_of_surjective`: the zero-preserving normalized
  valuation is the inverse of any surjective `ℤᵐ⁰`-valued valuation compatible with `K`.
* `TauCeti.normalizedValuationWithZero_eq_inv_discreteNormalization_valuation` and
  `TauCeti.intAddVal_valuation_coe_unit`: comparison of `normalizedValuationWithZero` and
  `normalizedValuation` with `(valuation K).discreteNormalization` and `(valuation K).intAddVal`.
* `TauCeti.normalizedValuation_eq_one_of_isOfFinOrder`: the normalized valuation vanishes on the
  roots of unity of `K`.
* `TauCeti.normalizedValuation_neg`: negation does not change the normalized valuation.
* `TauCeti.even_toAdd_normalizedValuation_of_isSquare`: a square has even normalized valuation.
* `TauCeti.valuation_eq_one_of_forall_exists_pow_eq`: a unit with `n`-th roots for arbitrarily
  large `n` has valuation one.
* `TauCeti.normalizedAbsoluteValue_apply_ne_zero`: the formula `|x|_K = q ^ (-v_K(x))`.
* `TauCeti.inv_normalizedAbsoluteValue_eq_zpow_mul_zpow`: for a square root `r` of `q` in a division
  semiring, `|x|_K⁻¹ = r ^ v_K(x) * r ^ v_K(x)`.
* `TauCeti.isNonarchimedean_normalizedAbsoluteValue`: the normalized absolute value satisfies the
  strong triangle inequality.
* `TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff` and
  `TauCeti.normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff`: the normalized absolute value
  orders the elements of `K` as `ValuativeRel.valuation` does.
* `TauCeti.normalizedAbsoluteValue_lt_iff_le_inv_mul`: the values of the normalized absolute value
  are discrete, so `|x|_K < |a|_K` exactly when `|x|_K ≤ q⁻¹ |a|_K`.
* `TauCeti.integer_eq_singleton_union_iUnion_setOf_normalizedAbsoluteValue_eq`: the ring of
  integers is `{0}` together with the shells `|x|_K = q ^ (-n)`, `n : ℕ`.
* `TauCeti.natCard_quotient_span_eq_inv_normalizedAbsoluteValue`: the quotient `𝒪[K] ⧸ x 𝒪[K]`
  has `|x|_K⁻¹` elements.
* `TauCeti.eq_normalizedValuation`: the kernel condition together with the uniformizer equation
  characterizes the normalized valuation among homomorphisms `Kˣ →* Multiplicative ℤ`.
* `TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one`,
  `TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg` and
  `TauCeti.dvd_iff_toAdd_normalizedValuation_le`: the normalized valuation reads off the units,
  the elements and the divisibility relation of the ring of integers.
* `TauCeti.normalizedValuation_comp_unitsMap_tower`: in a tower `M/L/K`, the normalized valuation
  of `M` on the image of `Kˣ` factors through the units map of the step `K → L`.

## Implementation notes

Mathlib's convention is multiplicative and decreasing: `valuation K π < 1` at a uniformizer `π`,
and the integers of `K` are the elements of valuation at most `1`. The additive normalization
therefore carries a minus sign. For `normalizedValuation` this sign is part of the general
definition `Valuation.normalizedValuation`, and `toAdd_normalizedValuation_eq_neg_log` is the
resulting comparison with `valueGroupWithZeroIsoInt`. For `normalizedValuationWithZero` it is the
inversion of `ℤᵐ⁰` in the definition.

The group-valued normalized valuation is defined on `Kˣ` because `Multiplicative ℤ` has no room
for the value at `0`; `normalizedValuationWithZero` supplies the corresponding map on all of `K`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §§1–2.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§3–4.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

open scoped WithZero

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The normalized valuation `v_K^×` of a nonarchimedean local field `K`: the normalized valuation
`Valuation.normalizedValuation` of the rank-one discrete valuation `ValuativeRel.valuation K`. A
uniformizer has value `Multiplicative.ofAdd 1`. For its description by the order isomorphism
`valueGroupWithZeroIsoInt` of the value group with `ℤᵐ⁰`, see
`TauCeti.toAdd_normalizedValuation_eq_neg_log`. -/
def normalizedValuation : Kˣ →* Multiplicative ℤ :=
  (valuation K).normalizedValuation

/-- The normalized valuation of a local field is the normalized valuation
`Valuation.normalizedValuation` of the rank-one discrete valuation `valuation K`. -/
theorem normalizedValuation_eq_normalizedValuation_valuation :
    normalizedValuation K = (valuation K).normalizedValuation :=
  (rfl)

variable (K) in
/-- The normalized valuation extended across zero, as a zero-preserving monoid homomorphism
from `K` to `ℤᵐ⁰`. -/
def normalizedValuationWithZero : K →*₀ ℤᵐ⁰ :=
  invMonoidWithZeroHom.comp
    ((valueGroupWithZeroIsoInt K).toMonoidWithZeroHom.comp
      (valuation K).toMonoidWithZeroHom)

/-- The residue field of the valuation subring of a nonarchimedean local field is finite. With
`Valuation.finite_residueField_discreteNormalization`, the same holds for the valuation subring of
`(valuation K).discreteNormalization`. -/
instance finite_residueField_valuationSubring :
    Finite (IsLocalRing.ResidueField (valuation K).valuationSubring) :=
  -- `𝒪[K]` and `(valuation K).valuationSubring` are the same subtype with the same ring structure.
  inferInstanceAs (Finite 𝓀[K])

/-- On a nonarchimedean local field `K`, `(valuation K).discreteNormalization` is the pushforward
of `valuation K` along `valueGroupWithZeroIsoInt K`. -/
theorem discreteNormalization_valuation_eq_map :
    (valuation K).discreteNormalization =
      (valuation K).map
        (.ofClass (valueGroupWithZeroIsoInt K) : ValueGroupWithZero K →*₀o ℤᵐ⁰) := by
  refine Valuation.eq_of_isEquiv_of_surjective (valuation K).discreteNormalization_surjective ?_ ?_
  · intro z
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective ((valueGroupWithZeroIsoInt K).symm z)
    exact ⟨x, by simp [hx]⟩
  · exact (valuation K).isEquiv_discreteNormalization.trans
      (Valuation.isEquiv_map_self_of_strictMono _
        (EquivLike.injective (valueGroupWithZeroIsoInt K))).symm

private theorem discreteNormalization_eq_maximalIdeal_valuation :
    (valuation K).discreteNormalization =
      (IsDiscreteValuationRing.maximalIdeal 𝒪[K]).valuation K := by
  have hv : Function.Surjective (valuation K).discreteNormalization :=
    (valuation K).discreteNormalization_surjective
  have : IsDiscreteValuationRing ((valuation K).discreteNormalization).valuationSubring :=
    Valuation.valuationSubring_isDiscreteValuationRing_of_surjective _ hv
  -- Both valuations are surjective and normalized, so it is enough to see that they have the
  -- same valuation subring, namely `𝒪[K]`.
  refine Valuation.eq_of_isEquiv_of_surjective hv
    (IsDedekindDomain.HeightOneSpectrum.valuation_surjective K _)
    ((Valuation.isEquiv_iff_valuationSubring ..).mpr ?_)
  refine ValuationSubring.eq_of_le_of_ne_top
    (A := ((valuation K).discreteNormalization).valuationSubring) ?_ ?_
  · intro x hx
    have hx' : x ∈ 𝒪[K] :=
      (SetLike.ext_iff.mp (Valuation.valuationSubring_discreteNormalization (valuation K)) x).mp hx
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal 𝒪[K]) (K := K) (⟨x, hx'⟩ : 𝒪[K])
  · simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance

/-- The zero-preserving normalized valuation vanishes exactly at zero. -/
theorem normalizedValuationWithZero_eq_zero_iff (x : K) :
    normalizedValuationWithZero K x = 0 ↔ x = 0 := by
  simp [normalizedValuationWithZero]

/-- On `Kˣ`, `(normalizedValuation K x).toAdd` equals
`Valuation.ord (valuation K).discreteNormalization x`.
-/
theorem toAdd_normalizedValuation_eq_ord (x : Kˣ) :
    (normalizedValuation K x).toAdd =
      Valuation.ord (valuation K).discreteNormalization (x : K) := by
  rw [normalizedValuation_eq_normalizedValuation_valuation,
    Valuation.toAdd_normalizedValuation_apply]

/-- The normalized valuation is minus the logarithm of Mathlib's multiplicative valuation
`ValuativeRel.valuation K`, transported to `ℤᵐ⁰` by `valueGroupWithZeroIsoInt`. -/
theorem toAdd_normalizedValuation_eq_neg_log (x : Kˣ) :
    (normalizedValuation K x).toAdd
      = -WithZero.log (valueGroupWithZeroIsoInt K (valuation K (x : K))) := by
  rw [toAdd_normalizedValuation_eq_ord, discreteNormalization_valuation_eq_map,
    Valuation.ord_def, Valuation.map_apply, OrderMonoidWithZeroHom.coe_ofClass]

private theorem valueGroupWithZeroIsoInt_valuation_ne_zero (x : Kˣ) :
    valueGroupWithZeroIsoInt K (valuation K (x : K)) ≠ 0 := by
  simp

/-- The translation of `toAdd_normalizedValuation_eq_neg_log` read in the other direction: Mathlib's
valuation of a unit is recovered from the normalized valuation by exponentiating its negative. -/
theorem valueGroupWithZeroIsoInt_valuation (x : Kˣ) :
    valueGroupWithZeroIsoInt K (valuation K (x : K))
      = WithZero.exp (-(normalizedValuation K x).toAdd) := by
  rw [toAdd_normalizedValuation_eq_neg_log, neg_neg,
    WithZero.exp_log (valueGroupWithZeroIsoInt_valuation_ne_zero x)]

/-- The zero-preserving normalized valuation restricts to `normalizedValuation` on `Kˣ`. -/
@[simp]
theorem normalizedValuationWithZero_coe (x : Kˣ) :
    normalizedValuationWithZero K (x : K) = (normalizedValuation K x : ℤᵐ⁰) := by
  simp [normalizedValuationWithZero, invMonoidWithZeroHom, valueGroupWithZeroIsoInt_valuation,
    WithZero.exp]

/-- The normalized valuation of a local field is the order of vanishing along `𝒪[K]`: it agrees
with Mathlib's `Ring.ordFrac`, the canonical `ℤᵐ⁰`-valued order map of a discrete valuation ring
on its fraction field. The `Ring.ordFrac` API therefore applies to `normalizedValuationWithZero`.
-/
theorem normalizedValuationWithZero_eq_ordFrac :
    normalizedValuationWithZero K = Ring.ordFrac 𝒪[K] := by
  ext x
  rw [Ring.ordFrac_eq_valuation_inv, ← discreteNormalization_eq_maximalIdeal_valuation,
    discreteNormalization_valuation_eq_map]
  simp [normalizedValuationWithZero, invMonoidWithZeroHom]

/-- The zero-preserving normalized valuation is the inverse of any surjective `ℤᵐ⁰`-valued
valuation compatible with the valuative relation of `K`. This is how a concrete discrete
valuation, such as the adic valuation of a completion, is read as the normalized one. -/
theorem _root_.Valuation.normalizedValuationWithZero_eq_inv_of_surjective
    (v : Valuation K ℤᵐ⁰) [v.Compatible]
    (hv : Function.Surjective v) (x : K) :
    normalizedValuationWithZero K x = (v x)⁻¹ := by
  have h : (valuation K).discreteNormalization x = v x :=
    DFunLike.congr_fun
      (Valuation.eq_of_isEquiv_of_surjective (valuation K).discreteNormalization_surjective hv
        ((valuation K).isEquiv_discreteNormalization.trans (ValuativeRel.isEquiv _ _))) x
  rw [← h, discreteNormalization_valuation_eq_map]
  simp [normalizedValuationWithZero, invMonoidWithZeroHom]

/-- On a nonarchimedean local field `K`, `normalizedValuationWithZero K` is the pointwise inverse
of `(valuation K).discreteNormalization`. -/
theorem normalizedValuationWithZero_eq_inv_discreteNormalization_valuation (x : K) :
    normalizedValuationWithZero K x = ((valuation K).discreteNormalization x)⁻¹ :=
  (valuation K).discreteNormalization.normalizedValuationWithZero_eq_inv_of_surjective
    (valuation K).discreteNormalization_surjective x

/-- On `Kˣ`, `(valuation K).intAddVal` agrees with `(normalizedValuation K x).toAdd`. -/
@[simp]
theorem intAddVal_valuation_coe_unit (x : Kˣ) :
    (valuation K).intAddVal (x : K) = ((normalizedValuation K x).toAdd : WithTop ℤ) := by
  rw [(valuation K).intAddVal_of_ne_zero x.ne_zero, toAdd_normalizedValuation_eq_ord]

/-- The normalized valuation vanishes exactly on the elements of valuation `1`. -/
@[simp]
theorem normalizedValuation_eq_one_iff (x : Kˣ) :
    normalizedValuation K x = 1 ↔ valuation K (x : K) = 1 := by
  rw [normalizedValuation_eq_normalizedValuation_valuation,
    Valuation.normalizedValuation_eq_one_iff]

/-- The normalized valuation vanishes on every root of unity: `Multiplicative ℤ` is torsion
free, so a unit of finite order has normalized valuation `1`. -/
theorem normalizedValuation_eq_one_of_isOfFinOrder {x : Kˣ} (hx : IsOfFinOrder x) :
    normalizedValuation K x = 1 :=
  ((normalizedValuation K).isOfFinOrder hx).eq_one'

/-- Negation does not change the normalized valuation: `-1` is a root of unity. -/
@[simp]
theorem normalizedValuation_neg (x : Kˣ) :
    normalizedValuation K (-x) = normalizedValuation K x := by
  rw [← neg_one_mul, map_mul, normalizedValuation_eq_one_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩), one_mul]

/-- A square has even normalized valuation. -/
theorem even_toAdd_normalizedValuation_of_isSquare {a : Kˣ} (ha : IsSquare a) :
    Even (normalizedValuation K a).toAdd :=
  even_toAdd_iff.mpr (ha.map (normalizedValuation K))

/-- A unit that has `n`-th roots for arbitrarily large `n` has valuation one. -/
theorem valuation_eq_one_of_forall_exists_pow_eq {a : Kˣ}
    (h : ∀ N : ℕ, ∃ n, N < n ∧ ∃ b : Kˣ, b ^ n = a) : valuation K (a : K) = 1 := by
  -- The normalized valuation of `a` is an integer divisible by arbitrarily large integers.
  rw [← normalizedValuation_eq_one_iff, ← toAdd_eq_zero]
  obtain ⟨n, hn, b, rfl⟩ := h (normalizedValuation K a).toAdd.natAbs
  rw [map_pow, toAdd_pow, nsmul_eq_mul] at hn ⊢
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_mul_right _ _) (by simpa using hn)

/-- The normalized valuation reverses the order of Mathlib's valuation. -/
theorem toAdd_normalizedValuation_le_iff_valuation_le (x y : Kˣ) :
    (normalizedValuation K x).toAdd ≤ (normalizedValuation K y).toAdd
      ↔ valuation K (y : K) ≤ valuation K (x : K) := by
  rw [toAdd_normalizedValuation_eq_neg_log, toAdd_normalizedValuation_eq_neg_log,
    neg_le_neg_iff,
    WithZero.log_le_log (valueGroupWithZeroIsoInt_valuation_ne_zero y)
      (valueGroupWithZeroIsoInt_valuation_ne_zero x),
    OrderIsoClass.map_le_map_iff]

/-- Two units have the same normalized valuation exactly when they have the same
multiplicative valuation. -/
theorem toAdd_normalizedValuation_eq_iff_valuation_eq (x y : Kˣ) :
    (normalizedValuation K x).toAdd = (normalizedValuation K y).toAdd
      ↔ valuation K (x : K) = valuation K (y : K) := by
  rw [le_antisymm_iff, le_antisymm_iff (a := valuation K (x : K)),
    toAdd_normalizedValuation_le_iff_valuation_le,
    toAdd_normalizedValuation_le_iff_valuation_le, and_comm]

/-- A uniformizer has normalized valuation `n` in its `n`-th power. -/
theorem normalizedValuation_zpow_of_eq_ofAdd_one {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) :
    normalizedValuation K (ϖ ^ n) = .ofAdd n := by
  rw [map_zpow, hϖ, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The powers of a uniformizer measure the normalized valuation: `n ≤ v_K(x)` exactly when the
multiplicative valuation of `x` is at most that of `ϖ ^ n`. -/
theorem le_toAdd_normalizedValuation_iff_valuation_le_zpow {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    n ≤ (normalizedValuation K x).toAdd ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n :=
  calc n ≤ (normalizedValuation K x).toAdd
      ↔ (normalizedValuation K (ϖ ^ n)).toAdd ≤ (normalizedValuation K x).toAdd := by
        rw [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
    _ ↔ valuation K (x : K) ≤ valuation K ((ϖ ^ n : Kˣ) : K) :=
        toAdd_normalizedValuation_le_iff_valuation_le _ _
    _ ↔ valuation K (x : K) ≤ valuation K (ϖ : K) ^ n := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- The powers of a uniformizer measure the normalized valuation, in the other direction. -/
theorem toAdd_normalizedValuation_le_iff_valuation_zpow_le {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    (normalizedValuation K x).toAdd ≤ n ↔ valuation K (ϖ : K) ^ n ≤ valuation K (x : K) :=
  calc (normalizedValuation K x).toAdd ≤ n
      ↔ (normalizedValuation K x).toAdd ≤ (normalizedValuation K (ϖ ^ n)).toAdd := by
        rw [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
    _ ↔ valuation K ((ϖ ^ n : Kˣ) : K) ≤ valuation K (x : K) :=
        toAdd_normalizedValuation_le_iff_valuation_le _ _
    _ ↔ valuation K (ϖ : K) ^ n ≤ valuation K (x : K) := by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- The normalized valuation of `x` is `n` exactly when `x` and `ϖ ^ n` have the same
multiplicative valuation. -/
theorem toAdd_normalizedValuation_eq_iff_valuation_eq_zpow {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) (x : Kˣ) :
    (normalizedValuation K x).toAdd = n ↔ valuation K (x : K) = valuation K (ϖ : K) ^ n := by
  rw [le_antisymm_iff, le_antisymm_iff (a := valuation K (x : K)),
    toAdd_normalizedValuation_le_iff_valuation_zpow_le hϖ,
    le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ, and_comm]

/-- A unit of `K` lies in the ring of integers exactly when its normalized valuation is
nonnegative. -/
theorem mem_integer_iff_toAdd_normalizedValuation_nonneg (x : Kˣ) :
    (x : K) ∈ 𝒪[K] ↔ 0 ≤ (normalizedValuation K x).toAdd := by
  rw [Valuation.mem_integer_iff, ← (valuation K).discreteNormalization_le_one_iff,
    toAdd_normalizedValuation_eq_ord]
  exact Valuation.mem_valuationSubring_iff_ord_nonneg (valuation K).discreteNormalization

/-- The normalized value group of a nonarchimedean local field is all of `ℤ`. -/
theorem normalizedValuation_surjective : Function.Surjective (normalizedValuation K) := by
  rw [normalizedValuation_eq_normalizedValuation_valuation]
  exact (valuation K).normalizedValuation_surjective

variable (K) in
/-- **A nonarchimedean local field of positive characteristic is imperfect.** -/
theorem IsNonarchimedeanLocalField.not_perfectField_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ PerfectField K := by
  intro _
  have := PerfectField.toPerfectRing (K := K) p
  -- A uniformizer is not a `p`-th power, as its normalized valuation `1` is not divisible by `p`.
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  obtain ⟨y, hy⟩ := surjective_frobenius K p ϖ
  rw [frobenius_def] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact ϖ.ne_zero (by rw [← hy, zero_pow (Fact.out : p.Prime).ne_zero])
  have h : Units.mk0 y hy0 ^ p = ϖ := Units.ext (by simpa using hy)
  have hdvd : (p : ℤ) ∣ 1 :=
    ⟨(normalizedValuation K (Units.mk0 y hy0)).toAdd, by
      rw [← toAdd_ofAdd (1 : ℤ), ← hϖ, ← h, map_pow, toAdd_pow, nsmul_eq_mul]⟩
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.1 (by exact_mod_cast hdvd))

variable (K) in
/-- The normalized valuation of `K` reduced modulo `n`, as an additive homomorphism
`Additive Kˣ →+ ZMod n`. -/
def normalizedValuationMod (n : ℕ) : Additive Kˣ →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (normalizedValuation K).toAdditiveLeft

/-- The normalized valuation modulo `n` of `a ∈ Kˣ` is the residue of `v_K(a)`. -/
@[simp]
theorem normalizedValuationMod_ofMul (n : ℕ) (a : Kˣ) :
    normalizedValuationMod K n (Additive.ofMul a) =
      ((normalizedValuation K a).toAdd : ZMod n) := by
  simp [normalizedValuationMod]

/-- The normalized valuation modulo `n` is surjective. -/
theorem normalizedValuationMod_surjective (n : ℕ) :
    Function.Surjective (normalizedValuationMod K n) := by
  intro m
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective m
  obtain ⟨a, ha⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd k)
  exact ⟨Additive.ofMul a, by rw [normalizedValuationMod_ofMul, ha, toAdd_ofAdd]⟩

/-- An element of the ring of integers is a unit there exactly when its zero-preserving
normalized valuation is one. -/
theorem isUnit_iff_normalizedValuationWithZero_eq_one {u : 𝒪[K]} :
    IsUnit u ↔ normalizedValuationWithZero K (u : K) = 1 := by
  rw [normalizedValuationWithZero_eq_ordFrac]
  exact Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (K := K)

/-- Divisibility in the ring of integers is monotonicity of the normalized valuation. -/
theorem dvd_iff_toAdd_normalizedValuation_le {a b : 𝒪[K]} (ha : (a : K) ≠ 0) (hb : (b : K) ≠ 0) :
    a ∣ b ↔ (normalizedValuation K (Units.mk0 (a : K) ha)).toAdd
      ≤ (normalizedValuation K (Units.mk0 (b : K) hb)).toAdd := by
  rw [toAdd_normalizedValuation_le_iff_valuation_le]
  exact Valuation.Integers.dvd_iff_le (Valuation.integer.integers (valuation K))

/-- Every unit of `K` is a unit of `𝒪[K]` times an integer power of a fixed irreducible element
of `𝒪[K]`. -/
theorem exists_eq_mul_zpow_of_irreducible {π : 𝒪[K]} (hπ : Irreducible π) (x : Kˣ) :
    ∃ (u : Kˣ) (n : ℤ), valuation K (u : K) = 1 ∧
      x = u * Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h)) ^ n := by
  obtain ⟨n, u, hx⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (R := 𝒪[K]) hπ x.ne_zero
  let uK : Kˣ := Units.map (algebraMap 𝒪[K] K).toMonoidHom u
  refine ⟨uK, n, ?_, ?_⟩
  · exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp u.isUnit
  · apply Units.ext
    -- The algebra map from the valuation subring is definitionally its subtype coercion; expose
    -- that equality before applying the DVR decomposition equation.
    rw [show algebraMap 𝒪[K] K π = (π : K) by rfl] at hx
    simpa [uK, Units.smul_def, Algebra.smul_def] using hx

/-- The normalized valuation of an irreducible element of `𝒪[K]`, that is of a uniformizer of
`K`, is `Multiplicative.ofAdd 1`. -/
@[simp]
theorem normalizedValuation_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    normalizedValuation K
      (Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h))) = Multiplicative.ofAdd 1 := by
  have h : normalizedValuationWithZero K (π : K) = WithZero.exp 1 := by
    rw [normalizedValuationWithZero_eq_ordFrac]
    exact Ring.ordFrac_irreducible (K := K) hπ
  -- Read the equation on `Kˣ`: the algebra map out of `𝒪[K]` is the subtype coercion, so `π` is
  -- the underlying element of the unit displayed in the statement.
  rw [show (π : K) = ((Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h)) : Kˣ) : K) from rfl,
    normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd] at h
  exact_mod_cast h

/-- The normalized valuation is the unique homomorphism `Kˣ →* Multiplicative ℤ` that vanishes
on the elements of valuation `1` and takes the value `Multiplicative.ofAdd 1` at a uniformizer. -/
theorem eq_normalizedValuation (w : Kˣ →* Multiplicative ℤ)
    (hw : ∀ x : Kˣ, valuation K (x : K) = 1 → w x = 1)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hwπ : w (Units.mk0 (π : K) (fun h => hπ.ne_zero (Subtype.ext h))) =
      Multiplicative.ofAdd 1) :
    w = normalizedValuation K := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨u, n, hu, rfl⟩ := exists_eq_mul_zpow_of_irreducible hπ x
  rw [map_mul, map_mul, hw u hu, (normalizedValuation_eq_one_iff u).2 hu, one_mul, one_mul,
    map_zpow, map_zpow, hwπ, normalizedValuation_irreducible hπ]

/-- The valuation of an irreducible element of `𝒪[K]` generates the value group: every nonzero
value is an integer power of it. -/
theorem exists_eq_valuation_zpow_of_irreducible {π : 𝒪[K]} (hπ : Irreducible π)
    (γ : (ValueGroupWithZero K)ˣ) :
    ∃ n : ℤ, (γ : ValueGroupWithZero K) = valuation K (π : K) ^ n := by
  have huni : (valuation K).IsUniformizer (π : K) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span (valuation K) hπ.maximalIdeal_eq
  have hγ : γ ∈ (valuation K).valueGroup := by
    apply MonoidWithZeroHom.mem_valueGroup
    exact ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
  rw [huni.zpowers_eq_valueGroup] at hγ
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hγ
  refine ⟨n, ?_⟩
  simpa using congrArg Units.val hn.symm

/-- In a tower `M/L/K`, the normalized valuation of `M` on the image of `Kˣ` factors through
the units map of the step `K → L`. -/
theorem normalizedValuation_comp_unitsMap_tower (K L M : Type*) [Field K] [Field L] [Field M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    (normalizedValuation M).comp (Units.map (algebraMap K M : K →* M)) =
      ((normalizedValuation M).comp (Units.map (algebraMap L M : L →* M))).comp
        (Units.map (algebraMap K L : K →* L)) := by
  have h : Units.map (algebraMap K M : K →* M) =
      (Units.map (algebraMap L M : L →* M)).comp (Units.map (algebraMap K L : K →* L)) := by
    rw [← Units.map_comp]
    congr 1
    ext x
    exact IsScalarTower.algebraMap_apply K L M x
  rw [h, MonoidHom.comp_assoc]

section NormalizedAbsoluteValue

open scoped NNRat NNReal

/-- The residue field of a nonarchimedean local field has more than one element, so its
cardinality `q` satisfies `1 < q` in every ordered semiring of characteristic zero. -/
theorem one_lt_natCard_residueField {R : Type*} [AddMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] :
    (1 : R) < Nat.card 𝓀[K] :=
  Nat.one_lt_cast.2 Finite.one_lt_card

/-- The cardinality `q` of the residue field of a nonarchimedean local field is positive in every
ordered semiring of characteristic zero. -/
theorem natCard_residueField_pos {R : Type*} [AddMonoidWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [CharZero R] :
    (0 : R) < Nat.card 𝓀[K] :=
  zero_le_one.trans_lt one_lt_natCard_residueField

/-- The inverse `q⁻¹` of the residue-field cardinality is less than one, so `1 - q⁻¹` is
positive. -/
theorem one_sub_inv_natCard_residueField_pos {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (0 : R) < 1 - (Nat.card 𝓀[K] : R)⁻¹ :=
  sub_pos.2 (inv_lt_one_of_one_lt₀ one_lt_natCard_residueField)

variable (K) in
/-- The normalized absolute value of a nonarchimedean local field, with values in `ℚ≥0`.
For a nonzero element `x`, its value is `q ^ (-v_K(x))`, where
`q = Nat.card 𝓀[K]` is the cardinality of the residue field. -/
noncomputable def normalizedAbsoluteValue : AbsoluteValue K ℚ≥0 :=
  (valuation K).discreteNormalization.toAbsoluteValue
    (WithZeroMulInt.toNNRat (one_lt_natCard_residueField (K := K)).ne_zero)
    (WithZeroMulInt.toNNRat_strictMono (one_lt_natCard_residueField (K := K))).monotone
    (fun _ ↦ map_eq_zero _)
    (fun _ ↦ (valuation K).discreteNormalization.zero_iff)

/-- The normalized absolute value is the rational power `q ^ (-v_K(x))` at every nonzero
element, where `q` is the cardinality of the residue field. -/
theorem normalizedAbsoluteValue_apply_ne_zero (x : K) (hx : x ≠ 0) :
    normalizedAbsoluteValue K x =
      (Nat.card 𝓀[K] : ℚ≥0) ^
        (-(normalizedValuation K (Units.mk0 x hx)).toAdd) := by
  rw [normalizedAbsoluteValue, Valuation.toAbsoluteValue_apply,
    WithZeroMulInt.toNNRat_apply_of_ne_zero]
  · rw [toAdd_normalizedValuation_eq_ord, Valuation.ord_def, neg_neg]
    simp only [Units.val_mk0]
  · simp [hx]

/-- Casting `|x|_K` from `ℚ≥0` to `ℝ≥0` preserves nonvanishing for `x ≠ 0`. -/
theorem coe_normalizedAbsoluteValue_ne_zero {x : K} (hx : x ≠ 0) :
    (normalizedAbsoluteValue K x : ℝ≥0) ≠ 0 := by
  simp [hx]

/-- The normalized absolute value on `Kˣ` is the rational power `q ^ (-v_K(x))`. -/
@[simp]
theorem normalizedAbsoluteValue_coe (x : Kˣ) :
    normalizedAbsoluteValue K (x : K) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-(normalizedValuation K x).toAdd) := by
  simpa using normalizedAbsoluteValue_apply_ne_zero (x : K) x.ne_zero

/-- The real cast of `normalizedAbsoluteValue_coe`: `|x| = q ^ (-v_K(x))` in `ℝ`. -/
theorem coe_normalizedAbsoluteValue_eq_zpow (x : Kˣ) :
    ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(normalizedValuation K x).toAdd) := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]

/-- For a square root `r` of `q` in a division semiring, `|x|⁻¹ = r ^ v_K(x) * r ^ v_K(x)`. -/
theorem inv_normalizedAbsoluteValue_eq_zpow_mul_zpow {A : Type*} [DivisionSemiring A] {r : A}
    (hr : r ^ 2 = Nat.card 𝓀[K]) (x : Kˣ) :
    ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : A)⁻¹ =
      r ^ (normalizedValuation K x).toAdd * r ^ (normalizedValuation K x).toAdd := by
  rw [normalizedAbsoluteValue_coe, ← (Commute.refl r).mul_zpow, ← sq, hr]
  obtain ⟨n, h | h⟩ := (normalizedValuation K x).toAdd.eq_nat_or_neg
  · -- The characteristic of `A` may divide `q`, so compute the cast of `(q ^ n)⁻¹` from its
    -- numerator and denominator.
    have hq : 0 < Nat.card 𝓀[K] ^ n := pow_pos Nat.card_pos n
    have hnum : ((Nat.card 𝓀[K] ^ n : ℕ) : ℚ≥0)⁻¹.num = 1 := by
      rw [← NNRat.natAbs_num_coe, NNRat.coe_inv, NNRat.coe_natCast, Rat.inv_natCast_num_of_pos hq,
        Int.natAbs_one]
    have hden : ((Nat.card 𝓀[K] ^ n : ℕ) : ℚ≥0)⁻¹.den = Nat.card 𝓀[K] ^ n := by
      rw [← NNRat.den_coe, NNRat.coe_inv, NNRat.coe_natCast, Rat.inv_natCast_den_of_pos hq]
    rw [h, zpow_neg, zpow_natCast, zpow_natCast, ← Nat.cast_pow, NNRat.cast_def, hnum, hden,
      Nat.cast_one, one_div, inv_inv, Nat.cast_pow]
  · simp [h]

/-- The normalized absolute value of a unit is a positive real number. -/
theorem coe_normalizedAbsoluteValue_pos (x : Kˣ) :
    (0 : ℝ) < ((normalizedAbsoluteValue K (x : K) : ℚ≥0) : ℝ) := by
  rw [coe_normalizedAbsoluteValue_eq_zpow]
  exact zpow_pos (by exact_mod_cast Nat.card_pos) _

/-- The normalized absolute value of an irreducible element of `𝒪[K]`, that is of a uniformizer
of `K`, is the inverse of the residue-field cardinality. -/
@[simp]
theorem normalizedAbsoluteValue_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    normalizedAbsoluteValue K (π : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
  rw [normalizedAbsoluteValue_apply_ne_zero (π : K)
      (fun h ↦ hπ.ne_zero (Subtype.ext h)),
    normalizedValuation_irreducible hπ]
  simp

/-- The normalized absolute value of an integer power `π ^ k` of a uniformizer is `q ^ (-k)`. -/
theorem normalizedAbsoluteValue_zpow_irreducible {π : 𝒪[K]} (hπ : Irreducible π) (k : ℤ) :
    normalizedAbsoluteValue K ((π : K) ^ k) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k) := by
  rw [map_zpow₀, normalizedAbsoluteValue_irreducible hπ, inv_zpow']

/-- The normalized absolute value satisfies the strong triangle inequality. -/
theorem isNonarchimedean_normalizedAbsoluteValue :
    IsNonarchimedean (normalizedAbsoluteValue K) := by
  apply Valuation.isNonarchimedean_toAbsoluteValue

/-- The normalized absolute value induces the order of Mathlib's valuation. -/
@[simp]
theorem normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff (x y : K) :
    normalizedAbsoluteValue K x ≤ normalizedAbsoluteValue K y ↔
      valuation K x ≤ valuation K y := by
  rw [normalizedAbsoluteValue, Valuation.toAbsoluteValue_apply, Valuation.toAbsoluteValue_apply,
    (WithZeroMulInt.toNNRat_strictMono (one_lt_natCard_residueField (K := K))).le_iff_le]
  exact (valuation K).isEquiv_discreteNormalization x y

/-- The normalized absolute value induces the strict order of Mathlib's valuation. -/
@[simp]
theorem normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff (x y : K) :
    normalizedAbsoluteValue K x < normalizedAbsoluteValue K y ↔
      valuation K x < valuation K y := by
  simp only [lt_iff_not_ge, normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff]

/-- The normalized absolute value is less than one exactly on the elements of valuation less than
one, that is, on the maximal ideal of the ring of integers. -/
@[simp]
theorem normalizedAbsoluteValue_lt_one_iff (x : K) :
    normalizedAbsoluteValue K x < 1 ↔ valuation K x < 1 := by
  simpa using normalizedAbsoluteValue_lt_normalizedAbsoluteValue_iff x 1

/-- The normalized absolute value takes the value one exactly on the elements of valuation one,
that is, on the units of the ring of integers. -/
@[simp]
theorem normalizedAbsoluteValue_eq_one_iff (x : K) :
    normalizedAbsoluteValue K x = 1 ↔ valuation K x = 1 := by
  rw [normalizedAbsoluteValue, Valuation.toAbsoluteValue_apply,
    WithZeroMulInt.toNNRat_eq_one_iff]
  · simp only [le_antisymm_iff, ← map_one (valuation K).discreteNormalization,
      ← map_one (valuation K),
      (valuation K).isEquiv_discreteNormalization x 1,
      (valuation K).isEquiv_discreteNormalization 1 x]
  · exact (one_lt_natCard_residueField (K := K)).ne'

/-- The normalized absolute value takes its values in the powers of `q`, so it is less than
`|a|_K ≠ 0` exactly when it is at most `q⁻¹ |a|_K`, where `q` is the cardinality of the residue
field. -/
theorem normalizedAbsoluteValue_lt_iff_le_inv_mul {x a : K} (ha : a ≠ 0) :
    normalizedAbsoluteValue K x < normalizedAbsoluteValue K a ↔
      normalizedAbsoluteValue K x ≤ (Nat.card 𝓀[K] : ℚ≥0)⁻¹ * normalizedAbsoluteValue K a := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [pos_iff_ne_zero, ha]
  rw [normalizedAbsoluteValue_apply_ne_zero x hx, normalizedAbsoluteValue_apply_ne_zero a ha,
    ← zpow_neg_one, ← zpow_add₀ natCard_residueField_pos.ne',
    zpow_lt_zpow_iff_right₀ one_lt_natCard_residueField,
    zpow_le_zpow_iff_right₀ one_lt_natCard_residueField]
  omega

/-- An element belongs to the ring of integers exactly when its normalized absolute value is at
most one. -/
@[simp]
theorem mem_integer_iff_normalizedAbsoluteValue_le_one (x : K) :
    x ∈ 𝒪[K] ↔ normalizedAbsoluteValue K x ≤ 1 := by
  rw [Valuation.mem_integer_iff, normalizedAbsoluteValue, Valuation.toAbsoluteValue_apply,
    WithZeroMulInt.toNNRat_le_one_iff]
  · simpa only [map_one] using ((valuation K).isEquiv_discreteNormalization x 1).symm
  · exact one_lt_natCard_residueField (K := K)

/-- The ring of integers is `{0}` together with the shells `|x|_K = q ^ (-n)`, `n : ℕ`, where `q`
is the cardinality of the residue field. -/
theorem integer_eq_singleton_union_iUnion_setOf_normalizedAbsoluteValue_eq :
    (𝒪[K] : Set K) = {0} ∪
      ⋃ n : ℕ, {x | normalizedAbsoluteValue K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-(n : ℤ))} := by
  ext x
  simp only [SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    rw [normalizedAbsoluteValue_apply_ne_zero x hx0] at hx ⊢
    rw [zpow_le_one_iff_right₀ one_lt_natCard_residueField, neg_nonpos] at hx
    exact Or.inr ⟨_, by rw [Int.toNat_of_nonneg hx]⟩
  · rintro (rfl | ⟨n, hn⟩)
    · simp
    rw [hn]
    exact zpow_le_one_of_nonpos₀ one_lt_natCard_residueField.le (by simp)

/-- The normalized absolute value is one on every unit of the ring of integers. -/
@[simp]
theorem normalizedAbsoluteValue_coe_unit (u : 𝒪[K]ˣ) :
    normalizedAbsoluteValue K ((u : 𝒪[K]) : K) = 1 := by
  rw [normalizedAbsoluteValue_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).mp u.isUnit

/-- **The order of `𝒪[K] ⧸ x 𝒪[K]` is `|x|_K⁻¹`**: the quotient of the ring of integers by an
element `x` has the inverse of the normalized absolute value of `x` as its order. At `x = 0` both
sides are `0`, the quotient being the infinite ring `𝒪[K]`. -/
theorem natCard_quotient_span_eq_inv_normalizedAbsoluteValue (x : 𝒪[K]) :
    (Nat.card (𝒪[K] ⧸ Ideal.span {x}) : ℚ≥0) = (normalizedAbsoluteValue K x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Ideal.span_singleton_eq_bot.mpr rfl, Nat.card_congr (RingEquiv.quotientBot 𝒪[K]).toEquiv,
      Nat.card_eq_zero_of_infinite]
    simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, hπ.span_pow_eq_maximalIdeal_pow,
    IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
  simp [normalizedAbsoluteValue_irreducible hπ]

/-- The normalized absolute value is one on every root of unity. -/
theorem normalizedAbsoluteValue_eq_one_of_isOfFinOrder {x : Kˣ} (hx : IsOfFinOrder x) :
    normalizedAbsoluteValue K (x : K) = 1 := by
  rw [normalizedAbsoluteValue_eq_one_iff]
  exact (normalizedValuation_eq_one_iff x).1
    (normalizedValuation_eq_one_of_isOfFinOrder hx)

end NormalizedAbsoluteValue

end TauCeti
