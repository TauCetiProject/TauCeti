/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Padics.PadicNorm
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
import TauCeti.NumberTheory.NumberField.PlacesOver.Place
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Orders, steps and absolute values at the places of a number field

At a place `w` of a number field `K` (a nonzero prime `𝔭` of `𝓞 K` or an infinite place), this
file defines an order `ord_w : K → ℤ`, a step `step_w ≥ 0` and an absolute value `|·|_w`:

* at a prime `𝔭` above the rational prime `p`, with ramification index `e = e(𝔭 | p)`,
  `ord_𝔭` is the `𝔭`-adic order `Valuation.ord` of the `𝔭`-adic valuation, `step_𝔭 = log p / e`,
  and `|·|_𝔭` is the local-degree root over `ℚ` of Mathlib's finite place of `𝔭`
  (`NumberField.FinitePlace.relativeAbsValue`), the absolute value extending the `p`-adic
  absolute value of `ℚ`;
* at an infinite place `w`, `ord_w = 0`, `step_w = 0` and `|x|_w = w x`, with no square at a
  complex place.

With this normalisation `|x|_𝔭 = exp (-ord_𝔭 x · step_𝔭) = p ^ (-ord_𝔭 x / e)` for `x ≠ 0`
(`TauCeti.GlobalNumberFields.placeAbs_inl_eq_exp`), so the nonzero values of `|·|_𝔭` form the
group `exp (step_𝔭 · ℤ)`, and the absolute values are compatible with every extension of number
fields: for number fields `k ⊆ K` and a prime `𝔓` of `𝓞 K` above the prime `𝔭` of `𝓞 k`,
`ord_𝔓 = e(𝔓 | 𝔭) · ord_𝔭` and `step_𝔭 = e(𝔓 | 𝔭) · step_𝔓` on `k`, while `|·|_𝔓` restricts to
`|·|_𝔭`. In particular `|·|_𝔭` restricts on `ℚ` to the `p`-adic norm.

These are the local quantities from which a norm on tuples, integral up to a simple pole along
the vector of orders of a point, is built: the step is the spacing of the values of `log |·|_𝔭`,
so consecutive nonzero values of `|·|_𝔭` differ by the factor `exp step_𝔭`.

## Main definitions

* `TauCeti.GlobalNumberFields.placeOrd`: the order at a place.
* `TauCeti.GlobalNumberFields.placeStep`: the step at a place.
* `TauCeti.GlobalNumberFields.placeAbs`: the absolute value at a place.

## Main results

* `TauCeti.GlobalNumberFields.placeAbs_inl_eq_exp` and
  `TauCeti.GlobalNumberFields.placeAbs_inl_eq_rpow`: the formula at a prime.
* `TauCeti.GlobalNumberFields.placeAbs_inl_eq_adicAbv`: at a prime, `|·|_𝔭` is Mathlib's
  `𝔭`-adic absolute value with base `exp step_𝔭`.
* `TauCeti.GlobalNumberFields.exists_ne_zero_placeAbs_inl_eq_iff`: the value group, and
  `TauCeti.GlobalNumberFields.placeAbs_inl_le_exp_mul_iff`: bounds on `|·|_𝔭` by powers of
  `exp step_𝔭` in terms of the order.
* `TauCeti.GlobalNumberFields.forall_placeAbs_inl_le_one_iff`: integrality.
* `TauCeti.GlobalNumberFields.placeAbs_inl_pow_ramificationIdx_mul_inertiaDeg` and
  `TauCeti.GlobalNumberFields.placeAbs_inr_pow_mult`: comparison with the normalisation of the
  product formula.
* `TauCeti.GlobalNumberFields.placeOrd_inl_algebraMap`,
  `TauCeti.GlobalNumberFields.placeStep_inl_eq_ramificationIdx_mul` and
  `TauCeti.GlobalNumberFields.placeAbs_algebraMap`: restriction to a subfield.
* `TauCeti.GlobalNumberFields.placeAbs_inl_ratCast`: on `ℚ`, `|·|_𝔭` is the `p`-adic norm.

The definitions follow `NumberField.Place`, `NumberField.Place.abs`,
`NumberField.Place.valueGroupStep` and `NumberField.Place.ord` in Luke Sernau's `abc-lean`, files
`src/Definitions/NumberField/Place.lean`, `src/Lib/NumberField/Place/Basic.lean` and
`src/Lib/NumberField/Place/TorusLocalHeight.lean`, at commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. The proofs here are independent.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §1.3.
-/

public section

open IsDedekindDomain NumberField
open scoped NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Definitions -/

/-- The order `ord_w x` of `x` at a place `w` of a number field: at a prime `𝔭` of `𝓞 K` it is
the `𝔭`-adic order `Valuation.ord` of the `𝔭`-adic valuation, the integer `n` with valuation of
`x` equal to `exp (-n)`, with the value `0` at `x = 0`; at an infinite place it is `0`. -/
noncomputable def placeOrd : Place K → K → ℤ
  | .inl v, x => Valuation.ord (v.valuation K) x
  | .inr _, _ => 0

/-- The step `step_w` at a place `w` of a number field: `log p / e(𝔭 | p)` at a prime `𝔭` of
`𝓞 K` above the rational prime `p` (`TauCeti.rationalPrimeBelow`, the characteristic of the
residue field), and `0` at an infinite place. -/
noncomputable def placeStep : Place K → ℝ
  | .inl v => Real.log (rationalPrimeBelow v) / (v.asIdeal.ramificationIdx ℤ : ℝ)
  | .inr _ => 0

/-- The absolute value `|·|_w` at a place `w` of a number field: at a prime `𝔭` of `𝓞 K`, the
local-degree root over `ℚ` of Mathlib's finite place of `𝔭`, which restricts to the `p`-adic
absolute value on `ℚ`; at an infinite place `w`, the absolute value `w` itself. -/
noncomputable def placeAbs : Place K → AbsoluteValue K ℝ
  | .inl v => (FinitePlace.mk v).relativeAbsValue ℚ
  | .inr w => w.val

theorem placeOrd_inl (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    placeOrd (.inl v) x = Valuation.ord (v.valuation K) x := (rfl)

@[simp]
theorem placeOrd_inr (w : InfinitePlace K) (x : K) : placeOrd (.inr w) x = 0 := (rfl)

omit [NumberField K] in
theorem placeStep_inl (v : HeightOneSpectrum (𝓞 K)) :
    placeStep (.inl v) = Real.log (rationalPrimeBelow v) / (v.asIdeal.ramificationIdx ℤ : ℝ) :=
  (rfl)

omit [NumberField K] in
@[simp]
theorem placeStep_inr (w : InfinitePlace K) : placeStep (.inr w : Place K) = 0 := (rfl)

theorem placeAbs_inl (v : HeightOneSpectrum (𝓞 K)) :
    placeAbs (.inl v) = (FinitePlace.mk v).relativeAbsValue ℚ := (rfl)

theorem placeAbs_inr (w : InfinitePlace K) : placeAbs (.inr w) = w.val := (rfl)

@[simp]
theorem placeOrd_zero (w : Place K) : placeOrd w 0 = 0 := by
  cases w <;> simp [placeOrd_inl]

@[simp]
theorem placeAbs_inr_apply (w : InfinitePlace K) (x : K) : placeAbs (.inr w) x = w x := (rfl)

/-! ### The order -/

@[simp]
theorem placeOrd_one (w : Place K) : placeOrd w 1 = 0 := by
  cases w <;> simp [placeOrd_inl]

/-- The order is additive on nonzero elements. -/
theorem placeOrd_mul (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrd w (x * y) = placeOrd w x + placeOrd w y := by
  cases w with
  | inl v =>
    simp only [placeOrd_inl]
    exact Valuation.ord_mul _ ((v.valuation K).ne_zero_iff.mpr hx)
      ((v.valuation K).ne_zero_iff.mpr hy)
  | inr w => simp

/-- The order of a quotient of nonzero elements is the difference of the orders. -/
theorem placeOrd_div (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrd w (x / y) = placeOrd w x - placeOrd w y := by
  cases w with
  | inl v => simp only [placeOrd_inl]; exact Valuation.ord_div _ hx hy
  | inr w => simp

@[simp]
theorem placeOrd_neg (w : Place K) (x : K) : placeOrd w (-x) = placeOrd w x := by
  cases w <;> simp [placeOrd_inl]

@[simp]
theorem placeOrd_inv (w : Place K) (x : K) : placeOrd w x⁻¹ = -placeOrd w x := by
  cases w <;> simp [placeOrd_inl]

@[simp]
theorem placeOrd_pow (w : Place K) (x : K) (n : ℕ) : placeOrd w (x ^ n) = n * placeOrd w x := by
  cases w <;> simp [placeOrd_inl]

@[simp]
theorem placeOrd_zpow (w : Place K) (x : K) (n : ℤ) : placeOrd w (x ^ n) = n * placeOrd w x := by
  cases w <;> simp [placeOrd_inl, Valuation.ord_zpow]

/-- At a prime, every integer is the order of some element. -/
theorem placeOrd_inl_surjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (placeOrd (.inl v)) :=
  Valuation.ord_surjective _ (v.valuation_surjective K)

/-! ### The step -/

/-- The step at a prime is positive. -/
theorem placeStep_inl_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < placeStep (.inl v) := by
  rw [placeStep_inl]
  have hp := (prime_rationalPrimeBelow v).one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast hp))
    (by exact_mod_cast v.asIdeal.ramificationIdx_pos ℤ)

omit [NumberField K] in
theorem placeStep_nonneg (w : Place K) : 0 ≤ placeStep w := by
  cases w with
  | inl v => exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  | inr w => exact le_rfl

/-! ### The absolute value at a prime -/

/-- At a prime, `|·|_𝔭` is nonarchimedean. -/
theorem isNonarchimedean_placeAbs_inl (v : HeightOneSpectrum (𝓞 K)) :
    IsNonarchimedean (placeAbs (.inl v)) := by
  simpa [placeAbs_inl] using FinitePlace.isNonarchimedean_toPlace (FinitePlace.mk v)

/-- Raising `|·|_𝔭` to the local degree `e(𝔭 | p) · f(𝔭 | p)` gives the normalised absolute
value `‖·‖_𝔭` of the product formula, Mathlib's finite place of `𝔭`. -/
theorem placeAbs_inl_pow_ramificationIdx_mul_inertiaDeg (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    placeAbs (.inl v) x ^ (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) =
      normalizedAbsValue (.inl v) x := by
  have hdeg := FinitePlace.localDegree_rat (FinitePlace.mk v)
  rw [FinitePlace.maximalIdeal_mk] at hdeg
  rw [placeAbs_inl, ← hdeg, FinitePlace.relativeAbsValue_pow_localDegree,
    normalizedAbsValue_inl, FinitePlace.mk_apply, FinitePlace.norm_embedding]

/-- The formula at a prime as a power of the rational prime `p` below `𝔭`:
`|x|_𝔭 = p ^ (-ord_𝔭 x / e(𝔭 | p))` for `x ≠ 0`. -/
theorem placeAbs_inl_eq_rpow (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    placeAbs (.inl v) x =
      (rationalPrimeBelow v : ℝ) ^ (-placeOrd (.inl v) x / (v.asIdeal.ramificationIdx ℤ : ℝ)) := by
  have hp : (0 : ℝ) < rationalPrimeBelow v := by exact_mod_cast (prime_rationalPrimeBelow v).pos
  have he : (v.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 := by
    exact_mod_cast (v.asIdeal.ramificationIdx_pos ℤ).ne'
  have hf : (v.asIdeal.inertiaDeg ℤ : ℝ) ≠ 0 := by
    exact_mod_cast (v.asIdeal.inertiaDeg_pos ℤ).ne'
  rw [placeAbs_inl, FinitePlace.relativeAbsValue_apply, FinitePlace.apply_eq_absNorm_zpow _ hx,
    FinitePlace.localDegree_rat, FinitePlace.maximalIdeal_mk, absNorm_eq_rationalPrimeBelow_pow,
    placeOrd_inl, Valuation.ord_def]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  congr 1
  field_simp

/-- **The formula at a prime**: `|x|_𝔭 = exp (-ord_𝔭 x · step_𝔭)` for `x ≠ 0`. -/
theorem placeAbs_inl_eq_exp (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    placeAbs (.inl v) x = Real.exp (-placeOrd (.inl v) x * placeStep (.inl v)) := by
  have hp : (0 : ℝ) < rationalPrimeBelow v := by exact_mod_cast (prime_rationalPrimeBelow v).pos
  rw [placeAbs_inl_eq_rpow v hx, Real.rpow_def_of_pos hp, placeStep_inl]
  ring_nf

/-- At a prime, `|·|_𝔭` is Mathlib's `𝔭`-adic absolute value `HeightOneSpectrum.adicAbv` with
base `exp step_𝔭 = p ^ (1 / e(𝔭 | p))`. -/
theorem placeAbs_inl_eq_adicAbv (v : HeightOneSpectrum (𝓞 K)) {b : ℝ≥0} (hb : 1 < b)
    (hbv : (b : ℝ) = Real.exp (placeStep (.inl v))) :
    placeAbs (.inl v) = v.adicAbv hb := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [placeAbs_inl_eq_exp v hx, HeightOneSpectrum.adicAbv_apply,
    WithZeroMulInt.toNNReal_neg_apply _ ((v.valuation K).ne_zero_iff.mpr hx), NNReal.coe_zpow, hbv,
    ← Real.exp_intCast_mul, placeOrd_inl, Valuation.ord_def]
  push_cast
  ring_nf

/-- **The value group at a prime**: the nonzero values of `|·|_𝔭` are exactly the numbers
`exp (n · step_𝔭)` for integers `n`. -/
theorem exists_ne_zero_placeAbs_inl_eq_iff (v : HeightOneSpectrum (𝓞 K)) (r : ℝ) :
    (∃ x ≠ 0, placeAbs (.inl v) x = r) ↔ ∃ n : ℤ, r = Real.exp (n * placeStep (.inl v)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-placeOrd (.inl v) x, by rw [placeAbs_inl_eq_exp v hx, Int.cast_neg]⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have hπ0 : π ≠ 0 := (v.valuation K).ne_zero_iff.mp (by simp [hπ])
    have hπ1 : placeOrd (.inl v) π = 1 := by
      rw [placeOrd_inl, Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simp [hπ]), hπ]
    refine ⟨π ^ (-n), zpow_ne_zero _ hπ0, ?_⟩
    rw [placeAbs_inl_eq_exp v (zpow_ne_zero _ hπ0), placeOrd_zpow, hπ1]
    push_cast
    ring_nf

/-- For `x ≠ 0` and an integer `n`, `|x|_𝔭 ≤ exp (n · step_𝔭)` exactly when `ord_𝔭 x ≥ -n`. -/
theorem placeAbs_inl_le_exp_mul_iff (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℤ) :
    placeAbs (.inl v) x ≤ Real.exp (n * placeStep (.inl v)) ↔ -n ≤ placeOrd (.inl v) x := by
  rw [placeAbs_inl_eq_exp v hx, Real.exp_le_exp, mul_le_mul_iff_left₀ (placeStep_inl_pos v),
    neg_le]
  norm_cast

/-- `|x|_𝔭 ≤ exp step_𝔭` exactly when `x` has at most a simple pole at `𝔭`. -/
theorem placeAbs_inl_le_exp_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    placeAbs (.inl v) x ≤ Real.exp (placeStep (.inl v)) ↔ -1 ≤ placeOrd (.inl v) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos _).le
  simpa using placeAbs_inl_le_exp_mul_iff v hx 1

/-- A value of `|·|_𝔭` below `1` is at most `exp (-step_𝔭)`. -/
theorem placeAbs_inl_le_exp_neg_of_lt_one (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : placeAbs (.inl v) x < 1) : placeAbs (.inl v) x ≤ Real.exp (-placeStep (.inl v)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos _).le
  have hs := placeStep_inl_pos v
  rw [placeAbs_inl_eq_exp v hx, Real.exp_lt_one_iff, neg_mul, neg_lt_zero] at h
  have ho : (1 : ℝ) ≤ placeOrd (.inl v) x := by
    exact_mod_cast (pos_of_mul_pos_left h hs.le : (0 : ℝ) < placeOrd (.inl v) x)
  rw [placeAbs_inl_eq_exp v hx, Real.exp_le_exp]
  nlinarith

/-- At a prime, `|x|_𝔭 ≤ 1` exactly when the `𝔭`-adic valuation of `x` is at most `1`. -/
theorem placeAbs_inl_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    placeAbs (.inl v) x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [← normalizedAbsValue_inl_le_one_iff, ← placeAbs_inl_pow_ramificationIdx_mul_inertiaDeg,
    pow_le_one_iff_of_nonneg (apply_nonneg _ _)
      (Nat.mul_pos (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ)).ne']

/-- **Integrality**: an element of a number field is an algebraic integer exactly when
`|x|_𝔭 ≤ 1` at every prime `𝔭`. -/
theorem forall_placeAbs_inl_le_one_iff (x : K) :
    (∀ v : HeightOneSpectrum (𝓞 K), placeAbs (.inl v) x ≤ 1) ↔
      x ∈ (algebraMap (𝓞 K) K).range := by
  simp_rw [placeAbs_inl_le_one_iff, ← normalizedAbsValue_inl_le_one_iff]
  exact forall_normalizedAbsValue_inl_le_one_iff x

/-- An algebraic integer has absolute value at most `1` at every prime. -/
theorem placeAbs_inl_algebraMap_le_one (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    placeAbs (.inl v) (algebraMap (𝓞 K) K x) ≤ 1 := by
  rw [placeAbs_inl_le_one_iff, ← normalizedAbsValue_inl_le_one_iff]
  exact normalizedAbsValue_inl_algebraMap_le_one v x

/-- An algebraic integer `x` has `|x|_𝔭 = 1` exactly when `x ∉ 𝔭`. -/
theorem placeAbs_inl_algebraMap_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    placeAbs (.inl v) (algebraMap (𝓞 K) K x) = 1 ↔ x ∉ v.asIdeal := by
  rw [← pow_eq_one_iff_of_nonneg (apply_nonneg _ _)
      (Nat.mul_pos (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ)).ne',
    placeAbs_inl_pow_ramificationIdx_mul_inertiaDeg, normalizedAbsValue_inl_algebraMap_eq_one_iff]

/-- An integer has absolute value at most `1` at every prime. -/
theorem placeAbs_inl_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    placeAbs (.inl v) n ≤ 1 := by
  simpa using placeAbs_inl_algebraMap_le_one v n

/-- An integer `n` has `|n|_𝔭 = 1` exactly when the rational prime `p` below `𝔭` does not divide
`n`. -/
theorem placeAbs_inl_intCast_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    placeAbs (.inl v) n = 1 ↔ ¬ (rationalPrimeBelow v : ℤ) ∣ n := by
  rw [← HeightOneSpectrum.intCast_mem_asIdeal_iff, ← placeAbs_inl_algebraMap_eq_one_iff,
    map_intCast (algebraMap (𝓞 K) K)]

/-! ### Infinite places -/

/-- At an infinite place `w`, raising `|·|_w` to the multiplicity of `w` gives the normalised
absolute value `‖·‖_w` of the product formula. -/
theorem placeAbs_inr_pow_mult (w : InfinitePlace K) (x : K) :
    placeAbs (.inr w) x ^ w.mult = normalizedAbsValue (.inr w) x := by
  rw [placeAbs_inr_apply, normalizedAbsValue_inr]

/-! ### Restriction to a subfield -/

section Restriction

variable {k : Type*} [Field k] [NumberField k] [Algebra k K]
  (w : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 k)) [w.asIdeal.LiesOver q.asIdeal]

/-- For a prime `𝔓` of `𝓞 K` above the prime `𝔭` of a subfield `k`,
`ord_𝔓 x = e(𝔓 | 𝔭) · ord_𝔭 x` on `k`. -/
theorem placeOrd_inl_algebraMap (x : k) :
    placeOrd (.inl w) (algebraMap k K x) =
      w.asIdeal.ramificationIdx (𝓞 k) * placeOrd (.inl q) x := by
  rw [placeOrd_inl, placeOrd_inl, Valuation.ord_def, Valuation.ord_def,
    ← HeightOneSpectrum.valuation_liesOver K q w x, WithZero.log_pow, nsmul_eq_mul, mul_neg]

/-- For a prime `𝔓` of `𝓞 K` above the prime `𝔭` of a subfield `k`,
`step_𝔭 = e(𝔓 | 𝔭) · step_𝔓`. -/
theorem placeStep_inl_eq_ramificationIdx_mul :
    placeStep (.inl q) = w.asIdeal.ramificationIdx (𝓞 k) * placeStep (.inl w) := by
  have hp : rationalPrimeBelow w = rationalPrimeBelow q := by
    rw [rationalPrimeBelow_def, rationalPrimeBelow_def, Ideal.over_def w.asIdeal q.asIdeal,
      Ideal.under_under]
  have he : (w.asIdeal.ramificationIdx (𝓞 k) : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal q.ne_bot).ne'
  rw [placeStep_inl, placeStep_inl, hp, Ideal.ramificationIdx_tower (R := ℤ) q.asIdeal w.asIdeal]
  push_cast
  field_simp

/-- For a prime `𝔓` of `𝓞 K` above the prime `𝔭` of a subfield `k`, `|·|_𝔓` restricts to `|·|_𝔭`
on `k`. -/
theorem placeAbs_inl_algebraMap (x : k) :
    placeAbs (.inl w) (algebraMap k K x) = placeAbs (.inl q) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [placeAbs_inl_eq_exp w ((map_ne_zero _).mpr hx), placeAbs_inl_eq_exp q hx,
    placeOrd_inl_algebraMap w q, placeStep_inl_eq_ramificationIdx_mul w q]
  push_cast
  ring_nf

end Restriction

/-- For an infinite place `w` of `K` and a subfield `k`, `|·|_w` restricts to `|·|` at the place
of `k` below `w`. -/
theorem placeAbs_inr_algebraMap {k : Type*} [Field k] [NumberField k] [Algebra k K]
    (w : InfinitePlace K) (x : k) :
    placeAbs (.inr w) (algebraMap k K x) = placeAbs (.inr (w.comap (algebraMap k K))) x := by
  simp

/-- For a place `w` of `K` and a subfield `k`, `|·|_w` restricts on `k` to `|·|` at the place of
`k` below `w`. -/
theorem placeAbs_algebraMap {k : Type*} [Field k] [NumberField k] [Algebra k K] (w : Place K)
    (x : k) : placeAbs w (algebraMap k K x) = placeAbs (Place.under k w) x := by
  cases w with
  | inl p => rw [Place.under_inl, placeAbs_inl_algebraMap p (p.under (𝓞 k))]
  | inr w => rw [Place.under_inr, placeAbs_inr_algebraMap]

/-- On `ℚ`, `|·|_𝔭` is the `p`-adic norm, for `p` the rational prime below `𝔭`. -/
theorem placeAbs_inl_ratCast (v : HeightOneSpectrum (𝓞 K)) (r : ℚ) :
    placeAbs (.inl v) r = padicNorm (rationalPrimeBelow v) r := by
  rw [placeAbs_inl, ← eq_ratCast (algebraMap ℚ K) r,
    FinitePlace.relativeAbsValue_algebraMap (FinitePlace.mk v) ((FinitePlace.mk v).under ℚ),
    FinitePlace.apply_eq_padicNorm, Rat.HeightOneSpectrum.coe_primesEquiv,
    ← Rat.HeightOneSpectrum.absNorm_asIdeal, FinitePlace.maximalIdeal_under,
    FinitePlace.maximalIdeal_mk, HeightOneSpectrum.under_asIdeal,
    Ideal.absNorm_under_ringOfIntegers_rat, rationalPrimeBelow_def]

end TauCeti.GlobalNumberFields
