/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.Padics.Polylogarithm.Modified
public import TauCeti.NumberTheory.Padics.UnitLocus
public import TauCeti.Topology.ContinuousMap.FiberIndicator
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Periodic
import TauCeti.NumberTheory.Padics.Measure.RiemannSum
import TauCeti.NumberTheory.Padics.Measure.Translation
import TauCeti.NumberTheory.Padics.PrimePowerDenominator
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The geometric measure on `ℤ_p` of a point outside the residue disc of `1`

Let `K` be a complete normed field extension of `ℚ_p` and let `w ∈ K` satisfy `1 ≤ ‖w - 1‖`, so that
`w` lies outside the residue disc of `1`. The *geometric measure* `μ_w` is the `K`-valued measure on
`ℤ_p` with the masses

`μ_w(a + pⁿℤ_p) = w ^ a / (1 - w ^ pⁿ)` for `0 < a ≤ pⁿ`.

For `‖w‖ < 1` it is `∑_{n ≥ 1} w ^ n δ_n`. In general the masses are additive by the formula for a
finite geometric sum, and bounded by `1` as `‖w ^ a‖ ≤ ‖1 - w ^ pⁿ‖`. No bound on `‖w‖` is needed.

The measure satisfies `μ_w = w (τ μ_w + δ_1)`, where `τ` is the translation `x ↦ x + 1`. Suppose
moreover that `K` is a `ℤ_p`-algebra with continuous scalar multiplication. On Amice transforms the
equation then says that `A = w (1 + T) (A + 1)`, so the transform of `μ_w` is the expansion of the
rational function `z / (1 - z)` at `z = w (1 + T)`. The integral of `x ^ (-k)` over `ℤ_pˣ` against
`μ_w` is the modified polylogarithm `TauCeti.modPolylogLimit p k w`, for every integer `k`.

## Main definitions

* `AbstractMeasure.geometricMeasure p w hw`: the measure `μ_w`, for `hw : 1 ≤ ‖w - 1‖`.

## Main results

* `AbstractMeasure.geometricMeasure_apply_fiberIndicator_natCast`: the masses of `μ_w`.
* `AbstractMeasure.norm_geometricMeasure_apply_le`: `‖μ_w f‖ ≤ ‖f‖`.
* `AbstractMeasure.geometricMeasure_eq_smul_map_addRight_add`: `μ_w = w (τ μ_w + δ_1)`.
* `AbstractMeasure.hasSum_geometricMeasure`: `μ_w f = ∑_{n ≥ 1} w ^ n f(n)` for `‖w‖ < 1`;
  `AbstractMeasure.geometricMeasure_apply_sub_sum` is the finite form, without this hypothesis.
* `AbstractMeasure.amiceTransform_geometricMeasure`: for `K` a `ℤ_p`-algebra as above, the Amice
  transform of `μ_w` is `w (1 + T) (1 - w (1 + T))⁻¹`;
  `AbstractMeasure.eq_geometricMeasure_iff`: only `μ_w` has this transform;
  `AbstractMeasure.coeff_succ_amiceTransform_geometricMeasure`: its coefficients in degrees `≥ 1`.
* `AbstractMeasure.geometricMeasure_apply_unitsZPowNeg`: for `K` a `ℤ_p`-algebra as above, the
  integral of `x ^ (-k)` over `ℤ_pˣ` is `TauCeti.modPolylogLimit p k w`, and
  `AbstractMeasure.norm_geometricMeasure_apply_unitsZPowNeg_sub_approx_le` bounds the error of its
  rational approximants.

## References

* A. Besser, *Finite and p-adic polylogarithms*, Compositio Math. 130 (2002), Proposition 2.1 and
  its proof (p. 2 of arXiv:math/0006051), after R. Coleman, *Dilogarithms, regulators and p-adic
  L-functions*, Invent. Math. 69 (1982), 171–208. There the class of `0` has the mass
  `1 / (1 - w ^ pⁿ)`, which adds `δ_0` to `μ_w` and changes no integral over `ℤ_pˣ`. The choice
  here is the one with `μ_w = ∑_{n ≥ 1} w ^ n δ_n` for `‖w‖ < 1`.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.5.3 (p. 20 of
  arXiv:2309.15692v2).
* K. Bannai, K. Hagihara, K. Yamada and S. Yamamoto, *p-adic polylogarithms and p-adic Hecke
  L-functions for totally real fields*, Lemma 3.3 (pp. 14–15 of arXiv:2003.08157v2), for the
  approximation of the integrals over `ℤ_pˣ`.
-/

public noncomputable section

open ContinuousMap hiding C
open Filter Finset PadicInt PowerSeries Topology

namespace AbstractMeasure

open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

/-! ### The masses -/

variable (p) in
/-- The mass `w ^ r / (1 - w ^ pⁿ)` of the residue class of `a` modulo `pⁿ`, where
`r = 1 + (a - 1).val` is the representative of `a` in `{1, …, pⁿ}`. -/
private def geometricMass {K : Type*} [DivisionRing K] (w : K) (n : ℕ) (a : ZMod (p ^ n)) : K :=
  w ^ (1 + (a - 1).val) / (1 - w ^ p ^ n)

omit [Fact p.Prime] in
/-- Passing from the class of `a - 1` to the class of `a` multiplies the mass by `w`, except that
the representative wraps around from `pⁿ` to `1` at `a = 1`. Here `1 - w ^ pⁿ` is nonzero. -/
private theorem geometricMass_eq_mul {K : Type*} [DivisionRing K] {w : K} {n : ℕ}
    (h : 1 - w ^ p ^ n ≠ 0) (a : ZMod (p ^ n)) :
    geometricMass p w n a = w * (geometricMass p w n (a - 1) + if a = 1 then 1 else 0) := by
  have : NeZero (p ^ n) := ⟨fun h₀ ↦ h (by rw [h₀, pow_zero, sub_self])⟩
  rw [geometricMass, geometricMass, ZMod.one_add_val_sub_one (a - 1), pow_add, pow_one,
    mul_div_assoc]
  simp only [sub_eq_zero]
  split_ifs with ha
  · rw [ha, sub_self, ZMod.val_zero, pow_zero, div_add_one h, add_sub_cancel]
  · rw [add_zero]

private theorem norm_geometricMass_le_one {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K]
    {w : K} (hw : 1 ≤ ‖w - 1‖) (n : ℕ) (a : ZMod (p ^ n)) : ‖geometricMass p w n a‖ ≤ 1 := by
  rw [geometricMass, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  simpa only [one_mul] using TauCeti.norm_pow_le_norm_one_sub_pow_mul_prime_pow p (d := 1)
    (by rwa [pow_one]) n (b := 1 + (a - 1).val) (by have := (a - 1).val_lt; omega)

omit [Fact p.Prime] in
/-- The masses are additive where `1 - w ^ pⁿ⁺¹` is nonzero, by the formula for the geometric sum
with ratio `w ^ pⁿ`. -/
private theorem sum_geometricMass_succ [NeZero p] {K : Type*} [DivisionRing K] {w : K} {n : ℕ}
    (h : 1 - w ^ p ^ (n + 1) ≠ 0) (a : ZMod (p ^ n)) :
    ∑ b : ZMod (p ^ (n + 1)) with (ZMod.cast b : ZMod (p ^ n)) = a, geometricMass p w (n + 1) b =
      geometricMass p w n a := by
  have hsum : 1 - w ^ p ^ (n + 1) = (1 - w ^ p ^ n) * ∑ i ∈ range p, (w ^ p ^ n) ^ i := by
    rw [mul_neg_geom_sum, ← pow_mul, ← pow_succ]
  simp only [geometricMass]
  rw [ZMod.sum_val_sub_filter_cast_eq_sum_range (pow_succ' p n) 1 a
      fun i ↦ w ^ (1 + i) / (1 - w ^ p ^ (n + 1)),
    ZMod.cast_one (pow_dvd_pow p n.le_succ), ← sum_div, hsum,
    ← mul_div_mul_right _ (1 - w ^ p ^ n) (right_ne_zero_of_mul (hsum ▸ h))]
  simp only [← add_assoc, pow_add _ (1 + _), pow_mul, ← mul_sum]

/-! ### The measure -/

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {w : K}

variable (p w) in
/-- **The geometric measure** `μ_w` on `ℤ_p` of a point `w` with `1 ≤ ‖w - 1‖`, that is, outside the
residue disc of `1`, in a complete normed field extension of `ℚ_p`. Its mass on the residue class
`a + pⁿℤ_p` is `w ^ a / (1 - w ^ pⁿ)` for `0 < a ≤ pⁿ`. -/
def geometricMeasure (hw : 1 ≤ ‖w - 1‖) : D(ℤ_[p], K) :=
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  ofResidueMasses (geometricMass p w)
    (fun n ↦ sum_geometricMass_succ (by
      simpa using TauCeti.one_sub_pow_mul_prime_pow_ne_zero p (d := 1) (by simpa using hw) (n + 1)))
    ⟨1, norm_geometricMass_le_one hw⟩

/-- The mass of `μ_w` on the class of `a : ℤ/pⁿ` is `w ^ r / (1 - w ^ pⁿ)`, where
`r = 1 + (a - 1).val` is the representative of `a` in `{1, …, pⁿ}`. -/
@[simp]
theorem geometricMeasure_apply_fiberIndicator (hw : 1 ≤ ‖w - 1‖) (n : ℕ) (a : ZMod (p ^ n)) :
    geometricMeasure p w hw (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
      w ^ (1 + (a - 1).val) / (1 - w ^ p ^ n) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [geometricMeasure, ofResidueMasses_apply_fiberIndicator, geometricMass]

/-- **The masses of the geometric measure**: `μ_w(a + pⁿℤ_p) = w ^ a / (1 - w ^ pⁿ)` for
`0 < a ≤ pⁿ`. -/
@[simp↓]
theorem geometricMeasure_apply_fiberIndicator_natCast (hw : 1 ≤ ‖w - 1‖) (n : ℕ) {a : ℕ}
    (ha : 0 < a) (han : a ≤ p ^ n) :
    geometricMeasure p w hw
        (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ (a : ZMod (p ^ n))) =
      w ^ a / (1 - w ^ p ^ n) := by
  rw [geometricMeasure_apply_fiberIndicator, ← Nat.cast_pred ha,
    ZMod.val_natCast_of_lt (by omega), Nat.add_sub_cancel' ha]

/-- The geometric measure is bounded by `1` on the sup norm. In particular it takes functions with
values in the closed unit ball of `K` into that ball. -/
theorem norm_geometricMeasure_apply_le (hw : 1 ≤ ‖w - 1‖) (f : C(ℤ_[p], K)) :
    ‖geometricMeasure p w hw f‖ ≤ ‖f‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [geometricMeasure]
  simpa only [one_mul] using norm_ofResidueMasses_apply_le _ _ (norm_geometricMass_le_one hw) f

/-! ### Translation by `1` -/

/-- **The translation equation** `μ_w = w (τ μ_w + δ_1)` of the geometric measure, where `τ` pushes
a measure forward along `x ↦ x + 1`. -/
theorem geometricMeasure_eq_smul_map_addRight_add (hw : 1 ≤ ‖w - 1‖) :
    geometricMeasure p w hw =
      w • (map (ContinuousMap.addRight 1) (geometricMeasure p w hw) + dirac K 1) := by
  refine ext_fiberIndicator fun n a ↦ ?_
  -- the translate has on the class of `a` the mass of `μ_w` on the class of `a - 1`
  have h := congrArg (fun μ : D(ℤ_[p], K) ↦ μ 1)
    (restrictResidue_map_addRight n (a - 1) 1 (geometricMeasure p w hw))
  simp only [map_one, sub_add_cancel, restrictResidue_apply, mul_one, map_apply, one_comp] at h
  simpa only [_root_.smul_apply, _root_.add_apply, map_apply, h, dirac_apply, fiberIndicator_apply,
    coe_mk, map_one, smul_eq_mul, geometricMeasure_apply_fiberIndicator, geometricMass,
    eq_comm (a := a)] using geometricMass_eq_mul (by
      simpa using TauCeti.one_sub_pow_mul_prime_pow_ne_zero p (d := 1) (by simpa using hw) n) a

/-- The translation equation, evaluated at a function. -/
private theorem geometricMeasure_apply_eq_mul (hw : 1 ≤ ‖w - 1‖) (f : C(ℤ_[p], K)) :
    geometricMeasure p w hw f =
      w * (geometricMeasure p w hw (f.comp (ContinuousMap.addRight 1)) + f 1) := by
  conv_lhs => rw [geometricMeasure_eq_smul_map_addRight_add hw]
  simp [mul_add]

/-- The geometric measure of `0` is zero. -/
@[simp]
theorem geometricMeasure_zero : geometricMeasure p (0 : K) (by simp) = 0 := by
  rw [geometricMeasure_eq_smul_map_addRight_add, zero_smul]

/-- The total mass of the geometric measure is `w / (1 - w)`. -/
@[simp]
theorem geometricMeasure_apply_one (hw : 1 ≤ ‖w - 1‖) :
    geometricMeasure p w hw 1 = w / (1 - w) := by
  have h := geometricMeasure_apply_eq_mul (p := p) hw 1
  rw [one_comp, _root_.one_apply] at h
  rw [eq_div_iff (by
    simpa using TauCeti.one_sub_pow_mul_prime_pow_ne_zero p (d := 1) (by simpa using hw) 0)]
  linear_combination h

/-! ### The sum over point masses -/

/-- **The translation equation iterated `n` times**: the integral of `f` against `μ_w` is
`∑_{0 < i ≤ n} w ^ i f(i)` plus `w ^ n` times the integral of `x ↦ f(x + n)`. The sum is written
with `i + 1` in place of `i`, for `i < n`. -/
theorem geometricMeasure_apply_sub_sum (hw : 1 ≤ ‖w - 1‖) (n : ℕ) (f : C(ℤ_[p], K)) :
    geometricMeasure p w hw f - ∑ i ∈ range n, w ^ (i + 1) * f ((i + 1 : ℕ) : ℤ_[p]) =
      w ^ n * geometricMeasure p w hw (f.comp (ContinuousMap.addRight (n : ℤ_[p]))) := by
  induction n with
  | zero => simp [show f.comp (ContinuousMap.addRight (0 : ℤ_[p])) = f by ext; simp]
  | succ n ih =>
    have h : (f.comp (ContinuousMap.addRight (n : ℤ_[p]))).comp (ContinuousMap.addRight 1) =
        f.comp (ContinuousMap.addRight ((n + 1 : ℕ) : ℤ_[p])) := by
      rw [ContinuousMap.comp_assoc, ← ContinuousMap.addRight_add, Nat.cast_succ, add_comm]
    have h₁ : ContinuousMap.addRight (n : ℤ_[p]) 1 = ((n + 1 : ℕ) : ℤ_[p]) := by simp [add_comm]
    rw [geometricMeasure_apply_eq_mul hw (f.comp _), h, comp_apply, h₁] at ih
    rw [sum_range_succ]
    linear_combination ih

/-- **The geometric measure as a sum of point masses.** For `‖w‖ < 1`, which implies
`1 ≤ ‖w - 1‖`, the geometric measure is `∑_{n ≥ 1} w ^ n δ_n`: it integrates every continuous
function `f` to `∑_{n ≥ 1} w ^ n f(n)`, here with `n + 1` in place of `n`. -/
theorem hasSum_geometricMeasure (hw : ‖w‖ < 1) (f : C(ℤ_[p], K)) :
    HasSum (fun n : ℕ ↦ w ^ (n + 1) * f ((n + 1 : ℕ) : ℤ_[p]))
      (geometricMeasure p w (by
        have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
        rw [norm_sub_rev, TauCeti.norm_one_sub_of_norm_lt_one hw]) f) := by
  have hsum : Summable fun n : ℕ ↦ w ^ (n + 1) * f ((n + 1 : ℕ) : ℤ_[p]) :=
    ((summable_nat_add_iff 1).mpr (TauCeti.summable_mul_pow_of_norm_le
      (fun n ↦ f.norm_coe_le_norm (n : ℤ_[p])) hw)).congr fun n ↦ mul_comm _ _
  have hf (n : ℕ) : ‖f.comp (ContinuousMap.addRight (n : ℤ_[p]))‖ ≤ ‖f‖ := by
    have h : BoundedContinuousFunction.mkOfCompact (f.comp (ContinuousMap.addRight (n : ℤ_[p]))) =
        (BoundedContinuousFunction.mkOfCompact f).compContinuous (ContinuousMap.addRight n) := by
      ext; simp
    simpa only [← h, BoundedContinuousFunction.norm_mkOfCompact] using
      (BoundedContinuousFunction.mkOfCompact f).norm_compContinuous_le (ContinuousMap.addRight n)
  refine hsum.hasSum_iff_tendsto_nat.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  simp only [norm_sub_rev _ (geometricMeasure p w _ f), geometricMeasure_apply_sub_sum]
  exact tendsto_zero_iff_norm_tendsto_zero.mp <|
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨‖f‖, fun n ↦ (norm_geometricMeasure_apply_le _ _).trans (hf n)⟩)

/-! ### The Amice transform -/

variable [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K]

/-- The translation equation on Amice transforms: `A = w (1 + T) (A + 1)`. -/
private theorem amiceTransform_geometricMeasure_eq_mul (hw : 1 ≤ ‖w - 1‖) :
    (geometricMeasure p w hw).amiceTransform =
      C w * ((1 + X) * ((geometricMeasure p w hw).amiceTransform + 1)) := by
  conv_lhs => rw [geometricMeasure_eq_smul_map_addRight_add hw]
  simp [amiceTransform_map_addRight, amiceTransform_dirac, binomialSeries_one, smul_eq_C_mul,
    mul_add]

/-- **The Amice transform of the geometric measure** is `w (1 + T) (1 - w (1 + T))⁻¹`, for `K` a
`ℤ_p`-algebra with continuous scalar multiplication. -/
@[simp]
theorem amiceTransform_geometricMeasure (hw : 1 ≤ ‖w - 1‖) :
    (geometricMeasure p w hw).amiceTransform = C w * (1 + X) * (1 - C w * (1 + X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by
    simpa using TauCeti.one_sub_pow_mul_prime_pow_ne_zero p (d := 1) (by simpa using hw) 0)]
  linear_combination amiceTransform_geometricMeasure_eq_mul (p := p) hw

/-- **The Amice transform characterizes the geometric measure**: for `K` a `ℤ_p`-algebra with
continuous scalar multiplication, a measure is `μ_w` exactly when its Amice transform is
`w (1 + T) (1 - w (1 + T))⁻¹`. -/
theorem eq_geometricMeasure_iff (hw : 1 ≤ ‖w - 1‖) {μ : D(ℤ_[p], K)} :
    μ = geometricMeasure p w hw ↔ μ.amiceTransform = C w * (1 + X) * (1 - C w * (1 + X))⁻¹ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : NormSMulClass ℤ_[p] K := normSMulClass_of_continuousSMul
  rw [← amiceTransform_geometricMeasure (p := p) hw, injective_amiceTransform.eq_iff]

/-- For `K` a `ℤ_p`-algebra with continuous scalar multiplication, the coefficients of positive
degree of the Amice transform of the geometric measure are `w ^ m / (1 - w) ^ (m + 1)`, here with
`m + 1` in place of `m`. The constant coefficient is the total mass `w / (1 - w)`. -/
@[simp↓]
theorem coeff_succ_amiceTransform_geometricMeasure (hw : 1 ≤ ‖w - 1‖) (m : ℕ) :
    coeff (m + 1) (geometricMeasure p w hw).amiceTransform = w ^ (m + 1) / (1 - w) ^ (m + 2) := by
  have hw₁ : 1 - w ≠ 0 := by
    simpa using TauCeti.one_sub_pow_mul_prime_pow_ne_zero p (d := 1) (by simpa using hw) 0
  -- `(1 - w) (A + 1)` is the geometric series in `w / (1 - w) * X`
  have hC : C (w / (1 - w)) * (1 - C w) = C w := by
    rw [← map_one C, ← map_sub, ← map_mul, div_mul_cancel₀ _ hw₁]
  have h : (1 - C (w / (1 - w)) * X) *
      (C (1 - w) * ((geometricMeasure p w hw).amiceTransform + 1)) = 1 := by
    rw [map_sub, map_one]
    linear_combination amiceTransform_geometricMeasure_eq_mul (p := p) hw -
      X * ((geometricMeasure p w hw).amiceTransform + 1) * hC
  have hcoeff := congrArg (coeff (m + 1))
    (left_inv_eq_right_inv (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one _) h)
  simp only [coeff_mk, coeff_C_mul, map_add, coeff_one, m.add_one_ne_zero, ite_false, add_zero,
    div_pow] at hcoeff
  rw [pow_succ _ (m + 1), ← div_div, hcoeff, mul_div_cancel_left₀ _ hw₁]

/-! ### The moments on the units -/

/-- **The unit moments of the geometric measure are the modified polylogarithms**: for `K` a
`ℤ_p`-algebra with continuous scalar multiplication and every integer `k`, the integral of
`x ^ (-k)` over `ℤ_pˣ` against `μ_w` is `TauCeti.modPolylogLimit p k w`, the limit of
`(∑_{0 < a < pʳ, p ∤ a} a ^ (-k) * w ^ a) / (1 - w ^ pʳ)` as `r` tends to infinity. -/
@[simp]
theorem geometricMeasure_apply_unitsZPowNeg (hw : 1 ≤ ‖w - 1‖) (k : ℤ) :
    geometricMeasure p w hw (unitsZPowNeg p K k) = TauCeti.modPolylogLimit p k w := by
  -- the approximants are the Riemann sums of `unitsZPowNeg p K k`
  refine tendsto_nhds_unique (tendsto_sum_mul_apply_fiberIndicator _ _)
    ((TauCeti.tendsto_modPolylogApprox p k hw).congr fun n ↦ ?_)
  rw [TauCeti.modPolylogApprox_def, ← ZMod.sum_val_eq_sum_range
    (fun b ↦ if p ∣ b then 0 else (b : K) ^ (-k) * w ^ b), sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [geometricMeasure_apply_fiberIndicator, unitsZPowNeg_apply_natCast, ZMod.one_add_val_sub_one]
  by_cases ha : p ∣ a.val
  · simp [ha]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right fun h₀ ↦ ha (by simp [h₀]), mul_div_assoc]

/-- For `K` a `ℤ_p`-algebra with continuous scalar multiplication, the integral of `x ^ (-k)` over
`ℤ_pˣ` against `μ_w` differs from `(∑_{0 < a < pʳ, p ∤ a} a ^ (-k) * w ^ a) / (1 - w ^ pʳ)` by at
most `p ^ (-r)`. -/
theorem norm_geometricMeasure_apply_unitsZPowNeg_sub_approx_le (hw : 1 ≤ ‖w - 1‖) (k : ℤ) (r : ℕ) :
    ‖geometricMeasure p w hw (unitsZPowNeg p K k) - TauCeti.modPolylogApprox p k r w‖ ≤
      ((p : ℝ)⁻¹) ^ r := by
  rw [geometricMeasure_apply_unitsZPowNeg]
  exact TauCeti.norm_modPolylogLimit_sub_approx_le p k hw r

-- For `p = 3` and `w = -1` the classes of `1`, `2`, `3` have the masses `-1/2`, `1/2`, `-1/2`.
example {a : ℕ} (ha : 0 < a) (ha₃ : a ≤ 3) : geometricMeasure 3 (-1 : ℚ_[3])
    (by rw [show (-1 : ℚ_[3]) - 1 = -2 by norm_num, norm_neg, Padic.norm_two_eq_one (by norm_num)])
    (fiberIndicator ⟨toZModPow 1, continuous_toZModPow 1⟩ (a : ZMod (3 ^ 1))) = (-1) ^ a / 2 := by
  rw [geometricMeasure_apply_fiberIndicator_natCast _ 1 ha (by simpa using ha₃)]; norm_num

end AbstractMeasure
