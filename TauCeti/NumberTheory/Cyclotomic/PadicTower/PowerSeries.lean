/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Norm
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
public import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Zeros

/-!
# Power series evaluation in the local cyclotomic tower

Let `O n` be the integral closure of `ℤ_p` in the level `ℚ_p(ρ n)` of the local cyclotomic tower,
with the norm inherited from a normed field `Ω`, and let `ϖ n = ζ n - 1` be its uniformizer.
Since `O n` is compact, its topology is linear and `‖ϖ n‖ < 1`, the powers of `ϖ n` tend to zero
and every power series `F ∈ ℤ_p⟦T⟧` can be evaluated at `ϖ n`:
`F(ϖ n) = ∑ₖ coeff k F • ϖ n ^ k`. This evaluation `powerSeriesEval p Ω n : ℤ_p⟦T⟧ → O n` is a
continuous `ℤ_p`-algebra homomorphism for the coefficientwise topology on `ℤ_p⟦T⟧`, extends the
evaluation of polynomials at `ϖ n`, and is the only continuous ring homomorphism doing so. It is
the evaluation of power series at the points `ζ n - 1` of Coleman's interpolation theorem.

Every unit of `O n` has a polynomial representative of degree less than `p ^ n * (p - 1)` whose
image in `ℤ_p⟦T⟧` is a unit, so every unit of `O n` is the value at `ϖ n` of a unit power series.
This is the finite-level interpolation of J. Rodrigues Jacinto and C. Williams,
*An introduction to p-adic L-functions*, Essential Number Theory 4 (2025), Lemma 10.1, with a degree
bound from the cyclotomic power basis. One series interpolating a whole norm-compatible system of
units is the subject of `TauCeti.NumberTheory.Cyclotomic.PadicTower.Interpolation`.

Substituting `(1 + T) ^ p - 1` for `T` turns evaluation at `ζ (n + 1) - 1` into evaluation at
`ζ n - 1`, because `ζ (n + 1) ^ p = ζ n`. A nonzero series vanishes at only finitely many of the
points `ζ n - 1`, so a series is determined by its values at all of them.

## Main definitions

* `TauCeti.padicCyclotomicField.powerSeriesEval p Ω n`: the evaluation `F ↦ F(ζ n - 1)` as a
  `ℤ_p`-algebra homomorphism `ℤ_p⟦T⟧ →ₐ[ℤ_p] O n`.

## Main results

* `TauCeti.padicCyclotomicField.isTopologicallyNilpotent_integralRoot_sub_one`: the powers of
  `ζ n - 1` tend to zero.
* `TauCeti.padicCyclotomicField.powerSeriesEval_coe`: on polynomials, `powerSeriesEval` is
  polynomial evaluation at `ζ n - 1`.
* `TauCeti.padicCyclotomicField.continuous_powerSeriesEval`,
  `TauCeti.padicCyclotomicField.hasSum_powerSeriesEval`: the evaluation is continuous and is the
  sum of the series `∑ₖ coeff k F • (ζ n - 1) ^ k`.
* `TauCeti.padicCyclotomicField.powerSeriesEval_unique`: a continuous ring homomorphism
  `ℤ_p⟦T⟧ → O n` extending polynomial evaluation at `ζ n - 1` is `powerSeriesEval`.
* `TauCeti.padicCyclotomicField.exists_polynomial_lift_powerSeriesEval`: every unit of `O n` is
  the value of a unit power series that is a polynomial of degree less than `p ^ n * (p - 1)`.
* `TauCeti.padicCyclotomicField.reduction_powerSeriesEval`: `F(ζ n - 1)` reduces to the constant
  coefficient of `F` modulo `p`.
* `TauCeti.padicCyclotomicField.coe_powerSeriesEval_succ_frobeniusSubst`: the value of
  `F((1 + T) ^ p - 1)` at `ζ (n + 1) - 1` is the value of `F` at `ζ n - 1`.
* `TauCeti.padicCyclotomicField.norm_powerSeriesEval_sub_le`: series congruent modulo `p ^ r` have
  values at distance at most `p ^ (-r)`.
* `TauCeti.padicCyclotomicField.eventually_powerSeriesEval_ne_zero` and
  `TauCeti.padicCyclotomicField.eq_of_forall_powerSeriesEval_eq`: a nonzero series has nonzero
  values at all but finitely many levels, and the values at all levels determine the series.
-/

public section

open Polynomial PowerSeries.WithPiTopology

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

section Evaluation

variable (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω] (n : ℕ)

/-- The powers of the uniformizer `ζ n - 1` of the integers of a cyclotomic level tend to zero. -/
theorem isTopologicallyNilpotent_integralRoot_sub_one :
    IsTopologicallyNilpotent (integralRoot p Ω n - 1) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_integralRoot_sub_one_lt_one p Ω n)

/-- Convergent evaluation `F ↦ F(ζ n - 1)` of power series over `ℤ_p` in the integers of the
cyclotomic level `ℚ_p(ρ n)`, as a `ℤ_p`-algebra homomorphism. -/
noncomputable def powerSeriesEval :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] integralClosure ℤ_[p] (padicCyclotomicField p Ω n) :=
  PowerSeries.aeval (isTopologicallyNilpotent_integralRoot_sub_one p Ω n)

/-- `powerSeriesEval` is Mathlib's power series evaluation `PowerSeries.eval₂` at `ζ n - 1`. -/
theorem coe_powerSeriesEval :
    ⇑(powerSeriesEval p Ω n) =
      PowerSeries.eval₂ (algebraMap ℤ_[p] _) (integralRoot p Ω n - 1) :=
  PowerSeries.coe_aeval _

/-- On polynomials, `powerSeriesEval` is polynomial evaluation at `ζ n - 1`. -/
@[simp]
theorem powerSeriesEval_coe (f : ℤ_[p][X]) :
    powerSeriesEval p Ω n f = aeval (integralRoot p Ω n - 1) f :=
  PowerSeries.aeval_coe _ f

/-- `powerSeriesEval` sends a constant series to the image of its constant. -/
@[simp]
theorem powerSeriesEval_C (a : ℤ_[p]) :
    powerSeriesEval p Ω n (PowerSeries.C a) = algebraMap ℤ_[p] _ a := by
  rw [← Polynomial.coe_C, powerSeriesEval_coe, aeval_C]

/-- `powerSeriesEval` sends the variable `T` to `ζ n - 1`. -/
@[simp]
theorem powerSeriesEval_X : powerSeriesEval p Ω n PowerSeries.X = integralRoot p Ω n - 1 := by
  rw [← Polynomial.coe_X, powerSeriesEval_coe, aeval_X]

/-- `powerSeriesEval` is continuous for the coefficientwise topology on `ℤ_p⟦T⟧`. -/
theorem continuous_powerSeriesEval : Continuous (powerSeriesEval p Ω n) :=
  PowerSeries.continuous_aeval _

/-- The value `F(ζ n - 1)` is the sum of the series `∑ₖ coeff k F • (ζ n - 1) ^ k`. -/
theorem hasSum_powerSeriesEval (f : PowerSeries ℤ_[p]) :
    HasSum (fun k ↦ PowerSeries.coeff k f • (integralRoot p Ω n - 1) ^ k)
      (powerSeriesEval p Ω n f) :=
  PowerSeries.hasSum_aeval _ f

/-- A continuous ring homomorphism `ℤ_p⟦T⟧ → O n` that agrees with polynomial evaluation at
`ζ n - 1` on polynomials is `powerSeriesEval`. -/
theorem powerSeriesEval_unique
    {ε : PowerSeries ℤ_[p] →+* integralClosure ℤ_[p] (padicCyclotomicField p Ω n)}
    (hε : Continuous ε) (h : ∀ f : ℤ_[p][X], ε f = aeval (integralRoot p Ω n - 1) f) :
    ε = (powerSeriesEval p Ω n : PowerSeries ℤ_[p] →+* _) := by
  refine DFunLike.coe_injective ?_
  rw [AlgHom.coe_toRingHom, coe_powerSeriesEval]
  exact PowerSeries.eval₂_unique (continuous_algebraMap ℤ_[p] _)
    (isTopologicallyNilpotent_integralRoot_sub_one p Ω n) hε fun f ↦ by rw [h, aeval_def]

/-- Every unit of the integers of a cyclotomic level is the value at `ζ n - 1` of a unit power
series that is a polynomial of degree less than `p ^ n * (p - 1)`. -/
theorem exists_polynomial_lift_powerSeriesEval
    (u : (integralClosure ℤ_[p] (padicCyclotomicField p Ω n))ˣ) :
    ∃ f : ℤ_[p][X], f.natDegree < p ^ n * (p - 1) ∧ IsUnit (f : PowerSeries ℤ_[p]) ∧
      powerSeriesEval p Ω n f = u := by
  obtain ⟨f, hdeg, hf, hunit⟩ := exists_polynomial_lift_isUnit_coeff_zero p Ω n u
  refine ⟨f, hdeg, ?_, by rw [powerSeriesEval_coe, hf]⟩
  rwa [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]

/-- **Reduction of a value.** The value `F(ζ n - 1)` reduces to the constant coefficient of `F`
modulo `p`. -/
@[simp]
theorem reduction_powerSeriesEval (f : PowerSeries ℤ_[p]) :
    reduction p Ω n (powerSeriesEval p Ω n f) =
      PadicInt.toZMod (PowerSeries.constantCoeff f) := by
  conv_lhs => rw [f.eq_X_mul_shift_add_const]
  simp

/-- **Frobenius substitution and the tower.** Evaluating `F((1 + T) ^ p - 1)` at `ζ (n + 1) - 1`
gives the value of `F` at `ζ n - 1`, included in the next level. -/
@[simp]
theorem coe_powerSeriesEval_succ_frobeniusSubst (f : PowerSeries ℤ_[p]) :
    (powerSeriesEval p Ω (n + 1) (PowerSeries.frobeniusSubst ℤ_[p] p f) :
      padicCyclotomicField p Ω (n + 1)) =
        algebraMap (padicCyclotomicField p Ω n) (padicCyclotomicField p Ω (n + 1))
          (powerSeriesEval p Ω n f) := by
  -- Both sides evaluate `f` at `ζ (n + 1) ^ p - 1`, the image of `ζ n - 1`.
  let ι := (IsScalarTower.toAlgHom ℤ_[p] (padicCyclotomicField p Ω n)
    (padicCyclotomicField p Ω (n + 1))).mapIntegralClosure
  have hι_coe (x : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) :
      (ι x : padicCyclotomicField p Ω (n + 1)) =
        algebraMap _ _ (x : padicCyclotomicField p Ω n) := by
    rw [AlgHom.coe_mapIntegralClosure, IsScalarTower.toAlgHom_apply]
  have hι : Continuous ι := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    simp only [Function.comp_def, hι_coe, coe_algebraMap_succ]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hX : powerSeriesEval p Ω (n + 1) ((1 + PowerSeries.X) ^ p - 1) =
      ι (integralRoot p Ω n - 1) := by
    simp only [map_sub, map_pow, map_add, map_one, powerSeriesEval_X, add_sub_cancel]
    congr 1
    ext1
    simp [hι_coe, coe_integralRoot]
  have hb := (isTopologicallyNilpotent_integralRoot_sub_one p Ω n).map hι
  -- Fix this instance: finding it again inside the next step exhausts the search budget.
  let : CommRing (integralClosure ℤ_[p] (padicCyclotomicField p Ω (n + 1))) := inferInstance
  have h : powerSeriesEval p Ω (n + 1) (PowerSeries.frobeniusSubst ℤ_[p] p f) =
      ι (powerSeriesEval p Ω n f) := by
    have h₁ := PowerSeries.aeval_subst (PowerSeries.hasSubst_one_add_X_pow_sub_one p)
      (continuous_powerSeriesEval p Ω (n + 1)) (hX ▸ hb) f
    have h₂ : ι (powerSeriesEval p Ω n f) = PowerSeries.aeval hb f := by
      rw [powerSeriesEval, ← AlgHom.comp_apply, PowerSeries.comp_aeval _ hι]
    rw [PowerSeries.frobeniusSubst_apply, h₁, h₂]
    -- The two evaluation points agree by `hX`.
    simp only [hX]
  rw [h, hι_coe]

/-- **Evaluation preserves integral precision.** If `p ^ r` divides `F - G`, then the values of
`F` and `G` at `ζ n - 1` are at distance at most `p ^ (-r)`. -/
theorem norm_powerSeriesEval_sub_le {f g : PowerSeries ℤ_[p]} {r : ℕ}
    (h : (p : PowerSeries ℤ_[p]) ^ r ∣ f - g) :
    ‖powerSeriesEval p Ω n f - powerSeriesEval p Ω n g‖ ≤ (p : ℝ) ^ (-r : ℤ) := by
  obtain ⟨c, hc⟩ := h
  have hp : ‖(p : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ^ r‖ =
      (p : ℝ) ^ (-r : ℤ) := by
    simpa using (norm_algebraMap_integralClosure p Ω (padicCyclotomicField p Ω n)
      ((p : ℤ_[p]) ^ r)).trans (PadicInt.norm_p_pow r)
  calc
    ‖powerSeriesEval p Ω n f - powerSeriesEval p Ω n g‖ =
        (p : ℝ) ^ (-r : ℤ) * ‖powerSeriesEval p Ω n c‖ := by
      simp only [← map_sub, hc, map_mul, map_pow, map_natCast, norm_mul, hp]
    _ ≤ (p : ℝ) ^ (-r : ℤ) :=
      mul_le_of_le_one_right (by positivity) (norm_integralClosure_le_one p Ω _)

/-- **Eventual nonvanishing.** A nonzero power series over `ℤ_p` vanishes at only finitely many of
the points `ζ n - 1`. -/
theorem eventually_powerSeriesEval_ne_zero {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    ∀ᶠ n in Filter.atTop, powerSeriesEval p Ω n f ≠ 0 := by
  -- The values at `X` of the evaluations into `Ω` are the pairwise distinct `ρ n - 1`.
  let φ (n : ℕ) : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] Ω :=
    ((padicCyclotomicField p Ω n).val.restrictScalars ℤ_[p]).comp
      ((integralClosure ℤ_[p] (padicCyclotomicField p Ω n)).val.comp (powerSeriesEval p Ω n))
  have hφ (n : ℕ) : φ n PowerSeries.X = compatibleCyclotomicRoot p Ω n - 1 := by
    simp [φ, coe_integralRoot]
  have := FaithfulSMul.trans ℤ_[p] ℚ_[p] Ω
  have : NeZero (p : Ω) := neZero_natCast_p
  have hinj : Function.Injective fun n ↦ φ n PowerSeries.X := fun m n hmn ↦ by
    simp only [hφ, sub_left_inj] at hmn
    have h := (isPrimitiveRoot_compatibleCyclotomicRoot (p := p) (K := Ω) m).unique
      (hmn ▸ isPrimitiveRoot_compatibleCyclotomicRoot n)
    exact Nat.succ_injective (Nat.pow_right_injective (Fact.out : p.Prime).two_le h)
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine ((PowerSeries.finite_setOf_algHom_eq_zero (L := Ω) hf).preimage hinj.injOn).subset
    fun n hn ↦ ⟨φ n, rfl, ?_⟩
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hn
  simp [φ, hn]

/-- **Separation by the cyclotomic points.** A power series over `ℤ_p` is determined by its values
at the points `ζ n - 1`. No single level suffices. -/
theorem eq_of_forall_powerSeriesEval_eq {f g : PowerSeries ℤ_[p]}
    (h : ∀ n, powerSeriesEval p Ω n f = powerSeriesEval p Ω n g) : f = g := by
  by_contra hfg
  obtain ⟨n, hn⟩ := (eventually_powerSeriesEval_ne_zero p Ω (sub_ne_zero.mpr hfg)).exists
  exact hn (by rw [map_sub, h, sub_self])

end Evaluation

end TauCeti.padicCyclotomicField
