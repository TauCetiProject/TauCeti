/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Separation.Hausdorff

/-!
# Beta gases on the real line

For an external potential `V : ℝ → ℝ`, an inverse temperature `β` and a number of particles `n`,
the beta gas is the probability measure on `Fin n → ℝ` whose density with respect to Lebesgue
measure is proportional to the weight
`exp (-(β n / 2) ∑ᵢ V xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This is the law of Anderson–Guionnet–Zeitouni, (2.6.1), whose potential is `β V / 2` in the
normalization used here. For `V x = x² / 2` it is the Hermite beta ensemble
`TauCeti.Probability.hermiteBetaEnsemble` (`TauCeti.Probability.betaGas_sq_div_two`), which
Anderson–Guionnet–Zeitouni, Theorem 2.5.2, identify with the unordered eigenvalue law of the GOE
and GUE at `β = 1, 2`. In their
Theorem 2.6.1 the empirical measure of the gas satisfies a large deviation principle whose rate is
the logarithmic energy `TauCeti.Probability.logarithmicEnergy` of the same potential `V`, shifted
by its minimum; neither identification is proved in this file.

The partition function is finite under a logarithmic growth condition on the potential. Since
`|x - y| ≤ (1 + |x|) (1 + |y|)` and every index lies in `n - 1` pairs, the weight is at most a
product of the one-coordinate factors `exp (-(β n / 2) V y) (1 + |y|) ^ (β (n - 1))`. If
`V y ≥ c log |y|` outside a compact set, such a factor decays like
`|y| ^ (-(β n c / 2 - β (n - 1)))`, which is integrable for every `n` once `c ≥ 2` and
`β c > 2`. In the condition of Anderson–Guionnet–Zeitouni, (2.6.2), `β c / 2` exceeds some
`β' > 1` with `β' ≥ β`, which gives both. For `V x = x² / 2` it holds for every `c`. The weight
is positive at every configuration without collisions, and these form a nonempty open set, so
the partition function of an integrable weight is positive. Dividing by it gives a probability
density invariant under permutations of the particles. For one particle the gas is the law with
density proportional to `exp (-β V / 2)`.

## Main definitions

* `TauCeti.Probability.betaGasWeight`: the unnormalized weight.
* `TauCeti.Probability.betaGasPartition`: its integral, the partition function.
* `TauCeti.Probability.betaGasPDFReal`, `TauCeti.Probability.betaGasPDF`: the normalized
  density, real- and `ℝ≥0∞`-valued.
* `TauCeti.Probability.betaGas`: the measure with that density.

## Main results

* `TauCeti.Probability.betaGasWeight_le_prod`: domination by a product of one-coordinate factors.
* `TauCeti.Probability.integrable_betaGasWeight`: under the growth condition the weight is
  integrable for every number of particles.
* `TauCeti.Probability.betaGasPartition_pos`: an integrable weight has a positive partition
  function.
* `TauCeti.Probability.isProbabilityMeasure_betaGas`.
* `TauCeti.Probability.measurePreserving_comp_perm_betaGas`: permutation invariance.
* `TauCeti.Probability.betaGas_one_map_eval_zero`: the one-particle gas.
* `TauCeti.Probability.tendsto_sq_div_two_div_log_abs`: the quadratic potential satisfies the
  growth condition for every `c`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §2.6.1, (2.6.1)–(2.6.2).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ} {n : ℕ}

/-! ### The weight -/

/-- The **unnormalized beta gas weight** `exp (-(β n / 2) ∑ᵢ V xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` on
`Fin n → ℝ`, for the external potential `V`. -/
def betaGasWeight (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  rexp (-(β * n / 2) * ∑ i, V (x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β

/-- Defining formula for `TauCeti.Probability.betaGasWeight`. -/
theorem betaGasWeight_def (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    betaGasWeight V β n x =
      rexp (-(β * n / 2) * ∑ i, V (x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := (rfl)

/-- The beta gas weight is the confining factor times the `β`-th power of the absolute
Vandermonde determinant. -/
theorem betaGasWeight_eq (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    betaGasWeight V β n x =
      rexp (-(β * n / 2) * ∑ i, V (x i)) * |(Matrix.vandermonde x).det| ^ β := by
  rw [betaGasWeight_def, Matrix.det_vandermonde, Finset.abs_prod,
    ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_sub_comm]

/-- The beta gas weight is nonnegative. -/
theorem betaGasWeight_nonneg (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ betaGasWeight V β n x := by
  rw [betaGasWeight_eq]
  positivity

/-- The beta gas weight is positive at configurations without collisions. -/
theorem betaGasWeight_pos {x : Fin n → ℝ} (hx : Function.Injective x) :
    0 < betaGasWeight V β n x := by
  rw [betaGasWeight_eq]
  exact mul_pos (exp_pos _)
    (rpow_pos_of_pos (abs_pos.2 (Matrix.det_vandermonde_ne_zero_iff.2 hx)) _)

/-- For `β ≠ 0` the beta gas weight vanishes exactly at the configurations with a collision. -/
theorem betaGasWeight_eq_zero_iff (hβ : β ≠ 0) {x : Fin n → ℝ} :
    betaGasWeight V β n x = 0 ↔ ¬Function.Injective x := by
  refine ⟨fun h hx ↦ (betaGasWeight_pos hx).ne' h, fun hx ↦ ?_⟩
  have hdet : (Matrix.vandermonde x).det = 0 :=
    by_contra fun h ↦ hx (Matrix.det_vandermonde_ne_zero_iff.1 h)
  rw [betaGasWeight_eq, hdet, abs_zero, zero_rpow hβ, mul_zero]

/-- The beta gas weight is invariant under permutations of the coordinates. -/
@[simp]
theorem betaGasWeight_comp_perm (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : betaGasWeight V β n (x ∘ σ) = betaGasWeight V β n x := by
  have hV : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [betaGasWeight_eq, betaGasWeight_eq, hV, Matrix.det_permute, abs_mul]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun i ↦ V (x i)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- For a measurable potential the beta gas weight is measurable. -/
theorem measurable_betaGasWeight (hV : Measurable V) (β : ℝ) (n : ℕ) :
    Measurable (betaGasWeight V β n) := by
  simp_rw [funext (betaGasWeight_def V β n)]
  fun_prop

/-- For a continuous potential and `β ≥ 0` the beta gas weight is continuous. -/
theorem continuous_betaGasWeight (hV : Continuous V) (hβ : 0 ≤ β) (n : ℕ) :
    Continuous (betaGasWeight V β n) := by
  simp_rw [funext (betaGasWeight_def V β n)]
  refine (continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    hV.comp (continuous_apply i)))).mul
      (continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦ ?_)
  exact (continuous_rpow_const hβ).comp ((continuous_apply i).sub (continuous_apply j)).abs

/-- The one-particle beta gas weight is `exp (-(β / 2) V x)`. -/
@[simp]
theorem betaGasWeight_one (V : ℝ → ℝ) (β : ℝ) (x : Fin 1 → ℝ) :
    betaGasWeight V β 1 x = rexp (-(β / 2) * V (x 0)) := by
  simp [betaGasWeight_eq, Matrix.det_unique, Matrix.vandermonde_apply]

/-! ### Integrability -/

/-- **Domination of the beta gas weight**: for `β ≥ 0` the weight is at most a product of
one-coordinate factors `exp (-(β n / 2) V y) (1 + |y|) ^ (β (n - 1))`, from
`|x - y| ≤ (1 + |x|) (1 + |y|)`. -/
theorem betaGasWeight_le_prod (V : ℝ → ℝ) (hβ : 0 ≤ β) (n : ℕ) (x : Fin n → ℝ) :
    betaGasWeight V β n x ≤
      ∏ i, (rexp (-(β * n / 2) * V (x i)) * (1 + |x i|) ^ (β * (n - 1))) := by
  have hpair (i j : Fin n) :
      |x i - x j| ^ β ≤ (1 + |x i|) ^ β * (1 + |x j|) ^ β := by
    rw [← Real.mul_rpow (x := 1 + |x i|) (y := 1 + |x j|) (by positivity) (by positivity)]
    gcongr
    nlinarith [abs_sub (x i) (x j), mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
  calc betaGasWeight V β n x
      ≤ rexp (-(β * n / 2) * ∑ i, V (x i)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, ((1 + |x i|) ^ β * (1 + |x j|) ^ β) := by
        rw [betaGasWeight_def]
        gcongr with i _ j _
        exact hpair i j
    _ = _ := by
        -- each particle lies in `n - 1` pairs
        rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (f := fun _ i ↦ (1 + |x i|) ^ β),
          Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := i.pos
        rw [Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub (by omega),
          Nat.cast_one]

/-- A one-coordinate factor `exp (-a V y) (1 + |y|) ^ b` is integrable when `V y ≥ c log |y|`
outside a compact set and `a c - b > 1`. -/
private theorem integrable_exp_neg_mul_mul_one_add_abs_rpow (hV : LowerSemicontinuous V)
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (habc : b + 1 < a * c)
    (hVc : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) :
    Integrable (fun y ↦ rexp (-a * V y) * (1 + |y|) ^ b) := by
  -- the potential minus `c log (1 + |y|)`, scaled by `a`, is bounded below
  set h : ℝ → ℝ := fun y ↦ a * V y - a * c * Real.log (1 + |y|) with hh
  have hlog : Continuous fun y : ℝ ↦ Real.log (1 + |y|) :=
    (continuous_const.add continuous_abs).log fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'
  have hlsc : LowerSemicontinuous h :=
    ((continuous_const_mul a).comp_lowerSemicontinuous hV (monotone_mul_left_of_nonneg ha)).add
      (continuous_const.mul hlog).neg.lowerSemicontinuous
  have habs : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).congr Real.norm_eq_abs
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp (hVc.and (habs.eventually_gt_atTop 1))
  obtain ⟨m, hm⟩ := (hlsc.lowerSemicontinuousOn K).bddBelow_of_isCompact hK
  have hbound (y : ℝ) : min m (-(a * c * Real.log 2)) ≤ h y := by
    by_cases hy : y ∈ K
    · exact (min_le_left _ _).trans (hm ⟨y, hy, rfl⟩)
    obtain ⟨hyV, hy1⟩ := hKc hy
    refine (min_le_right _ _).trans ?_
    have hy0 : 0 < |y| := by linarith
    -- outside `K`, `c log (1 + |y|) ≤ c (log 2 + log |y|) ≤ c log 2 + V y`
    have hcV : c * Real.log |y| ≤ V y := (le_div_iff₀ (Real.log_pos hy1)).mp hyV
    have h2 : Real.log (1 + |y|) ≤ Real.log 2 + Real.log |y| := by
      rw [← Real.log_mul two_ne_zero hy0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left h2 hc
    simp only [hh]
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  set M := min m (-(a * c * Real.log 2))
  refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := a * c - b) (by simp; linarith)).const_mul (rexp (-M)))
    ((((hV.measurable.const_mul (-a)).exp).mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hy : 0 < 1 + |y| := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  -- `exp (-a V y) = exp (-h y) (1 + |y|) ^ (-a c)`
  have hsplit : rexp (-a * V y) = rexp (-h y) * (1 + |y|) ^ (-(a * c)) := by
    rw [Real.rpow_def_of_pos hy, ← exp_add, hh]
    ring_nf
  rw [hsplit, mul_assoc, ← Real.rpow_add hy, show -(a * c) + b = -(a * c - b) by ring]
  gcongr
  linarith [hbound y]

/-- **The beta gas weight is integrable under logarithmic growth** of the potential: if `V` is
lower semicontinuous and `V x ≥ c log |x|` outside a compact set, with `c ≥ 2` and `β c > 2`,
then the weight is integrable for every number of particles. -/
theorem integrable_betaGasWeight (hV : LowerSemicontinuous V) {c : ℝ} (hc : 2 ≤ c)
    (hβc : 2 < β * c) (hVc : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) (n : ℕ) :
    Integrable (betaGasWeight V β n) := by
  have hβ : 0 < β := by nlinarith
  refine Integrable.mono' (Integrable.fintype_prod (f := fun _ y ↦
      rexp (-(β * n / 2) * V y) * (1 + |y|) ^ (β * (n - 1))) fun i ↦ ?_)
    (measurable_betaGasWeight hV.measurable β n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    refine integrable_exp_neg_mul_mul_one_add_abs_rpow hV (by positivity) (by linarith) ?_ hVc
    nlinarith [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.2 hn)) (sub_nonneg.2 hc)]
  · rw [Real.norm_of_nonneg (betaGasWeight_nonneg V β n x)]
    exact betaGasWeight_le_prod V hβ.le n x

/-- The quadratic potential `x² / 2` grows faster than every multiple of `log |x|`, so it
satisfies the growth condition of `TauCeti.Probability.integrable_betaGasWeight` for every `c`. -/
theorem tendsto_sq_div_two_div_log_abs :
    Tendsto (fun x : ℝ ↦ x ^ 2 / 2 / Real.log |x|) (cocompact ℝ) atTop := by
  have habs : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).congr Real.norm_eq_abs
  refine tendsto_atTop_mono' _ ?_ (habs.atTop_div_const two_pos)
  filter_upwards [habs.eventually_gt_atTop 1] with x hx
  have hlog := Real.log_pos hx
  -- `0 < log |x| ≤ |x|`, so `x² / (2 log |x|) ≥ |x| / 2`
  have hle : Real.log |x| ≤ |x| := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [div_div, le_div_iff₀ (by positivity), ← sq_abs]
  nlinarith

/-! ### The partition function and the normalized density -/

/-- The **partition function** of the beta gas, the integral of
`TauCeti.Probability.betaGasWeight` over `Fin n → ℝ`. -/
def betaGasPartition (V : ℝ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ∫ x, betaGasWeight V β n x

/-- Defining formula for `TauCeti.Probability.betaGasPartition`. -/
theorem betaGasPartition_def (V : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    betaGasPartition V β n = ∫ x, betaGasWeight V β n x := (rfl)

/-- The partition function of an integrable beta gas weight is positive. -/
theorem betaGasPartition_pos (h : Integrable (betaGasWeight V β n)) :
    0 < betaGasPartition V β n := by
  rw [betaGasPartition_def, integral_pos_iff_support_of_nonneg (betaGasWeight_nonneg V β n) h]
  -- the configurations without collisions form a nonempty open set where the weight is positive
  refine ((TauCeti.isOpen_setOf_injective (ι := Fin n) (Y := ℝ)).measure_pos volume
    ⟨fun i ↦ (i : ℝ), fun i j h ↦ Fin.ext (Nat.cast_injective h)⟩).trans_le
    (measure_mono fun x hx ↦ (betaGasWeight_pos hx).ne')

/-- The partition function of the one-particle beta gas is `∫ exp (-(β / 2) V)`. -/
@[simp]
theorem betaGasPartition_one (V : ℝ → ℝ) (β : ℝ) :
    betaGasPartition V β 1 = ∫ y, rexp (-(β / 2) * V y) := by
  rw [betaGasPartition_def, funext (betaGasWeight_one V β)]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (g := fun y ↦ rexp (-(β / 2) * V y))

/-- The **normalized beta gas density**, the weight divided by the partition function. -/
def betaGasPDFReal (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (betaGasPartition V β n)⁻¹ * betaGasWeight V β n x

/-- Defining formula for `TauCeti.Probability.betaGasPDFReal`. -/
theorem betaGasPDFReal_def (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    betaGasPDFReal V β n x = (betaGasPartition V β n)⁻¹ * betaGasWeight V β n x := (rfl)

/-- The `ℝ≥0∞`-valued normalized beta gas density. -/
def betaGasPDF (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (betaGasPDFReal V β n x)

/-- Defining formula for `TauCeti.Probability.betaGasPDF`. -/
theorem betaGasPDF_def (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    betaGasPDF V β n x = ENNReal.ofReal (betaGasPDFReal V β n x) := (rfl)

/-- The normalized beta gas density is nonnegative. -/
theorem betaGasPDFReal_nonneg (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ betaGasPDFReal V β n x :=
  mul_nonneg (inv_nonneg.2 (integral_nonneg (betaGasWeight_nonneg V β n)))
    (betaGasWeight_nonneg V β n x)

/-- For a measurable potential the normalized beta gas density is measurable. -/
theorem measurable_betaGasPDFReal (hV : Measurable V) (β : ℝ) (n : ℕ) :
    Measurable (betaGasPDFReal V β n) :=
  (measurable_betaGasWeight hV β n).const_mul _

/-- For a measurable potential the `ℝ≥0∞`-valued normalized beta gas density is measurable. -/
theorem measurable_betaGasPDF (hV : Measurable V) (β : ℝ) (n : ℕ) :
    Measurable (betaGasPDF V β n) :=
  (measurable_betaGasPDFReal hV β n).ennreal_ofReal

/-- The real normalized beta gas density is invariant under permutations of the coordinates. -/
@[simp]
theorem betaGasPDFReal_comp_perm (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : betaGasPDFReal V β n (x ∘ σ) = betaGasPDFReal V β n x := by
  rw [betaGasPDFReal_def, betaGasWeight_comp_perm, betaGasPDFReal_def]

/-- The normalized beta gas density is invariant under permutations of the coordinates. -/
@[simp]
theorem betaGasPDF_comp_perm (V : ℝ → ℝ) (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : betaGasPDF V β n (x ∘ σ) = betaGasPDF V β n x := by
  rw [betaGasPDF_def, betaGasPDFReal_comp_perm, betaGasPDF_def]

/-- An integrable beta gas weight gives an integrable normalized density. -/
theorem integrable_betaGasPDFReal (h : Integrable (betaGasWeight V β n)) :
    Integrable (betaGasPDFReal V β n) :=
  h.const_mul _

/-- An integrable beta gas weight gives a normalized density of integral `1`. -/
theorem integral_betaGasPDFReal (h : Integrable (betaGasWeight V β n)) :
    ∫ x, betaGasPDFReal V β n x = 1 := by
  simp_rw [betaGasPDFReal_def]
  rw [integral_const_mul, ← betaGasPartition_def, inv_mul_cancel₀ (betaGasPartition_pos h).ne']

/-- An integrable beta gas weight gives an `ℝ≥0∞`-valued density of total mass `1`. -/
theorem lintegral_betaGasPDF (h : Integrable (betaGasWeight V β n)) :
    ∫⁻ x, betaGasPDF V β n x = 1 := by
  simp_rw [betaGasPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_betaGasPDFReal h)
      (Eventually.of_forall (betaGasPDFReal_nonneg V β n)),
    integral_betaGasPDFReal h, ENNReal.ofReal_one]

/-! ### The beta gas -/

/-- The **beta gas** with potential `V`, inverse temperature `β` and `n` particles: the measure
on `Fin n → ℝ` with density `TauCeti.Probability.betaGasPDF V β n` with respect to Lebesgue
measure. It is a probability measure when the weight is integrable
(`TauCeti.Probability.isProbabilityMeasure_betaGas`). -/
def betaGas (V : ℝ → ℝ) (β : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity (betaGasPDF V β n)

/-- Defining formula for `TauCeti.Probability.betaGas`. -/
theorem betaGas_def (V : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    betaGas V β n = volume.withDensity (betaGasPDF V β n) := (rfl)

/-- An integrable beta gas weight gives a probability measure. -/
theorem isProbabilityMeasure_betaGas (h : Integrable (betaGasWeight V β n)) :
    IsProbabilityMeasure (betaGas V β n) :=
  ⟨by rw [betaGas_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_betaGasPDF h]⟩

/-- Integrating against the beta gas of a measurable potential is integrating against its real
density with respect to Lebesgue measure. -/
theorem integral_betaGas_eq_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hV : Measurable V) (β : ℝ) (n : ℕ) (f : (Fin n → ℝ) → E) :
    ∫ x, f x ∂betaGas V β n = ∫ x, betaGasPDFReal V β n x • f x := by
  rw [betaGas_def, integral_withDensity_eq_integral_toReal_smul (measurable_betaGasPDF hV β n)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [betaGasPDF_def, ENNReal.toReal_ofReal (betaGasPDFReal_nonneg V β n _)]

/-- The beta gas is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_betaGas (V : ℝ → ℝ) (β : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (betaGas V β n) (betaGas V β n) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ)
  have he : ⇑e = fun x ↦ x ∘ σ := by
    ext x i
    rw [← MeasurableEquiv.coe_toEquiv]
    exact Equiv.arrowCongr'_apply σ.symm (Equiv.refl ℝ) x i
  have hvol : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' σ.symm (.refl ℝ) (.id volume)
  have hpdf : betaGasPDF V β n ∘ e = betaGasPDF V β n := by
    funext x
    simp [he]
  rw [← he]
  refine ⟨e.measurable, ?_⟩
  conv_lhs => rw [betaGas_def, ← hpdf]
  rw [e.measurableEmbedding.map_withDensity_comp, hvol.map_eq, betaGas_def]

/-- **The one-particle beta gas**: its law is the measure on `ℝ` with density
`exp (-(β / 2) V)` divided by its integral. -/
theorem betaGas_one_map_eval_zero (V : ℝ → ℝ) (β : ℝ) :
    (betaGas V β 1).map (fun x ↦ x 0) = volume.withDensity fun y ↦
      ENNReal.ofReal ((∫ t, rexp (-(β / 2) * V t))⁻¹ * rexp (-(β / 2) * V y)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ⇑e = fun x ↦ x 0 := by
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have hvol : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpdf : betaGasPDF V β 1 = (fun y ↦
      ENNReal.ofReal ((∫ t, rexp (-(β / 2) * V t))⁻¹ * rexp (-(β / 2) * V y))) ∘ e := by
    funext x
    simp [betaGasPDF_def, betaGasPDFReal_def, he]
  rw [← he, betaGas_def, hpdf, e.measurableEmbedding.map_withDensity_comp, hvol.map_eq]

end TauCeti.Probability
