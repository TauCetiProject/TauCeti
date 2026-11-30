/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The reciprocal quadratic product on the real line

Summable weights give locally uniform convergence of the quadratic product.
If the weights are positive, every finite prefix supplies a polynomial decay
estimate for the reciprocal product. Consequently all polynomial moments of
the reciprocal product are integrable.

This is the real-axis product in Dixmier–Malliavin, §2.2, where the weights
are the inverse squares of the chosen scales.
-/

open Filter MeasureTheory Set Topology

namespace TauCeti.DixmierMalliavin

/-- The real-axis reciprocal quadratic product with coefficient sequence `w`. -/
@[expose]
public noncomputable def reciprocalQuadraticProduct (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∏' j, (1 + w j * x ^ 2))⁻¹

/-- The quadratic product converges uniformly on every compact subset of the real axis. -/
public theorem hasProdUniformlyOn_quadratic (w : ℕ → ℝ) (hw : Summable w)
    {K : Set ℝ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun j x ↦ 1 + w j * x ^ 2)
      (fun x ↦ ∏' j, (1 + w j * x ^ 2)) K := by
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hK.bddAbove_image
    (show ContinuousOn (fun x : ℝ ↦ x ^ 2) K from (continuous_id.pow 2).continuousOn))
  refine Summable.hasProdUniformlyOn_nat_one_add hK (hw.abs.mul_right C)
    (.of_forall fun n x hx ↦ ?_) (fun n ↦ (continuous_const.mul (continuous_id.pow 2)).continuousOn)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_left (hC _ (mem_image_of_mem _ hx)) (abs_nonneg _)

private theorem quadratic_multipliable (w : ℕ → ℝ) (hw : Summable w) (x : ℝ) :
    Multipliable fun j ↦ (1 + w j * x ^ 2) :=
  ((hasProdUniformlyOn_quadratic w hw isCompact_singleton).hasProd (mem_singleton x)).multipliable

/-- Every finite prefix bounds the infinite product from below for nonnegative weights. -/
public theorem prefix_le_quadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) (s : Finset ℕ) :
    (∏ j ∈ s, (1 + w j * x ^ 2)) ≤ ∏' j, (1 + w j * x ^ 2) :=
  Multipliable.prod_le_tprod_of_nonneg
    (fun j _ ↦ by positivity [h₀ j])
    (fun j _ ↦ le_add_of_nonneg_right (mul_nonneg (h₀ j) (sq_nonneg x)))
    (quadratic_multipliable w hw x)

/-- The reciprocal has positive values for nonnegative weights. -/
public theorem reciprocalQuadraticProduct_pos (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) : 0 < reciprocalQuadraticProduct w x := by
  have h := prefix_le_quadraticProduct w hw h₀ x ∅
  simp only [Finset.prod_empty] at h
  exact inv_pos.mpr (zero_lt_one.trans_le h)

/-- For nonnegative weights, the reciprocal is continuous. -/
public theorem continuous_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) : Continuous (reciprocalQuadraticProduct w) := by
  have hC : Continuous (fun x ↦ ∏' j, (1 + w j * x ^ 2)) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    let K := Metric.closedBall x 1
    have hu := (hasProdUniformlyOn_quadratic w hw (isCompact_closedBall x 1))
      |>.tendstoUniformlyOn_finsetRange
    have hc : ContinuousOn (fun y ↦ ∏' j, (1 + w j * y ^ 2)) K :=
      hu.continuousOn (Eventually.of_forall (fun n ↦
        (continuous_finsetProd (Finset.range n) fun j _ ↦ continuous_const.add
          (continuous_const.mul (continuous_id.pow 2))).continuousOn)).frequently
    exact hc.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)
  refine hC.inv₀ fun x ↦ ?_
  have hp := prefix_le_quadraticProduct w hw h₀ x ∅
  simp only [Finset.prod_empty] at hp
  exact (zero_lt_one.trans_le hp).ne'

/-- A positive finite prefix gives a bound at any prescribed even decay order. -/
public theorem reciprocalQuadraticProduct_le_inv_pow (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 < w j) (n : ℕ) (x : ℝ) :
    reciprocalQuadraticProduct w x ≤
      (∏ j ∈ Finset.range n, min 1 (w j))⁻¹ * ((1 + x ^ 2) ^ n)⁻¹ := by
  have hfactor (j : ℕ) : min 1 (w j) * (1 + x ^ 2) ≤ 1 + w j * x ^ 2 := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg x))
  have hp₀ : 0 < ∏ j ∈ Finset.range n, min 1 (w j) :=
    Finset.prod_pos fun j _ ↦ lt_min zero_lt_one (h₀ j)
  have hprod := Finset.prod_le_prod₀
    (s := Finset.range n) (fun j _ ↦
      mul_nonneg (le_min zero_le_one (h₀ j).le) (by positivity)) (fun j _ ↦ hfactor j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hle := hprod.trans (prefix_le_quadraticProduct w hw (fun j ↦ (h₀ j).le) x (Finset.range n))
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) hle

/-- All polynomial moments of the reciprocal quadratic product are integrable. -/
public theorem integrable_abs_pow_mul_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 < w j) (m : ℕ) :
    Integrable fun x ↦ |x| ^ m * reciprocalQuadraticProduct w x := by
  let C := (∏ j ∈ Finset.range (m + 1), min 1 (w j))⁻¹
  have hc : Continuous (fun x ↦ |x| ^ m * reciprocalQuadraticProduct w x) :=
    (continuous_id.abs.pow m).mul (continuous_reciprocalQuadraticProduct w hw (fun j ↦ (h₀ j).le))
  refine (integrable_inv_one_add_sq.fun_smul C).mono' hc.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hp := reciprocalQuadraticProduct_pos w hw (fun j ↦ (h₀ j).le) x
  have hpow : |x| ^ m ≤ (1 + x ^ 2) ^ m := by
    apply pow_le_pow_left₀ (abs_nonneg x)
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hp.le), smul_eq_mul]
  calc
    _ ≤ (1 + x ^ 2) ^ m * (C * ((1 + x ^ 2) ^ (m + 1))⁻¹) :=
      mul_le_mul hpow (reciprocalQuadraticProduct_le_inv_pow w hw h₀ (m + 1) x)
        hp.le (by positivity)
    _ = _ := by
      rw [pow_succ (1 + x ^ 2) m]
      field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]

section FrequencyLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplying the reciprocal by increasingly long quadratic prefixes converges weakly
to the constant multiplier one, against any integrable frequency test. -/
public theorem tendsto_integral_quadraticPrefix_mul_reciprocal (w : ℕ → ℝ)
    (hw : Summable w) (h₀ : ∀ j, 0 ≤ w j) {φ : ℝ → V} (hφ : Integrable φ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ((∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
      reciprocalQuadraticProduct w x) • φ x) atTop (𝓝 (∫ x, φ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖) (fun n ↦ ?_)
    hφ.norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · have hc : Continuous fun x ↦ (∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
        reciprocalQuadraticProduct w x :=
      (continuous_finsetProd _ fun j _ ↦ continuous_const.add
        (continuous_const.mul (continuous_id.pow 2))).mul
        (continuous_reciprocalQuadraticProduct w hw h₀)
    exact hc.aestronglyMeasurable.smul hφ.aestronglyMeasurable
  · have hr := reciprocalQuadraticProduct_pos w hw h₀ x
    have hp : 0 ≤ ∏ j ∈ Finset.range n, (1 + w j * x ^ 2) :=
      Finset.prod_nonneg (fun j _ ↦ by positivity [h₀ j])
    have hb := mul_le_mul_of_nonneg_right
      (prefix_le_quadraticProduct w hw h₀ x (Finset.range n)) hr.le
    change _ ≤ (∏' j, (1 + w j * x ^ 2)) * (∏' j, (1 + w j * x ^ 2))⁻¹ at hb
    rw [mul_inv_cancel₀ (inv_pos.mp hr).ne'] at hb
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · have ht := (quadratic_multipliable w hw x).hasProd.tendsto_prod_nat.mul_const
      (reciprocalQuadraticProduct w x)
    have ht' : Tendsto (fun n ↦ (∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
        reciprocalQuadraticProduct w x) atTop (𝓝 1) := by
      have he : (∏' j, (1 + w j * x ^ 2)) * reciprocalQuadraticProduct w x = 1 :=
        mul_inv_cancel₀ (inv_pos.mp (reciprocalQuadraticProduct_pos w hw h₀ x)).ne'
      simpa only [he] using ht
    simpa only [one_smul] using ht'.smul
      (show Tendsto (fun _ : ℕ ↦ φ x) atTop (𝓝 (φ x)) from tendsto_const_nhds)

end FrequencyLimit

end TauCeti.DixmierMalliavin
