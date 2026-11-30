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
the reciprocal product are integrable. For nonnegative weights the reciprocal
is continuous, and multiplying it by growing finite prefixes tends to the
constant multiplier one against every integrable frequency test.

This is the real-axis product in Dixmier–Malliavin, §2.2, where the weights
are the inverse squares of the chosen scales.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2.2 and Lemma 2.5.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf), §2.2 and Lemma 2.5.
-/

open Filter MeasureTheory Set Topology

namespace TauCeti.DixmierMalliavin

/-- The real-axis reciprocal quadratic product with coefficient sequence `w`. -/
public noncomputable def reciprocalQuadraticProduct (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∏' j, (1 + w j * x ^ 2))⁻¹

/-- The reciprocal product is the inverse of the corresponding infinite product. -/
public theorem reciprocalQuadraticProduct_eq_inv_tprod (w : ℕ → ℝ) (x : ℝ) :
    reciprocalQuadraticProduct w x = (∏' j, (1 + w j * x ^ 2))⁻¹ := by
  simp only [reciprocalQuadraticProduct]

/-- Each quadratic factor is even, hence so is the reciprocal product. -/
@[simp] public theorem reciprocalQuadraticProduct_neg (w : ℕ → ℝ) (x : ℝ) :
    reciprocalQuadraticProduct w (-x) = reciprocalQuadraticProduct w x := by
  simp only [reciprocalQuadraticProduct_eq_inv_tprod, neg_sq]

/-- At frequency zero all quadratic factors equal one. -/
@[simp] public theorem reciprocalQuadraticProduct_zero (w : ℕ → ℝ) :
    reciprocalQuadraticProduct w 0 = 1 := by
  simp [reciprocalQuadraticProduct_eq_inv_tprod]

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

/-- The quadratic factors are multipliable at every real point for summable weights. -/
public theorem multipliable_one_add_mul_sq (w : ℕ → ℝ) (hw : Summable w) (x : ℝ) :
    Multipliable fun j ↦ (1 + w j * x ^ 2) :=
  ((hasProdUniformlyOn_quadratic w hw isCompact_singleton).hasProd (mem_singleton x)).multipliable

/-- Every finite prefix bounds the infinite product from below for nonnegative weights. -/
public theorem prod_le_tprod_one_add_mul_sq (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) (s : Finset ℕ) :
    (∏ j ∈ s, (1 + w j * x ^ 2)) ≤ ∏' j, (1 + w j * x ^ 2) :=
  Multipliable.prod_le_tprod_of_nonneg
    (fun j _ ↦ by positivity [h₀ j])
    (fun j _ ↦ le_add_of_nonneg_right (mul_nonneg (h₀ j) (sq_nonneg x)))
    (multipliable_one_add_mul_sq w hw x)

/-- The infinite product is at least one for nonnegative weights. -/
public theorem one_le_tprod_one_add_mul_sq (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) : 1 ≤ ∏' j, (1 + w j * x ^ 2) := by
  simpa only [Finset.prod_empty] using prod_le_tprod_one_add_mul_sq w hw h₀ x ∅

/-- The infinite product is nonzero for nonnegative weights. -/
public theorem tprod_one_add_mul_sq_ne_zero (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) : (∏' j, (1 + w j * x ^ 2)) ≠ 0 :=
  (zero_lt_one.trans_le (one_le_tprod_one_add_mul_sq w hw h₀ x)).ne'

/-- The infinite product cancels its reciprocal for nonnegative weights. -/
public theorem tprod_mul_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) :
    (∏' j, (1 + w j * x ^ 2)) * reciprocalQuadraticProduct w x = 1 := by
  rw [reciprocalQuadraticProduct_eq_inv_tprod, mul_inv_cancel₀
    (tprod_one_add_mul_sq_ne_zero w hw h₀ x)]

/-- The reciprocal has positive values for nonnegative weights. -/
public theorem reciprocalQuadraticProduct_pos (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) : 0 < reciprocalQuadraticProduct w x := by
  rw [reciprocalQuadraticProduct_eq_inv_tprod]
  exact inv_pos.mpr (zero_lt_one.trans_le (one_le_tprod_one_add_mul_sq w hw h₀ x))

/-- The reciprocal is at most one for nonnegative weights. -/
public theorem reciprocalQuadraticProduct_le_one (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) (x : ℝ) : reciprocalQuadraticProduct w x ≤ 1 := by
  rw [reciprocalQuadraticProduct_eq_inv_tprod]
  simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_tprod_one_add_mul_sq w hw h₀ x)

/-- Finite products of the quadratic factors are continuous. -/
public theorem continuous_prod_one_add_mul_sq (w : ℕ → ℝ) (s : Finset ℕ) :
    Continuous fun x ↦ ∏ j ∈ s, (1 + w j * x ^ 2) :=
  continuous_finsetProd _ fun _ _ ↦ continuous_const.add
    (continuous_const.mul (continuous_id.pow 2))

/-- The infinite product is continuous for summable weights. -/
public theorem continuous_tprod_one_add_mul_sq (w : ℕ → ℝ) (hw : Summable w) :
    Continuous fun x ↦ ∏' j, (1 + w j * x ^ 2) := by
  have h := hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    fun K _ hK ↦ hasProdUniformlyOn_quadratic w hw hK
  exact continuousOn_univ.mp (h.tendstoLocallyUniformlyOn_finsetRange.continuousOn
    (Eventually.of_forall fun n ↦ (continuous_prod_one_add_mul_sq w (Finset.range n)).continuousOn
      ).frequently)

/-- For nonnegative weights, the reciprocal is continuous. -/
public theorem continuous_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 ≤ w j) : Continuous (reciprocalQuadraticProduct w) := by
  convert (continuous_tprod_one_add_mul_sq w hw).inv₀
    (tprod_one_add_mul_sq_ne_zero w hw h₀) using 1
  exact funext (reciprocalQuadraticProduct_eq_inv_tprod w)

/-- A positive finite prefix gives a bound at any prescribed even decay order
(Dixmier–Malliavin, Lemma 2.5). -/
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
  have hle := hprod.trans (prod_le_tprod_one_add_mul_sq w hw (fun j ↦ (h₀ j).le) x (Finset.range n))
  rw [reciprocalQuadraticProduct_eq_inv_tprod, ← mul_inv]
  exact inv_anti₀ (by positivity) hle

/-- All polynomial moments of the reciprocal quadratic product are integrable
(Dixmier–Malliavin, Lemma 2.5). -/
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
public theorem tendsto_integral_prod_mul_reciprocalQuadraticProduct_smul (w : ℕ → ℝ)
    (hw : Summable w) (h₀ : ∀ j, 0 ≤ w j) {φ : ℝ → V} (hφ : Integrable φ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ((∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
      reciprocalQuadraticProduct w x) • φ x) atTop (𝓝 (∫ x, φ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖) (fun n ↦ ?_)
    hφ.norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · have hc : Continuous fun x ↦ (∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
        reciprocalQuadraticProduct w x :=
      (continuous_prod_one_add_mul_sq w (Finset.range n)).mul
        (continuous_reciprocalQuadraticProduct w hw h₀)
    exact hc.aestronglyMeasurable.smul hφ.aestronglyMeasurable
  · have hr := reciprocalQuadraticProduct_pos w hw h₀ x
    have hp : 0 ≤ ∏ j ∈ Finset.range n, (1 + w j * x ^ 2) :=
      Finset.prod_nonneg (fun j _ ↦ by positivity [h₀ j])
    have hb := mul_le_mul_of_nonneg_right
      (prod_le_tprod_one_add_mul_sq w hw h₀ x (Finset.range n)) hr.le
    rw [tprod_mul_reciprocalQuadraticProduct w hw h₀ x] at hb
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · have ht := (multipliable_one_add_mul_sq w hw x).hasProd.tendsto_prod_nat.mul_const
      (reciprocalQuadraticProduct w x)
    have ht' : Tendsto (fun n ↦ (∏ j ∈ Finset.range n, (1 + w j * x ^ 2)) *
        reciprocalQuadraticProduct w x) atTop (𝓝 1) := by
      simpa only [tprod_mul_reciprocalQuadraticProduct w hw h₀ x] using ht
    simpa only [one_smul] using ht'.smul
      (show Tendsto (fun _ : ℕ ↦ φ x) atTop (𝓝 (φ x)) from tendsto_const_nhds)

end FrequencyLimit

end TauCeti.DixmierMalliavin
