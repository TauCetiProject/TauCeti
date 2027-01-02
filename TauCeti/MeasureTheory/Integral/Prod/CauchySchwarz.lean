/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Cauchy–Schwarz inequality for averages of products

Let `R z x` be a kernel on `Ω × X`, let `P i` be finitely many finite measures on `Ω` and let `w i`
be scalar weights. The mean square in `x` of the weighted sum of averages `∫ z, R z x ∂P i` is a sum
over pairs of indices of averages of `R z x * conj (R z' x)` over independent `z` and `z'`
(`TauCeti.integral_norm_sq_sum_mul_integral_eq`). The Cauchy–Schwarz inequality in `x` therefore
removes a factor `f x` that does not depend on `z`, at the cost of duplicating `z` and the index:

`‖∑ i, w i * ∫ z, ∫ x, f x * R z x ∂μ ∂P i‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) *`
`  ∑ i, ∑ j, re (w i * conj (w j) * ∫ (z, z'), ∫ x, R z x * conj (R z' x) ∂μ ∂(P i).prod (P j))`

(`TauCeti.sq_norm_sum_mul_integral_integral_mul_le`). This is the step by which repeated
applications of the Cauchy–Schwarz inequality eliminate bounded functions from multilinear averages
in additive combinatorics.
-/

public section

open MeasureTheory ComplexConjugate RCLike

namespace TauCeti

variable {X Ω ι 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  {μ : Measure X} [SFinite μ] {P : ι → Measure Ω} [∀ i, IsFiniteMeasure (P i)] {R : Ω → X → 𝕜}

/-- The mean square of a weighted sum of averages `∫ z, R z x ∂P i` of a square-integrable kernel,
as a sum over pairs of indices of averages over pairs of independent points. -/
theorem integral_norm_sq_sum_mul_integral_eq (w : ι → 𝕜)
    (hR : ∀ i, MemLp (Function.uncurry R) 2 ((P i).prod μ)) :
    ∫ x, ‖∑ i, w i * ∫ z, R z x ∂P i‖ ^ 2 ∂μ = ∑ i, ∑ j, re (w i * conj (w j) *
      ∫ p : Ω × Ω, ∫ x, R p.1 x * conj (R p.2 x) ∂μ ∂((P i).prod (P j))) := by
  have hint (i j : ι) : Integrable (Function.uncurry fun (p : Ω × Ω) x ↦
      R p.1 x * conj (R p.2 x)) (((P i).prod (P j)).prod μ) :=
    (((hR i).comp_fst (P j)).comp_measurePreserving
      (measurePreserving_prodRightComm (P i) (P j) μ)).integrable_mul
      (((hR j).comp_snd (P i)).comp_measurePreserving
        (measurePreserving_prodAssoc (P i) (P j) μ)).star
  have hsq (x : X) : ‖∑ i, w i * ∫ z, R z x ∂P i‖ ^ 2 = ∑ i, ∑ j, re (w i * conj (w j) *
      ∫ p : Ω × Ω, R p.1 x * conj (R p.2 x) ∂((P i).prod (P j))) := by
    rw [← ofReal_re (K := 𝕜) (_ ^ 2), ofReal_pow, ← mul_conj, map_sum, Finset.sum_mul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg re ?_
    rw [integral_prod_mul (fun z ↦ R z x) fun z ↦ conj (R z x), integral_conj, map_mul]
    ring
  have hre (i j : ι) : Integrable (fun x ↦ w i * conj (w j) *
      ∫ p : Ω × Ω, R p.1 x * conj (R p.2 x) ∂((P i).prod (P j))) μ :=
    (hint i j).integral_prod_right.const_mul _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hre i j).re]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hre i j).re]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_re (hre i j), integral_const_mul, integral_integral_swap (hint i j)]

/-- **The Cauchy–Schwarz inequality for averages of products.** For `f` in `L²(μ)` and a
square-integrable kernel `R`, the square of a weighted sum of averages of `f x * R z x` is at most
the mean square of `f` times a sum over pairs of indices of averages of `R z x * conj (R z' x)`, in
which `f` no longer appears. -/
theorem sq_norm_sum_mul_integral_integral_mul_le (w : ι → 𝕜) {f : X → 𝕜} (hf : MemLp f 2 μ)
    (hR : ∀ i, MemLp (Function.uncurry R) 2 ((P i).prod μ)) :
    ‖∑ i, w i * ∫ z, ∫ x, f x * R z x ∂μ ∂P i‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) *
      ∑ i, ∑ j, re (w i * conj (w j) *
        ∫ p : Ω × Ω, ∫ x, R p.1 x * conj (R p.2 x) ∂μ ∂((P i).prod (P j))) := by
  rw [← integral_norm_sq_sum_mul_integral_eq w hR]
  have hA (i : ι) : MemLp (fun x ↦ w i * ∫ z, R z x ∂P i) 2 μ :=
    (((hR i).comp_measurePreserving Measure.measurePreserving_swap).integral_prod_left
      one_le_two).const_mul (w i)
  have hS : MemLp (fun x ↦ ∑ i, w i * ∫ z, R z x ∂P i) 2 μ := memLp_finsetSum _ fun i _ ↦ hA i
  -- Move the weighted sum of averages over `z` inside the integral over `x`.
  have h : ∑ i, w i * ∫ z, ∫ x, f x * R z x ∂μ ∂P i =
      ∫ x, f x * ∑ i, w i * ∫ z, R z x ∂P i ∂μ := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ show Integrable (fun x ↦ f x * _) μ from
      hf.integrable_mul (hA i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_integral_swap ((hf.comp_snd (P i)).integrable_mul (hR i)), ← integral_const_mul]
    simp only [integral_const_mul, mul_left_comm]
  calc _ ≤ (∫ x, ‖f x‖ * ‖∑ i, w i * ∫ z, R z x ∂P i‖ ∂μ) ^ 2 := by
        rw [h]
        gcongr
        simpa only [norm_mul] using norm_integral_le_integral_norm (μ := μ)
          fun x ↦ f x * ∑ i, w i * ∫ z, R z x ∂P i
    _ ≤ _ := sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hS.norm

end TauCeti
