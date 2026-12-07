/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Averaging on a probability product

Integrating along the probability factor maps `Lᵖ` on a product to `Lᵖ` on its first factor
for `1 ≤ p`. The formulas for `p = 1` and `p = ∞` identify both endpoint operators with
the same slice integral on their common domain.

## Main declarations

* `MeasureTheory.Lp.averageProduct`: the bounded linear averaging map.
* `MeasureTheory.Lp.coeFn_averageProduct`: its slice integral formula.
* `MeasureTheory.Lp.opNorm_averageProduct_le`: the averaging operator is a contraction.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 6.6.
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem norm_toLp_integral_prod_right_le (f : Lp E p (μ.prod ν)) :
    ‖((Lp.memLp f).integral_prod_right Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_integral_prod_right_le Fact.out (Lp.memLp f).aestronglyMeasurable)

/-- Integrating the probability factor defines a contractive averaging map on `Lᵖ`.
The Bochner integral is zero for incomplete value spaces. The recovery of functions
pulled back from the first factor requires completeness. -/
def Lp.averageProduct : Lp E p (μ.prod ν) →L[ℝ] Lp E p μ := by
  let A (f : Lp E p (μ.prod ν)) : Lp E p μ :=
    ((Lp.memLp f).integral_prod_right Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)
  have hA (f : Lp E p (μ.prod ν)) : (⇑(A f)) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν :=
    ((Lp.memLp f).integral_prod_right Fact.out).coeFn_toLp
  let L : Lp E p (μ.prod ν) →ₗ[ℝ] Lp E p μ :=
    { toFun := A
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hA (f + g), hA f, hA g, Lp.coeFn_add (A f) (A g),
          (Lp.coeFn_add f g).integral_prod_right, (Lp.memLp f).ae_memLp_prod_right,
          (Lp.memLp g).ae_memLp_prod_right] with x hfg hf hg hadd hsum hfi hgi
        rw [hfg, hadd, Pi.add_apply, hf, hg, hsum]
        exact integral_add (hfi.integrable Fact.out) (hgi.integrable Fact.out)
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hA (c • f), hA f, Lp.coeFn_smul c (A f),
          (Lp.coeFn_smul c f).integral_prod_right] with x hcf hf hsmul hsum
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hsum]
        exact integral_smul c (fun y ↦ f (x, y)) }
  exact L.mkContinuous 1 fun f ↦ by
    simpa only [one_mul, L, LinearMap.coe_mk, AddHom.coe_mk, A] using
      norm_toLp_integral_prod_right_le f

/-- The averaged function is represented almost everywhere by the Bochner integral of the slice. -/
theorem Lp.coeFn_averageProduct (f : Lp E p (μ.prod ν)) :
    ⇑(averageProduct f) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν := by
  unfold averageProduct
  exact ((Lp.memLp f).integral_prod_right Fact.out).coeFn_toLp

/-- Averaging an element constructed from an `Lᵖ` function takes its slice integrals. -/
theorem Lp.averageProduct_toLp {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    averageProduct (hf.toLp f) =
      (hf.integral_prod_right Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν) := by
  apply Lp.ext
  exact ((coeFn_averageProduct (hf.toLp f)).trans hf.coeFn_toLp.integral_prod_right).trans
    (hf.integral_prod_right Fact.out).coeFn_toLp.symm

/-- For a complete value space, averaging a function pulled back from the first factor
recovers the original function. -/
theorem Lp.averageProduct_toLp_comp_fst [CompleteSpace E] {f : α → E} (hf : MemLp f p μ) :
    averageProduct ((hf.comp_measurePreserving (measurePreserving_fst (ν := ν))).toLp
      (f ∘ Prod.fst)) = hf.toLp f := by
  apply Lp.ext
  rw [averageProduct_toLp]
  refine (MemLp.coeFn_toLp _).trans ?_
  refine EventuallyEq.trans ?_ hf.coeFn_toLp.symm
  exact Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, integral_const, probReal_univ, one_smul]

/-- Averaging over the probability factor does not increase the `Lᵖ` norm. -/
theorem Lp.norm_averageProduct_le (f : Lp E p (μ.prod ν)) :
    ‖averageProduct f‖ ≤ ‖f‖ := by
  unfold averageProduct
  exact norm_toLp_integral_prod_right_le f

/-- The probability-factor averaging operator has norm at most one. -/
theorem Lp.opNorm_averageProduct_le :
    ‖(averageProduct : Lp E p (μ.prod ν) →L[ℝ] Lp E p μ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_averageProduct_le (μ := μ) (ν := ν) f

end MeasureTheory
