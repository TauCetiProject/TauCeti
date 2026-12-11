/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Prod.Basic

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

private theorem norm_toLp_integral_prod_left_le (f : Lp E p (μ.prod ν)) :
    ‖((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_integral_prod_left_le Fact.out (Lp.memLp f).aestronglyMeasurable)

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- Integrating the probability factor defines a contractive averaging map on `Lᵖ`.
The map is a left inverse to pullback along the first projection. -/
def Lp.averageProduct [CompleteSpace E] : Lp E p (μ.prod ν) →L[𝕜] Lp E p μ := by
  let A (f : Lp E p (μ.prod ν)) : Lp E p μ :=
    ((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)
  have hA (f : Lp E p (μ.prod ν)) : (⇑(A f)) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν :=
    ((Lp.memLp f).integral_prod_left Fact.out).coeFn_toLp
  let L : Lp E p (μ.prod ν) →ₗ[𝕜] Lp E p μ :=
    { toFun := A
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hA (f + g), hA f, hA g, Lp.coeFn_add (A f) (A g),
          (Lp.coeFn_add f g).integral_prod_left, (Lp.memLp f).ae_memLp_prod_right,
          (Lp.memLp g).ae_memLp_prod_right] with x hfg hf hg hadd hsum hfi hgi
        rw [hfg, hadd, Pi.add_apply, hf, hg, hsum]
        have hfi' := hfi.integrable Fact.out
        have hgi' := hgi.integrable Fact.out
        let F : β → E := fun y => f (x, y)
        let G : β → E := fun y => g (x, y)
        -- Use the Bochner integral on L¹, which requires a complete target.
        have hadd : (∫ y, (F + G) y ∂ν) = (∫ y, F y ∂ν) + ∫ y, G y ∂ν := by
          rw [integral_eq _ (hfi'.add hgi'), integral_eq _ hfi', integral_eq _ hgi',
            Integrable.toL1_add, L1.integral_eq, L1.integral_eq, L1.integral_eq, map_add]
        simpa only [F, G, Pi.add_apply] using hadd
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hA (c • f), hA f, Lp.coeFn_smul c (A f),
          (Lp.coeFn_smul c f).integral_prod_left] with x hcf hf hsmul hsum
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hsum]
        exact integral_smul c (fun y ↦ f (x, y)) }
  exact L.mkContinuous 1 fun f ↦ by
    simpa only [one_mul, L, LinearMap.coe_mk, AddHom.coe_mk, A] using
      norm_toLp_integral_prod_left_le f

variable [CompleteSpace E]

-- The continuous linear map retains the `toLp` application used in its construction.
private theorem averageProduct_apply (f : Lp E p (μ.prod ν)) :
    Lp.averageProduct 𝕜 f =
      ((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν) := rfl

/-- The averaged function is represented almost everywhere by the Bochner integral of the slice. -/
theorem Lp.coeFn_averageProduct (f : Lp E p (μ.prod ν)) :
    ⇑(averageProduct 𝕜 f) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν := by
  rw [averageProduct_apply]
  exact ((Lp.memLp f).integral_prod_left Fact.out).coeFn_toLp

/-- Averaging an element constructed from an `Lᵖ` function takes its slice integrals. -/
@[simp] theorem Lp.averageProduct_toLp {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    averageProduct 𝕜 (hf.toLp f) =
      (hf.integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν) := by
  apply Lp.ext
  exact ((coeFn_averageProduct 𝕜 (hf.toLp f)).trans hf.coeFn_toLp.integral_prod_left).trans
    (hf.integral_prod_left Fact.out).coeFn_toLp.symm

/-- The probability-factor averaging map is contractive on each input. -/
theorem Lp.norm_averageProduct_le (f : Lp E p (μ.prod ν)) :
    ‖Lp.averageProduct 𝕜 f‖ ≤ ‖f‖ := by
  rw [averageProduct_apply]
  exact norm_toLp_integral_prod_left_le f

/-- The probability-factor averaging operator has norm at most one. -/
theorem Lp.opNorm_averageProduct_le :
    ‖(averageProduct 𝕜 : Lp E p (μ.prod ν) →L[𝕜] Lp E p μ)‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_averageProduct_le 𝕜 f

/-- Averaging is a left inverse of pullback along the first projection. -/
@[simp] theorem Lp.averageProduct_compMeasurePreserving_fst (f : Lp E p μ) :
    averageProduct 𝕜 (compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) f) = f := by
  apply Lp.ext
  exact ((coeFn_averageProduct 𝕜 _).trans
      (coeFn_compMeasurePreserving f (measurePreserving_fst (ν := ν))).integral_prod_left).trans
    (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, integral_const, probReal_univ, one_smul])

/-- Averaging gives the same representative at different exponents for a common input. -/
theorem Lp.coeFn_averageProduct_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp E p (μ.prod ν)) (g : Lp E q (μ.prod ν)) (h : f =ᵐ[μ.prod ν] g) :
    (averageProduct 𝕜 f : α → E) =ᵐ[μ] (averageProduct 𝕜 g : α → E) :=
  (coeFn_averageProduct 𝕜 f).trans <|
    h.integral_prod_left.trans (coeFn_averageProduct 𝕜 g).symm

end MeasureTheory
