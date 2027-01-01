/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.MetricSpace.Dilation

/-!
# Scalar multiplication and `Lᵖ` seminorms

Constant scalar multiplication factors out of the `Lᵖ` seminorm by its extended norm,
also for extended-seminormed additive monoids (`MeasureTheory.eLpNorm_const_smul'`).
In particular, dividing a function by a positive real number `c` divides its `Lᵖ` seminorm by `c`
(`MeasureTheory.eLpNorm_inv_smul_of_pos`), and its real `Lᵖ` norm by `c`
(`MeasureTheory.toReal_eLpNorm_inv_smul`).

For a scalar function `f` and a nonzero vector `c`, the function `x ↦ f x • c` lies in `Lᵖ(μ)`
exactly when `f` does (`MeasureTheory.memLp_smul_const_iff`). This is the `Lᵖ` analogue of
Mathlib's `MeasureTheory.integrable_smul_const`, over normed fields that need not be complete. It
shows, for instance, that a path equal to `f • c` with `f` outside `Lᵖ` can only be in `Lᵖ` when
`c = 0`. If `f` lies in `L^∞(μ)`, so does `x ↦ a - f x • b`
(`MeasureTheory.MemLp.const_sub_smul_const`), for instance a path of scalar shifts
`s ↦ B - λ(s) ι` of operators.

A finite multiple `x ↦ c * f x` of an `[0, ∞]`-valued function `f` of finite `Lᵖ` seminorm has
finite `Lᵖ` seminorm (`MeasureTheory.eLpNorm_const_mul_lt_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- A constant scalar factors out of the `Lᵖ` seminorm by its extended norm, including
for extended-seminormed additive monoids and at every extended exponent. This extends
Mathlib's `MeasureTheory.eLpNorm_const_smul` beyond normed spaces. -/
theorem eLpNorm_const_smul' {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [TopologicalSpace E] [ESeminormedAddMonoid E] [MulActionWithZero 𝕜 E]
    [ENormSMulClass 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (c : 𝕜) (f : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (c • f) p μ = ‖c‖ₑ * eLpNorm f p μ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  refine le_antisymm eLpNorm_const_smul_le' <| ENNReal.mul_le_of_le_div' ?_
  simpa [eNorm_inv, hc, ENNReal.div_eq_inv_mul]
    using (eLpNorm_const_smul_le' (c := c⁻¹) (f := c • f) (p := p) (μ := μ))

/-- Dividing a function by a positive real number `c` divides its `Lᵖ` seminorm by `c`. -/
theorem eLpNorm_inv_smul_of_pos {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    [MulActionWithZero ℝ E] [ENormSMulClass ℝ E] [ContinuousConstSMul ℝ E] {c : ℝ} (hc : 0 < c)
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (c⁻¹ • f) p μ = eLpNorm f p μ / ENNReal.ofReal c := by
  rw [eLpNorm_const_smul', Real.eNorm_of_nonneg (inv_nonneg.2 hc.le),
    ENNReal.ofReal_inv_of_pos hc, div_eq_mul_inv, mul_comm]

/-- Dividing a function by a real `λ > 0` divides its real `Lᵖ` norm by `λ`. -/
theorem toReal_eLpNorm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {lam : ℝ} (hlam : 0 < lam) :
    (eLpNorm (lam⁻¹ • f) p μ).toReal = (eLpNorm f p μ).toReal / lam := by
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg hlam.le]
  ring

variable {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **A scalar function times a nonzero vector is in `Lᵖ` exactly when the function is.** This is
the `Lᵖ` analogue of `MeasureTheory.integrable_smul_const`. The normed field need not be
complete. -/
theorem memLp_smul_const_iff {f : α → 𝕜} {c : E} (hc : c ≠ 0) :
    MemLp (fun x ↦ f x • c) p μ ↔ MemLp f p μ := by
  let g : 𝕜 →ᵈ E := Dilation.mkOfDistEq (fun a ↦ a • c) ⟨‖c‖₊, nnNorm_ne_zero_iff.2 hc, fun a b ↦ by
    rw [dist_eq_norm_sub, ← sub_smul, norm_smul, mul_comm, coe_nnNorm, dist_eq_norm_sub]⟩
  exact (Dilation.lipschitzWith g).memLp_comp_iff_of_antilipschitz (Dilation.antilipschitzWith g)
    (zero_smul 𝕜 c)

/-- **The `L^∞` class of a scalar path through a vector.** If a scalar function `f` is essentially
bounded, so is `x ↦ a - f x • b` for all vectors `a` and `b` of a normed space. -/
theorem MemLp.const_sub_smul_const {f : α → 𝕜} (hf : MemLp f ∞ μ) (a b : E) :
    MemLp (fun x ↦ a - f x • b) ∞ μ :=
  (memLp_top_const a).sub (hf.smul (memLp_top_const b))

/-- A sum of two pointwise scalar products is in `Lᵖ` when each product has an `Lᵖ`
factor and an essentially bounded factor. -/
theorem MemLp.smul_add_smul {f g : α → 𝕜} {f' g' : α → E}
    (hf : MemLp f p μ) (hf' : MemLp f' p μ) (hg : MemLp g ∞ μ) (hg' : MemLp g' ∞ μ) :
    MemLp (fun x ↦ f x • g' x + g x • f' x) p μ :=
  (hf.smul hg').add (hg.smul hf')

/-- A finite multiple of an `[0, ∞]`-valued function of finite `Lᵖ` seminorm has finite `Lᵖ`
seminorm. -/
theorem eLpNorm_const_mul_lt_top {f : α → ℝ≥0∞} (hf : eLpNorm f p μ < ∞) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : eLpNorm (fun x ↦ c * f x) p μ < ∞ :=
  (eLpNorm_const_mul_ennreal (aestronglyMeasurable_of_eLpNorm_lt_top hf)).trans_lt
    (ENNReal.mul_lt_top hc.lt_top hf)

end MeasureTheory
