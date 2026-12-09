/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# Smooth radial exponential weights

For `b > 0`, the weight `exp(c √(b + ‖z‖²))` is smooth on any real inner product space. The
norm of its derivative is `|c| ‖z‖ / √(b + ‖z‖²)` times the weight, so it is bounded by `|c|`
times the weight, and by an arbitrarily small multiple of the weight on a fixed ball once `b` is
large. The usual choice is `b = 1`, and changing `b` changes the weight by at most a constant
factor. Its truncations `W / (1 + ε W)`, `ε > 0`, are smooth and have logarithmic gradient at most
that of `W`; this holds for every positive weight `W` and is proved in
`TauCeti.Analysis.Calculus.FDeriv.Truncation`.

Exponential weights whose exponents differ by a bounded amount are comparable in every `Lᵖ`: if
`|φ - ψ| ≤ A` then `‖exp(c φ) g‖_p ≤ exp(|c| A) ‖exp(c ψ) g‖_p`
(`eLpNorm_exp_mul_smul_le_of_abs_sub_le`). For instance changing `b` changes the radial weight by a
bounded factor, and a smooth weight within a constant of the distance to a set can replace that
distance.

The weights `exp(c √(b + ‖z‖²))` and `exp(-c √(b + ‖z‖²))` are reciprocal, so either can be moved
across the `L²` pairing; this holds for the weights `exp(c φ)` of any real function `φ` and is
proved in `TauCeti.MeasureTheory.Function.L2Space.ExpWeight`
(`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner`). By the same duality, an operator on `L²`
that preserves decay at the rate `-c` has an adjoint that preserves decay at the rate `c`, with the
same constant
(`ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le`); this is the radial case of
`ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable` in
`TauCeti.MeasureTheory.Function.Lp.Adjoint`, for the weights `exp(c φ)` of any measurable `φ`. The
same holds for operators on `L²` of the restriction of the measure to the whole space
(`ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_restrict_coe_opens_top`).
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ}

/-- The regularized radial exponential weight is smooth, of every order. -/
theorem contDiff_exp_mul_sqrt_add_norm_sq (c : ℝ) (hb : 0 < b) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : E ↦ Real.exp (c * √(b + ‖z‖ ^ 2))) :=
  (contDiff_const.mul (contDiff_sqrt_add_norm_sq hb)).exp

omit [InnerProductSpace ℝ E] in
/-- The regularized radial exponential weight is continuous. -/
theorem continuous_exp_mul_sqrt_add_norm_sq (c : ℝ) :
    Continuous fun z : E ↦ Real.exp (c * √(b + ‖z‖ ^ 2)) :=
  (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)).sqrt).rexp

/-- The derivative of the regularized radial exponential weight, as a real functional. -/
theorem fderiv_exp_mul_sqrt_add_norm_sq (c : ℝ) (hb : 0 < b) (z : E) :
    fderiv ℝ (fun t : E ↦ Real.exp (c * √(b + ‖t‖ ^ 2))) z =
      (Real.exp (c * √(b + ‖z‖ ^ 2)) * c / √(b + ‖z‖ ^ 2)) • innerSL ℝ z := by
  have hd : HasFDerivAt (fun t : E ↦ √(b + ‖t‖ ^ 2)) ((√(b + ‖z‖ ^ 2))⁻¹ • innerSL ℝ z) z := by
    simpa only [sub_zero] using hasFDerivAt_sqrt_add_norm_sub_sq (x₀ := 0) (x := z)
      (by positivity)
  rw [(hd.const_mul c).exp.fderiv]
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp

/-- The exact norm of the derivative of the regularized radial exponential weight: the
logarithmic gradient has norm `|c| ‖z‖ / √(b + ‖z‖²)`. -/
theorem norm_fderiv_exp_mul_sqrt_add_norm_sq (c : ℝ) (hb : 0 < b) (z : E) :
    ‖fderiv ℝ (fun t : E ↦ Real.exp (c * √(b + ‖t‖ ^ 2))) z‖ =
      |c| * Real.exp (c * √(b + ‖z‖ ^ 2)) * (‖z‖ / √(b + ‖z‖ ^ 2)) := by
  rw [fderiv_exp_mul_sqrt_add_norm_sq c hb, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

omit [InnerProductSpace ℝ E] in
/-- The factor `‖z‖ / √(b + ‖z‖²)` in the logarithmic gradient is at most `1`. -/
theorem norm_div_sqrt_add_norm_sq_le_one (hb : 0 ≤ b) (z : E) : ‖z‖ / √(b + ‖z‖ ^ 2) ≤ 1 := by
  simpa only [abs_div, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _), add_comm] using
    Real.abs_div_sqrt_sq_add_le_one hb ‖z‖

/-- The logarithmic gradient of the regularized radial exponential weight has norm
at most `|c|`, with no restriction on the sign of `c`. -/
theorem norm_fderiv_exp_mul_sqrt_add_norm_sq_le (c : ℝ) (hb : 0 < b) (z : E) :
    ‖fderiv ℝ (fun t : E ↦ Real.exp (c * √(b + ‖t‖ ^ 2))) z‖ ≤
      |c| * Real.exp (c * √(b + ‖z‖ ^ 2)) := by
  rw [norm_fderiv_exp_mul_sqrt_add_norm_sq c hb]
  exact mul_le_of_le_one_right (by positivity) (norm_div_sqrt_add_norm_sq_le_one hb.le z)

omit [InnerProductSpace ℝ E] in
/-- Changing the regularization parameter changes the radial exponential weight by at most the
factor `exp(|c| √|s - t|)`, uniformly in `z`, since the square root is `1/2`-Hölder. -/
theorem exp_mul_sqrt_add_norm_sq_le (c s t : ℝ) (z : E) :
    Real.exp (c * √(s + ‖z‖ ^ 2)) ≤
      Real.exp (|c| * √|s - t|) * Real.exp (c * √(t + ‖z‖ ^ 2)) := by
  refine exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le ?_
  have hd := Real.abs_sqrt_sub_sqrt_le (s + ‖z‖ ^ 2) (t + ‖z‖ ^ 2)
  rwa [add_sub_add_right_eq_sub] at hd

omit [InnerProductSpace ℝ E] in
/-- The squared form of `exp_mul_sqrt_add_norm_sq_le`, comparing the squared weights that enter
weighted `L²` norms. -/
theorem sq_exp_mul_sqrt_add_norm_sq_le (c s t : ℝ) (z : E) :
    Real.exp (c * √(s + ‖z‖ ^ 2)) ^ 2 ≤
      Real.exp (|c| * √|s - t|) ^ 2 * Real.exp (c * √(t + ‖z‖ ^ 2)) ^ 2 := by
  refine sq_exp_mul_le_of_abs_sub_le ?_
  have hd := Real.abs_sqrt_sub_sqrt_le (s + ‖z‖ ^ 2) (t + ‖z‖ ^ 2)
  rwa [add_sub_add_right_eq_sub] at hd

section Comparison

open MeasureTheory

/-- **Comparable exponential weights.** If two real functions `φ` and `ψ` differ by at most `A`
everywhere, the weights `exp(c φ)` and `exp(c ψ)` differ by at most the factor `exp(|c| A)`, so
`‖exp(c φ) g‖_p ≤ exp(|c| A) ‖exp(c ψ) g‖_p` for every function `g`, where either side may be
infinite. -/
theorem eLpNorm_exp_mul_smul_le_of_abs_sub_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ ψ : X → ℝ} (hφ : AEStronglyMeasurable φ μ)
    {g : X → F} (hg : AEStronglyMeasurable g μ) {c A : ℝ} (h : ∀ x, |φ x - ψ x| ≤ A)
    (p : ENNReal) :
    eLpNorm (fun x ↦ Real.exp (c * φ x) • g x) p μ ≤
      ENNReal.ofReal (Real.exp (|c| * A)) * eLpNorm (fun x ↦ Real.exp (c * ψ x) • g x) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x ↦ Real.exp (c * φ x) • g x)
    (g := fun x ↦ Real.exp (c * ψ x) • g x)
    ((Real.continuous_exp.comp_aestronglyMeasurable (hφ.const_mul c)).smul hg)
    (.of_forall fun x ↦ ?_) p
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  gcongr
  exact exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le (h x)

end Comparison

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory TauCeti
open scoped ENNReal

variable {b : ℝ} {X F : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Exponentially weighted estimates pass to the adjoint.** Let `ρ(z) = √(b + ‖z‖²)` and let
`T` be a bounded operator on `L²(μ; F)` with `‖exp(-c ρ) T f‖₂ ≤ C ‖exp(-c ρ) f‖₂` for every `f`.
Then its Hilbert space adjoint satisfies `‖exp(c ρ) T† g‖₂ ≤ C ‖exp(c ρ) g‖₂` for every `g`, where
either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_adjoint_apply_le {c : ℝ} {C : ℝ≥0∞} (T : Lp F 2 μ →L[ℝ] Lp F 2 μ)
    (hT : ∀ f, eLpNorm (fun z ↦ Real.exp (-c * √(b + ‖z‖ ^ 2)) • T f z) 2 μ ≤
      C * eLpNorm (fun z ↦ Real.exp (-c * √(b + ‖z‖ ^ 2)) • f z) 2 μ)
    (g : Lp F 2 μ) :
    eLpNorm (fun z ↦ Real.exp (c * √(b + ‖z‖ ^ 2)) • ContinuousLinearMap.adjoint T g z) 2 μ ≤
      C * eLpNorm (fun z ↦ Real.exp (c * √(b + ‖z‖ ^ 2)) • g z) 2 μ :=
  T.eLpNorm_exp_mul_smul_adjoint_apply_le_of_aestronglyMeasurable
    (continuous_const.add (continuous_norm.pow 2)).sqrt.aestronglyMeasurable hT g

/-- `ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le` for an operator `T` on `L²` of the
restriction of `μ` to the whole space, written as the top open set, with both weighted estimates
stated for `μ` itself. -/
theorem eLpNorm_exp_mul_smul_adjoint_apply_le_restrict_coe_opens_top {c : ℝ} {C : ℝ≥0∞}
    (T : Lp F 2 (μ.restrict ((⊤ : TopologicalSpace.Opens X) : Set X)) →L[ℝ]
      Lp F 2 (μ.restrict ((⊤ : TopologicalSpace.Opens X) : Set X)))
    (hT : ∀ f, eLpNorm (fun z ↦ Real.exp (-c * √(b + ‖z‖ ^ 2)) • T f z) 2 μ ≤
      C * eLpNorm (fun z ↦ Real.exp (-c * √(b + ‖z‖ ^ 2)) • f z) 2 μ)
    (g : Lp F 2 (μ.restrict ((⊤ : TopologicalSpace.Opens X) : Set X))) :
    eLpNorm (fun z ↦ Real.exp (c * √(b + ‖z‖ ^ 2)) • ContinuousLinearMap.adjoint T g z) 2 μ ≤
      C * eLpNorm (fun z ↦ Real.exp (c * √(b + ‖z‖ ^ 2)) • g z) 2 μ := by
  simp only [← TauCeti.eLpNorm_restrict_coe_opens_top _ 2 μ] at hT ⊢
  exact T.eLpNorm_exp_mul_smul_adjoint_apply_le hT g

end ContinuousLinearMap
