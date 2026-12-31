/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.DiffusionTerm
public import TauCeti.Probability.SDE.Jump.Lipschitz
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Integrable.TaylorRemainder
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The generator of a stochastic differential equation with jumps

Let `b` be a vector field on a Euclidean space, `σ` a field of matrices, `ν` a measure on a space
of marks `z` and `F(x, z)` a jump coefficient. The equation
`dX = b(X₋) dt + σ(X₋) dW + ∫ F(X₋, z) Ñ(dt, dz)`, driven by Brownian motions `W` and by the
compensated Poisson random measure `Ñ` of intensity `ds ⊗ ν(dz)`, has the generator

`L f(x) = Df(x) b(x) + ½ ∑ᵢₖ (σσᵀ)ᵢₖ(x) ∂ᵢₖ f(x) + ∫ (f(x + F(x, z)) - f(x) - Df(x) F(x, z)) ν(dz)`.

This file defines the operator `L` and proves, for coefficients that satisfy the Lipschitz condition
`TauCeti.Probability.IsJumpLipschitz`:

* `L f` is Borel for every Borel function `f`, if `F` is jointly measurable and `ν` is s-finite;
* `L f` is bounded for every `f` of class `C²` with compact support, if `F(0, ·)` is
  `ν`-a.e. measurable and `∫ |F(0, z)|² ν(dz) < ∞`.

The coefficients may be unbounded and `ν` may be infinite. The local part of `L f` is continuous
with compact support. The jump part is not local, but the Taylor remainder of `f` at `x` is
`O(|F(x, z)|² / (1 + |x|²))`, which compensates the quadratic growth of `∫ |F(x, z)|² ν(dz)`.

So, under all of these assumptions, for every measurable process `X` the process
`f(X_t) - ∫₀ᵗ L f(X_s) ds` is well defined, and bounded on bounded time intervals.

## Main definitions

* `TauCeti.Probability.jumpGenerator ν b σ F f`: the function `L f`.

## Main results

* `TauCeti.Probability.jumpGenerator_const`, `TauCeti.Probability.jumpGenerator_const_smul`,
  `TauCeti.Probability.jumpGenerator_add`: `L` annihilates constants, is homogeneous, and is
  additive on `C²` functions with integrable jump integrands.
* `TauCeti.Probability.IsJumpLipschitz.jumpGenerator_add`: for Lipschitz coefficients with every
  `F(x, ·)` a.e. strongly measurable and `F(0, ·)` square integrable, `L` is additive on `C²`
  functions with a Lipschitz derivative.
* `TauCeti.Probability.measurable_jumpGenerator`: `L f` is Borel for Borel `f`, `b` and `σ`, jointly
  measurable `F` and s-finite `ν`.
* `TauCeti.Probability.IsJumpLipschitz.exists_lintegral_eNorm_add_sub_sub_fderiv_le`: for Lipschitz
  coefficients with `F(0, ·)` a.e. measurable and square integrable, the integral of the absolute
  value of the jump integrand is bounded uniformly in `x`, if `f` has compact support and a
  Lipschitz derivative.
* `TauCeti.Probability.IsJumpLipschitz.measurable_jumpGenerator`: for Lipschitz coefficients with
  `F` jointly measurable and `ν` s-finite, `L f` is Borel for Borel `f`.
* `TauCeti.Probability.IsJumpLipschitz.isBounded_range_jumpGenerator`: for Lipschitz coefficients
  with `F(0, ·)` a.e. measurable and square integrable, `L f` is bounded for `f` of class `C²` with
  compact support.

## References

The definition of the generator and its linearity lemmas follow the formal precedent of
`TauCeti.levyGenerator` and its API in `TauCeti/Probability/LevyProcesses/Generator.lean`, the
translation-invariant case on the line with a truncated instead of a full compensator.

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §§5.2 and 6.
* R. L. Schilling and A. Schnurr, *The symbol associated with the solution of a stochastic
  differential equation*, Electron. J. Probab. 15 (2010), 1369–1393.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace TauCeti.Probability

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace E]

/-- The **generator of a stochastic differential equation with jumps**, with drift `b`, diffusion
matrix `σ` and compensated jumps `F`, applied to `f` at `x`:
`Df(x) b(x) + ½ ∑ᵢₖ (σσᵀ)ᵢₖ(x) ∂ᵢₖ f(x) + ∫ (f(x + F(x, z)) - f(x) - Df(x) F(x, z)) ν(dz)`.
The second-order part is `TauCeti.diffusionTerm` for the operator of the matrix `σσᵀ`. The formula
in coordinates is `jumpGenerator_apply`. As usual, a derivative that does not exist and an integral
that does not converge are read as `0`. The integral converges if `f` is differentiable with a
Lipschitz derivative and `F(x, ·)` is square integrable
(`MeasureTheory.MemLp.integrable_add_sub_sub_fderiv`). -/
noncomputable def jumpGenerator (ν : Measure E) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ) (F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f x (b x) +
    (1 / 2 : ℝ) * diffusionTerm (Matrix.toEuclideanCLM (𝕜 := ℝ) (σ x * (σ x)ᵀ)) f x +
    ∫ z, (f (x + F x z) - f x - fderiv ℝ f x (F x z)) ∂ν

variable {ν : Measure E} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ} {F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι}
  {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}

/-- Unfolding `jumpGenerator`, with the second-order part as a `TauCeti.diffusionTerm`. -/
theorem jumpGenerator_def (ν : Measure E) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ) (F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    jumpGenerator ν b σ F f x = fderiv ℝ f x (b x) +
      (1 / 2 : ℝ) * diffusionTerm (Matrix.toEuclideanCLM (𝕜 := ℝ) (σ x * (σ x)ᵀ)) f x +
      ∫ z, (f (x + F x z) - f x - fderiv ℝ f x (F x z)) ∂ν :=
  (rfl)

/-- The generator in coordinates. -/
theorem jumpGenerator_apply (ν : Measure E) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : EuclideanSpace ℝ ι → Matrix ι κ ℝ) (F : EuclideanSpace ℝ ι → E → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    jumpGenerator ν b σ F f x = fderiv ℝ f x (b x) +
      (1 / 2 : ℝ) * ∑ i, ∑ k, (σ x * (σ x)ᵀ) i k *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) +
      ∫ z, (f (x + F x z) - f x - fderiv ℝ f x (F x z)) ∂ν := by
  rw [jumpGenerator_def, diffusionTerm_toEuclideanCLM]

/-! ### Linearity -/

/-- The generator annihilates constants. -/
@[simp]
theorem jumpGenerator_const (c : ℝ) : jumpGenerator ν b σ F (fun _ ↦ c) = 0 := by
  ext x
  simp [jumpGenerator_apply]

/-- The generator of the zero function is zero. -/
@[simp]
theorem jumpGenerator_zero : jumpGenerator ν b σ F 0 = 0 :=
  jumpGenerator_const 0

/-- The generator is homogeneous in the function. -/
@[simp]
theorem jumpGenerator_const_smul (c : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    jumpGenerator ν b σ F (c • f) = c • jumpGenerator ν b σ F f := by
  ext x
  have h : diffusionTerm (Matrix.toEuclideanCLM (𝕜 := ℝ) (σ x * (σ x)ᵀ)) (c • f) x =
      c * diffusionTerm (Matrix.toEuclideanCLM (𝕜 := ℝ) (σ x * (σ x)ᵀ)) f x :=
    diffusionTerm_const_smul_right _ c f x
  simp only [jumpGenerator_def, h, fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul,
    smul_eq_mul, ← mul_sub, integral_const_mul, mul_left_comm _ c, mul_add]

/-- The generator is additive on functions that are twice continuously differentiable at the
point and have an integrable jump integrand there. -/
theorem jumpGenerator_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hfi : Integrable (fun z ↦ f (x + F x z) - f x - fderiv ℝ f x (F x z)) ν)
    (hgi : Integrable (fun z ↦ g (x + F x z) - g x - fderiv ℝ g x (F x z)) ν) :
    jumpGenerator ν b σ F (f + g) x = jumpGenerator ν b σ F f x + jumpGenerator ν b σ F g x := by
  have h1 : fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero)
  have h2 (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      diffusionTerm A (f + g) x = diffusionTerm A f x + diffusionTerm A g x :=
    diffusionTerm_fun_add_right A hf hg
  have h3 (z : E) : (f + g) (x + F x z) - (f + g) x - (fderiv ℝ f x + fderiv ℝ g x) (F x z) =
      (f (x + F x z) - f x - fderiv ℝ f x (F x z)) +
        (g (x + F x z) - g x - fderiv ℝ g x (F x z)) := by
    simp only [Pi.add_apply, FunLike.coe_add]
    ring
  simp only [jumpGenerator_def, h1, h2, h3]
  rw [integral_add hfi hgi, add_apply]
  ring

/-! ### The jump integrand -/

omit [DecidableEq ι] in
/-- **Uniform bound for the jump integrand.** Under the Lipschitz condition, with `F(0, ·)`
`ν`-a.e. measurable and `∫ |F(0, z)|² ν(dz) < ∞`, the integral of
`|f(x + F(x, z)) - f(x) - Df(x) F(x, z)|` against `ν` is bounded uniformly in `x`, for `f`
differentiable with compact support and a Lipschitz derivative. -/
theorem IsJumpLipschitz.exists_lintegral_eNorm_add_sub_sub_fderiv_le {K : ℝ} {L : ℝ≥0}
    (hLip : IsJumpLipschitz ν univ b σ F K) (hF : AEMeasurable (F 0) ν)
    (hF0 : ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν < ∞) (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (fderiv ℝ f)) (hfc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x, ∫⁻ z, ‖f (x + F x z) - f x - fderiv ℝ f x (F x z)‖ₑ ∂ν ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hfc.exists_norm_add_sub_sub_fderiv_le hf hL
  have hfin : ENNReal.ofReal C *
      (2 * (ENNReal.ofReal K + ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν)) ≠ ∞ := by finiteness
  refine ⟨_, fun x ↦ le_of_le_of_eq ?_ (ENNReal.coe_toNNReal hfin).symm⟩
  have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
  -- The factor `1 / (1 + ‖x‖²)` of the Taylor remainder absorbs the growth of the jumps.
  have hgrowth : ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ∫⁻ z, ‖F x z‖ₑ ^ 2 ∂ν ≤
      2 * (ENNReal.ofReal K + ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν) := by
    have h := hLip.lintegral_eNorm_sq_le (by simpa using hF) x
    rw [Measure.restrict_univ] at h
    have h1 : ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 :=
      ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖]))
    have h2 : ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ENNReal.ofReal (K * ‖x‖ ^ 2) ≤
        ENNReal.ofReal K := by
      rw [ENNReal.ofReal_mul' (sq_nonneg _), mul_left_comm,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le)]
      refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 ?_)
      rw [inv_mul_le_iff₀ hd]
      linarith
    calc ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ∫⁻ z, ‖F x z‖ₑ ^ 2 ∂ν
        ≤ ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ *
            (2 * (ENNReal.ofReal (K * ‖x‖ ^ 2) + ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν)) := by gcongr
      _ = 2 * (ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ENNReal.ofReal (K * ‖x‖ ^ 2) +
            ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν) := by ring
      _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_left' h1
  calc ∫⁻ z, ‖f (x + F x z) - f x - fderiv ℝ f x (F x z)‖ₑ ∂ν
      ≤ ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ‖F x z‖ₑ ^ 2 ∂ν := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm (F x z), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((hC x (F x z)).trans_eq (by ring))
    _ = ENNReal.ofReal C * (ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ * ∫⁻ z, ‖F x z‖ₑ ^ 2 ∂ν) := by
        rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
    _ ≤ _ := by gcongr

omit [DecidableEq ι] in
/-- The uniform bound `IsJumpLipschitz.exists_lintegral_eNorm_add_sub_sub_fderiv_le` for the jump
integrand, for `f` of class `C²` with compact support. -/
theorem IsJumpLipschitz.exists_lintegral_eNorm_add_sub_sub_fderiv_le_of_contDiff {K : ℝ}
    (hLip : IsJumpLipschitz ν univ b σ F K) (hF : AEMeasurable (F 0) ν)
    (hF0 : ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν < ∞) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x, ∫⁻ z, ‖f (x + F x z) - f x - fderiv ℝ f x (F x z)‖ₑ ∂ν ≤ C :=
  let ⟨_, hL⟩ := hfc.exists_lipschitzWith_fderiv hf
  hLip.exists_lintegral_eNorm_add_sub_sub_fderiv_le hF hF0 (hf.differentiable two_ne_zero) hL hfc

/-- Under the Lipschitz condition, with every `F(x, ·)` `ν`-a.e. strongly measurable and
`∫ |F(0, z)|² ν(dz) < ∞`, the generator is additive on the functions of class `C²` with a Lipschitz
derivative. These include the functions of class `C²` with compact support, by
`HasCompactSupport.exists_lipschitzWith_fderiv`. -/
theorem IsJumpLipschitz.jumpGenerator_add {K : ℝ} {L M : ℝ≥0}
    (hLip : IsJumpLipschitz ν univ b σ F K) (hF : ∀ x, AEStronglyMeasurable (F x) ν)
    (hF0 : ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν < ∞) (hf : ContDiff ℝ 2 f) (hfL : LipschitzWith L (fderiv ℝ f))
    (hg : ContDiff ℝ 2 g) (hgL : LipschitzWith M (fderiv ℝ g)) :
    jumpGenerator ν b σ F (f + g) = jumpGenerator ν b σ F f + jumpGenerator ν b σ F g := by
  ext x
  have hFx : MemLp (F x) 2 ν := by
    have h0 := (hF 0).memLp_two_iff_lintegral_enorm_sq_lt_top.2 hF0
    simpa using hLip.memLp (x := x) (by simpa using h0) (by simpa using hF x)
  exact Probability.jumpGenerator_add hf.contDiffAt hg.contDiffAt
    (hFx.integrable_add_sub_sub_fderiv (hf.differentiable two_ne_zero) hfL x)
    (hFx.integrable_add_sub_sub_fderiv (hg.differentiable two_ne_zero) hgL x)

/-! ### Measurability and boundedness -/

/-- For Borel `b` and `σ`, jointly measurable `F` and s-finite `ν`, the generator maps Borel
functions to Borel functions. No differentiability is needed, as derivatives that do not exist are
read as `0`. -/
theorem measurable_jumpGenerator [SFinite ν] (hb : Measurable b)
    (hσ : ∀ i j, Measurable fun x ↦ σ x i j) (hF : Measurable (Function.uncurry F))
    (hf : Measurable f) : Measurable (jumpGenerator ν b σ F f) := by
  have hD := measurable_fderiv_apply ℝ f
  have hdiff (i k : ι) : Measurable fun x ↦ (σ x * (σ x)ᵀ) i k *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (Finset.measurable_fun_sum _ fun j _ ↦ (hσ i j).mul (hσ k j)).mul
      (measurable_fderiv_fderiv_apply_const ℝ f _ _)
  have hjump : Measurable fun p : EuclideanSpace ℝ ι × E ↦
      f (p.1 + F p.1 p.2) - f p.1 - fderiv ℝ f p.1 (F p.1 p.2) :=
    ((hf.comp (measurable_fst.add hF)).sub (hf.comp measurable_fst)).sub
      (hD.comp (measurable_fst.prodMk hF))
  rw [funext (jumpGenerator_apply ν b σ F f)]
  exact ((hD.comp (measurable_id.prodMk hb)).add ((Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun k _ ↦ hdiff i k).const_mul _)).add
      hjump.stronglyMeasurable.integral_prod_right.measurable

/-- Under the Lipschitz condition, with `F` jointly measurable and `ν` s-finite, the generator maps
Borel functions to Borel functions. -/
theorem IsJumpLipschitz.measurable_jumpGenerator [SFinite ν] {U : Set E} {K : ℝ}
    (hLip : IsJumpLipschitz ν U b σ F K) (hF : Measurable (Function.uncurry F))
    (hf : Measurable f) : Measurable (jumpGenerator ν b σ F f) :=
  Probability.measurable_jumpGenerator hLip.lipschitzWith_drift.continuous.measurable
    (fun i j ↦ (hLip.lipschitzWith_diffusion i j).continuous.measurable) hF hf

/-- **Boundedness of the generator.** Under the Lipschitz condition, with `F(0, ·)` `ν`-a.e.
measurable and `∫ |F(0, z)|² ν(dz) < ∞`, the generator maps functions of class `C²` with compact
support to bounded functions. The coefficients need not be bounded. -/
theorem IsJumpLipschitz.isBounded_range_jumpGenerator {K : ℝ}
    (hLip : IsJumpLipschitz ν univ b σ F K) (hF : AEMeasurable (F 0) ν)
    (hF0 : ∫⁻ z, ‖F 0 z‖ₑ ^ 2 ∂ν < ∞) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Bornology.IsBounded (range (jumpGenerator ν b σ F f)) := by
  -- The local part is continuous with compact support.
  have hcont : Continuous fun x ↦ fderiv ℝ f x (b x) +
      (1 / 2 : ℝ) * ∑ i, ∑ k, (σ x * (σ x)ᵀ) i k *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    have h1 := hf.continuous_fderiv two_ne_zero
    have hσ := hLip.continuous_diffusion.matrix_mul hLip.continuous_diffusion.matrix_transpose
    exact (h1.clm_apply hLip.lipschitzWith_drift.continuous).add <| continuous_const.mul <|
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
        (hσ.matrix_elem i k).mul (hf.continuous_fderiv_fderiv_apply le_rfl _ _)
  obtain ⟨A, hA⟩ := (HasCompactSupport.intro hfc fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ hx, fderiv_fderiv_of_notMem_tsupport (𝕜 := ℝ) hx] :
      HasCompactSupport _).exists_bound_of_continuous hcont
  obtain ⟨C, hC⟩ := hLip.exists_lintegral_eNorm_add_sub_sub_fderiv_le_of_contDiff hF hF0 hf hfc
  refine isBounded_iff_forall_norm_le.2 ⟨A + C, forall_mem_range.2 fun x ↦ ?_⟩
  rw [jumpGenerator_apply]
  refine (norm_add_le _ _).trans (add_le_add (hA x) ?_)
  exact_mod_cast (eNorm_integral_le_lintegral_eNorm _).trans (hC x)

end TauCeti.Probability
