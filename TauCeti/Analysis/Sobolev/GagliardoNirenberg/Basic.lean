/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Convex.Sequence.LogConvex
import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.MaximalFunction
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Gagliardo–Nirenberg interpolation inequality and the Moser product estimate

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let
`1 < p < ∞`. This file proves the Gagliardo–Nirenberg inequality for intermediate derivatives with
an `L^∞` endpoint: for `0 ≤ j ≤ k`, `k ≠ 0`, and `1 / q = (j / k) (1 / p)`,

`‖D^j u‖_{L^q} ≤ C ‖u‖_{L^∞} ^ (1 - j / k) ‖D^k u‖_{L^p} ^ (j / k)`

for every `C^k` function `u : E → F` with compact support, with values in a real normed space `F`
(`TauCeti.exists_eLpNorm_iteratedFDeriv_le`). As a consequence, for a continuous bilinear map `B`
the `k`-th derivative of `x ↦ B (u x) (v x)` satisfies the Moser product estimate

`‖D^k (B (u, v))‖_{L^p} ≤ C ‖B‖ (‖u‖_{L^∞} ‖D^k v‖_{L^p} + ‖D^k u‖_{L^p} ‖v‖_{L^∞})`

(`TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`). This is the estimate behind the algebra
property of `W^{k,p} ∩ L^∞` and behind bootstrap arguments for nonlinear elliptic equations, in
which `B (u, u)` is shown to be as regular as `u`.

## The argument

The `L^{k p / n}` norms `a_n` of the derivatives `D^n u` satisfy `a_n ^ 2 ≤ c a_{n-1} a_{n+1}` for
`0 < n < k`. This is the one-step interpolation inequality `‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`,
`2 / q = 1 / a + 1 / b`, applied to `U = D^{n-1} u` with `q = k p / n`, `a = k p / (n - 1)` and
`b = k p / (n + 1)`. Since `p > 1`, both `a` and `b` exceed `1`, and the one-step inequality holds
for such exponents by the pointwise bound `‖DU(x)‖ ^ 2 ≤ C M U(x) M (D²U)(x)` with the
Hardy–Littlewood maximal function `M` (`TauCeti.exists_eLpNorm_fderiv_sq_le`, in
`TauCeti.Analysis.Sobolev.GagliardoNirenberg.MaximalFunction`). Such a sequence is logarithmically
convex up to a constant, so `a_j ^ k ≤ C a_0 ^ (k - j) a_k ^ j`
(`TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`), with `a_0 = ‖u‖_∞`.

The product estimate follows from the Leibniz rule in `L^p`
`ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear`, with the exponents
`k p / i` and `k p / (k - i)`, the Gagliardo–Nirenberg inequality for both factors, and the
interpolation step `TauCeti.rpow_mul_rpow_mul_rpow_mul_rpow_le`.

The inequality also holds for `p = 1`, which is not covered here: in the last step `b = p = 1`,
where the maximal function is not bounded.

For `2 ≤ q < ∞` and values in a real inner product space, the one-step inequality along a
direction `v` also holds with the explicit constant `q - 1` and every pair of exponents
(`ContDiff.eLpNorm_fderiv_apply_sq_le`): with `w = ∂ᵥU`, integration by parts against
`‖w‖ ^ (q - 2) • w`, whose derivative along `v` has norm at most `(q - 1) ‖w‖ ^ (q - 2) ‖∂ᵥw‖`
(`TauCeti.hasFDerivAt_norm_rpow_smul_self`), gives

`∫ ‖w‖ ^ q = -∫ ⟪U, ∂ᵥ(‖w‖ ^ (q - 2) • w)⟫ ≤ (q - 1) ∫ ‖U‖ ‖w‖ ^ (q - 2) ‖∂ᵥw‖`,

and Hölder's inequality bounds the right side by `(q - 1) ‖U‖_a ‖∂ᵥw‖_b ‖w‖_q ^ (q - 2)`.

## Scaling

The exponents of a Gagliardo–Nirenberg inequality are dictated by dilations. Replacing `u` by
`u (r⁻¹ •)` multiplies `‖u‖_q` by `r ^ (d / q)`, `‖u‖₂` by `r ^ (d / 2)` and `‖Du‖₂` by
`r ^ (d / 2 - 1)` (`MeasureTheory.Measure.eLpNorm_comp_inv_smul`,
`MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`), where `d` is the dimension. So if
`‖u‖_q ≤ C ‖u‖₂ ^ (1 - θ) ‖Du‖₂ ^ θ` held for all compactly supported smooth `u`, then applying it
to the dilates of one bump function would bound `r ^ (d / q - d / 2 + θ)` uniformly in `r > 0`,
forcing `θ = d / 2 - d / q` (`TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`). This holds for
every `q ≠ 0`, with `1 / q = 0` for `q = ∞`, on every nontrivial finite-dimensional real normed
space with an additive Haar measure.

## Main results

* `TauCeti.gagliardoNirenbergExponent` and `TauCeti.holderTriple_gagliardoNirenbergExponent`: the
  intermediate exponents `(n / (k p))⁻¹` and their Hölder triples.
* `ContDiff.eLpNorm_fderiv_apply_sq_le`: the one-step inequality
  `‖∂ᵥU‖_q ^ 2 ≤ (q - 1) ‖U‖_a ‖∂ᵥ²U‖_b` for `2 ≤ q < ∞`.
* `TauCeti.exists_eLpNorm_iteratedFDeriv_le`: the Gagliardo–Nirenberg inequality.
* `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`: the Moser product estimate.
* `TauCeti.exists_lpNorm_iteratedFDeriv_bilinear_le`: the same estimate for the real-valued
  norms `lpNorm`.
* `TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`: scaling forces the exponent `θ` of an
  `L²`-based inequality `‖u‖_q ≤ C ‖u‖₂ ^ (1 - θ) ‖Du‖₂ ^ θ` to be `d / 2 - d / q`.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
* V. Maz'ya and T. Shaposhnikova, *On pointwise interpolation inequalities for derivatives*,
  Math. Bohem. **124** (1999), 131–148.
* M. E. Taylor, *Partial Differential Equations III*, 2nd ed., Springer, 2011, Chapter 13, §3.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

section Exponents

/-- The Lebesgue exponent `(n / (k p))⁻¹` of the `n`-th derivative in the Gagliardo–Nirenberg
inequality between `L^∞` and the `k`-th derivative in `L^p`; it is `∞` for `n = 0` and
`k p / n` otherwise. -/
public noncomputable def gagliardoNirenbergExponent (k : ℕ) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (n / (k * p)))⁻¹

/-- At order `0`, the Gagliardo–Nirenberg exponent is `∞`. -/
@[simp]
theorem gagliardoNirenbergExponent_zero (k : ℕ) (p : ℝ) :
    gagliardoNirenbergExponent k p 0 = ∞ := by
  simp [gagliardoNirenbergExponent]

/-- At positive order `n`, with `k * p > 0`, the Gagliardo–Nirenberg exponent is `k p / n`. -/
theorem gagliardoNirenbergExponent_of_pos {k n : ℕ} {p : ℝ} (hkp : 0 < k * p) (hn : 0 < n) :
    gagliardoNirenbergExponent k p n = ENNReal.ofReal (k * p / n) := by
  rw [gagliardoNirenbergExponent,
    ← ENNReal.ofReal_inv_of_pos (div_pos (by exact_mod_cast hn) hkp), inv_div]

/-- Adjacent Gagliardo–Nirenberg exponents of orders `m` and `m + 2` form a Hölder triple with
half the exponent of order `m + 1`. -/
theorem holderTriple_gagliardoNirenbergExponent {k : ℕ} {p : ℝ} (hkp : 0 < k * p) (m : ℕ) :
    ENNReal.HolderTriple (gagliardoNirenbergExponent k p m)
      (gagliardoNirenbergExponent k p (m + 2))
      (ENNReal.ofReal (k * p / (m + 1 : ℕ) / 2)) := by
  constructor
  rw [gagliardoNirenbergExponent, gagliardoNirenbergExponent, inv_inv, inv_inv,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

end Exponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

section IntegrationByParts

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative `‖y‖ ^ r • id + (r ‖y‖ ^ (r - 2) ⟪y, ·⟫) y` of `y ↦ ‖y‖ ^ r • y` at `y`
(`TauCeti.hasFDerivAt_norm_rpow_smul_self`). -/
private noncomputable def normRpowSmulDeriv (r : ℝ) (y : F) : F →L[ℝ] F :=
  ‖y‖ ^ r • ContinuousLinearMap.id ℝ F + ((r * ‖y‖ ^ (r - 2)) • innerSL ℝ y).smulRight y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The test field `x ↦ ‖w x‖ ^ r • w x` of a `C¹` map `w` has line derivative
`normRpowSmulDeriv r (w x) (∂ᵥ w x)` along `v`. -/
private theorem hasLineDerivAt_norm_rpow_smul {w : E → F} (hw : ContDiff ℝ 1 w) {r : ℝ}
    (hr : 0 ≤ r) (x v : E) :
    HasLineDerivAt ℝ (fun y ↦ ‖w y‖ ^ r • w y) (normRpowSmulDeriv r (w x) (fderiv ℝ w x v))
    x v := by
  have h := ((hasFDerivAt_norm_rpow_smul_self hr (w x)).comp x
    ((hw.differentiable one_ne_zero) x).hasFDerivAt).hasLineDerivAt v
  rw [Function.comp_def, ContinuousLinearMap.comp_apply] at h
  rwa [normRpowSmulDeriv]

private theorem norm_normRpowSmulDeriv_apply_le {r : ℝ} (hr : 0 ≤ r) (y z : F) :
    ‖normRpowSmulDeriv r y z‖ ≤ (1 + r) * ‖y‖ ^ r * ‖z‖ := by
  refine ((normRpowSmulDeriv r y).le_opNorm z).trans ?_
  rw [normRpowSmulDeriv]
  have h := norm_rpow_smul_id_add_smulRight_le r y
  rw [abs_of_nonneg hr] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

omit [μ.IsAddHaarMeasure] in
private theorem aestronglyMeasurable_normRpowSmulDeriv_apply {w w' : E → F} (hw : Continuous w)
    (hw' : Continuous w') (r : ℝ) :
    AEStronglyMeasurable (fun x ↦ normRpowSmulDeriv r (w x) (w' x)) μ := by
  have hwm : Measurable fun x ↦ ‖w x‖ := hw.norm.measurable
  have heq : (fun x ↦ normRpowSmulDeriv r (w x) (w' x)) =
      fun x ↦ ‖w x‖ ^ r • w' x + (r * ‖w x‖ ^ (r - 2) * ⟪w x, w' x⟫) • w x := by
    funext x
    simp [normRpowSmulDeriv, mul_smul]
  rw [heq]
  refine ((hwm.pow_const r).aestronglyMeasurable.smul hw'.aestronglyMeasurable).add ?_
  exact (((hwm.pow_const (r - 2)).const_mul r).aestronglyMeasurable.mul
    (hw.inner hw').aestronglyMeasurable).smul hw.aestronglyMeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative `∂ᵥw` of a `C¹` map is continuous. -/
private theorem continuous_fderiv_apply_const {w : E → F} (hw : ContDiff ℝ 1 w) (v : E) :
    Continuous fun x ↦ fderiv ℝ w x v :=
  (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [NormedSpace ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- The weight `x ↦ ‖w x‖ ^ r` of a continuous map `w` and an exponent `r ≥ 0` is continuous. -/
private theorem continuous_norm_rpow {w : E → F} (hw : Continuous w) {r : ℝ} (hr : 0 ≤ r) :
    Continuous fun x ↦ ‖w x‖ ^ r :=
  hw.norm.rpow_const fun _ ↦ Or.inr hr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The directional derivative `∂ᵥU` of a `C²` map is `C¹`. -/
private theorem contDiff_one_fderiv_apply {U : E → F} (hU : ContDiff ℝ 2 U) (v : E) :
    ContDiff ℝ 1 fun x ↦ fderiv ℝ U x v :=
  (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Integration by parts against the test field `‖w‖ ^ (q - 2) • w`, for `w = ∂ᵥU`:
`∫ ‖w‖ ^ q = -∫ ⟪U, ∂ᵥ(‖w‖ ^ (q - 2) • w)⟫`. -/
private theorem integral_norm_fderiv_apply_rpow_eq {U : E → F} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U) (v : E) {q : ℝ} (hq : 2 ≤ q) :
    ∫ x, ‖fderiv ℝ U x v‖ ^ q ∂μ = -∫ x, ⟪U x, normRpowSmulDeriv (q - 2) (fderiv ℝ U x v)
      (fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v)⟫ ∂μ := by
  have hr : 0 ≤ q - 2 := by linarith
  set w : E → F := fun x ↦ fderiv ℝ U x v
  set g : E → F := fun x ↦ ‖w x‖ ^ (q - 2) • w x
  have hw : ContDiff ℝ 1 w := contDiff_one_fderiv_apply hU v
  have hw' : Continuous fun x ↦ fderiv ℝ w x v := continuous_fderiv_apply_const hw v
  have hwr : Continuous fun x ↦ ‖w x‖ ^ (q - 2) := continuous_norm_rpow hw.continuous hr
  have hgc : Continuous g := hwr.smul hw.continuous
  have hdom : Continuous fun x ↦ ‖U x‖ * ((1 + (q - 2)) * ‖w x‖ ^ (q - 2) * ‖fderiv ℝ w x v‖) := by
    fun_prop
  have hint : Integrable (fun x ↦ ⟪U x, normRpowSmulDeriv (q - 2) (w x) (fderiv ℝ w x v)⟫) μ :=
    (hdom.integrable_of_hasCompactSupport hc.norm.mul_right).mono'
      (hU.continuous.aestronglyMeasurable.inner
        (aestronglyMeasurable_normRpowSmulDeriv_apply hw.continuous hw' _))
      (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_normRpowSmulDeriv_apply_le hr _ _) (norm_nonneg _)))
  have hibp : ∫ x, ⟪U x, normRpowSmulDeriv (q - 2) (w x) (fderiv ℝ w x v)⟫ ∂μ =
      -∫ x, ⟪w x, g x⟫ ∂μ :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ) (v := v)
      ((hw.continuous.inner hgc).integrable_of_hasCompactSupport
        ((hc.fderiv_apply (𝕜 := ℝ) v).mono fun _ hx h0 ↦ hx (by simp [g, show w _ = 0 from h0])))
      hint ((hU.continuous.inner hgc).integrable_of_hasCompactSupport
        (hc.mono fun _ hx h0 ↦ hx (by simp [g, h0])))
      (fun x _ ↦ ((hU.differentiable two_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
      (fun x _ ↦ hasLineDerivAt_norm_rpow_smul hw hr x v)
  have hlhs : ∀ x, ⟪w x, g x⟫ = ‖w x‖ ^ q := by
    intro x
    simp only [g, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg _) (by norm_num; linarith)]
    norm_num
  rw [hibp, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hlhs x).symm)

private theorem integral_norm_fderiv_apply_rpow_le {U : E → F} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U) (v : E) {q : ℝ} (hq : 2 ≤ q) :
    ∫ x, ‖fderiv ℝ U x v‖ ^ q ∂μ ≤
      (q - 1) * ∫ x, ‖U x‖ * ‖fderiv ℝ U x v‖ ^ (q - 2) *
        ‖fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v‖ ∂μ := by
  have hr : 0 ≤ q - 2 := by linarith
  set w : E → F := fun x ↦ fderiv ℝ U x v
  have hw : ContDiff ℝ 1 w := contDiff_one_fderiv_apply hU v
  have hdom : Continuous fun x ↦ ‖U x‖ * ‖w x‖ ^ (q - 2) * ‖fderiv ℝ w x v‖ := by
    have := continuous_norm_rpow hw.continuous hr
    have := continuous_fderiv_apply_const hw v
    fun_prop
  rw [integral_norm_fderiv_apply_rpow_eq hU hc v hq, ← integral_const_mul]
  refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((hdom.integrable_of_hasCompactSupport hc.norm.mul_right.mul_right).const_mul _)
      (Eventually.of_forall fun x ↦ ?_)))
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_normRpowSmulDeriv_apply_le hr (w x) (fderiv ℝ w x v))
    (norm_nonneg (U x))
  convert this using 1
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Hölder's inequality for the product of the norms of two functions. -/
private theorem eLpNorm_norm_mul_norm_le {U w' : E → F} (hU : AEStronglyMeasurable U μ)
    (hw' : AEStronglyMeasurable w' μ) {a b r : ℝ≥0∞} [ENNReal.HolderTriple a b r] :
    eLpNorm (fun x ↦ ‖U x‖ * ‖w' x‖) r μ ≤ eLpNorm U a μ * eLpNorm w' b μ := by
  rw [← eLpNorm_norm U hU, ← eLpNorm_norm w' hw']
  exact eLpNorm_smul_le_mul_eLpNorm hU.norm hw'.norm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The `L^(q / (q - 2))` norm of `‖w‖ ^ (q - 2)` is at most the `(q - 2)`-th power of the `L^q`
norm of `w`; for `q = 2` the left side is the `L^∞` norm of the constant `1`. -/
private theorem eLpNorm_norm_rpow_sub_two_le {w : E → F} (hw : AEStronglyMeasurable w μ) {q : ℝ}
    (hq : 2 ≤ q) :
    eLpNorm (fun x ↦ ‖w x‖ ^ (q - 2)) (ENNReal.ofReal ((q - 2) / q))⁻¹ μ ≤
      eLpNorm w (ENNReal.ofReal q) μ ^ (q - 2) := by
  rcases hq.eq_or_lt with rfl | hq2
  · simp only [sub_self, Real.rpow_zero, ENNReal.rpow_zero]
    exact (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp)).trans (by simp)
  · have hq0 : 0 < q := by linarith
    have hcq : (ENNReal.ofReal ((q - 2) / q))⁻¹ * ENNReal.ofReal (q - 2) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) hq0), inv_div,
        ← ENNReal.ofReal_mul (div_nonneg hq0.le (by linarith))]
      congr 1
      field_simp
    rw [eLpNorm_norm_rpow w hw (by linarith), hcq]

omit [InnerProductSpace ℝ F] in
/-- Hölder's inequality for the three factors of the integration-by-parts bound. -/
private theorem ofReal_integral_norm_mul_rpow_mul_norm_le {U w w' : E → F} (hU : Continuous U)
    (hc : HasCompactSupport U) (hw : Continuous w) (hw' : Continuous w') {q : ℝ} (hq : 2 ≤ q)
    {a b : ℝ≥0∞} [ENNReal.HolderTriple a b (ENNReal.ofReal (q / 2))] :
    ENNReal.ofReal (∫ x, ‖U x‖ * ‖w x‖ ^ (q - 2) * ‖w' x‖ ∂μ) ≤
      eLpNorm U a μ * eLpNorm w' b μ * eLpNorm w (ENNReal.ofReal q) μ ^ (q - 2) := by
  have hq0 : 0 < q := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (q / 2)) (ENNReal.ofReal ((q - 2) / q))⁻¹ 1 := by
    constructor
    rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add
      (by positivity) (div_nonneg (by linarith) hq0.le), inv_one, inv_div]
    rw [show 2 / q + (q - 2) / q = 1 by field_simp; ring, ENNReal.ofReal_one]
  have hwr : Continuous fun x ↦ ‖w x‖ ^ (q - 2) := continuous_norm_rpow hw (by linarith)
  have hint : Integrable (fun x ↦ ‖U x‖ * ‖w x‖ ^ (q - 2) * ‖w' x‖) μ :=
    ((hU.norm.mul hwr).mul hw'.norm).integrable_of_hasCompactSupport
      (hc.norm.mul_right.mul_right)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ by positivity)]
  calc ∫⁻ x, ENNReal.ofReal (‖U x‖ * ‖w x‖ ^ (q - 2) * ‖w' x‖) ∂μ
      = eLpNorm (fun x ↦ (‖U x‖ * ‖w' x‖) * ‖w x‖ ^ (q - 2)) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ (‖U x‖ * ‖w' x‖) * ‖w x‖ ^ (q - 2))
          ((hU.norm.mul hw'.norm).mul hwr).aestronglyMeasurable]
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_of_nonneg (by positivity)]
        ring_nf
    _ ≤ eLpNorm (fun x ↦ ‖U x‖ * ‖w' x‖) (ENNReal.ofReal (q / 2)) μ *
          eLpNorm (fun x ↦ ‖w x‖ ^ (q - 2)) (ENNReal.ofReal ((q - 2) / q))⁻¹ μ :=
        eLpNorm_smul_le_mul_eLpNorm (hU.norm.mul hw'.norm).aestronglyMeasurable
          hwr.aestronglyMeasurable
    _ ≤ eLpNorm U a μ * eLpNorm w' b μ * eLpNorm w (ENNReal.ofReal q) μ ^ (q - 2) := by
        gcongr
        · exact eLpNorm_norm_mul_norm_le hU.aestronglyMeasurable hw'.aestronglyMeasurable
        · exact eLpNorm_norm_rpow_sub_two_le hw.aestronglyMeasurable hq

/-- **The one-step interpolation inequality.** For a `C²` function `U` with compact support, a
direction `v` and `2 ≤ q < ∞`, the derivative `∂ᵥU` in `L^q` is controlled by `U` in `L^a` and
`∂ᵥ²U` in `L^b` whenever `1/a + 1/b = 2/q`:
`‖∂ᵥU‖_q ^ 2 ≤ (q - 1) ‖U‖_a ‖∂ᵥ²U‖_b`. -/
theorem _root_.ContDiff.eLpNorm_fderiv_apply_sq_le {U : E → F} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U)
    (v : E) {q : ℝ} (hq : 2 ≤ q) {a b : ℝ≥0∞} [ENNReal.HolderTriple a b (ENNReal.ofReal (q / 2))] :
    eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ 2 ≤
      ENNReal.ofReal (q - 1) * eLpNorm U a μ *
        eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v) b μ := by
  have hq0 : 0 < q := by linarith
  set w : E → F := fun x ↦ fderiv ℝ U x v
  set w' : E → F := fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v
  have hw : ContDiff ℝ 1 w := contDiff_one_fderiv_apply hU v
  have hw' : Continuous w' := continuous_fderiv_apply_const hw v
  have hwc : HasCompactSupport w := hc.fderiv_apply (𝕜 := ℝ) v
  have hmem : MemLp w (ENNReal.ofReal q) μ := hw.continuous.memLp_of_hasCompactSupport hwc
  set X := eLpNorm w (ENNReal.ofReal q) μ with hX_def
  -- `X ^ q` is the integral of `‖w‖ ^ q`
  have hXq : X ^ q = ENNReal.ofReal (∫ x, ‖w x‖ ^ q ∂μ) := by
    rw [hX_def, hmem.eLpNorm_eq_integral_rpow_norm (by simpa using hq0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      Real.rpow_inv_rpow (integral_nonneg fun x ↦ by positivity) hq0.ne']
  have key : X ^ q ≤ ENNReal.ofReal (q - 1) * eLpNorm U a μ * eLpNorm w' b μ * X ^ (q - 2) := by
    rw [hXq]
    refine (ENNReal.ofReal_le_ofReal (integral_norm_fderiv_apply_rpow_le hU hc v hq)).trans ?_
    rw [ENNReal.ofReal_mul (by linarith), mul_assoc _ (eLpNorm U a μ), mul_assoc]
    gcongr
    exact ofReal_integral_norm_mul_rpow_mul_norm_le hU.continuous hc hw.continuous hw' hq
  rcases eq_or_ne X 0 with hX | hX
  · rw [hX]; simp
  have hXt : X ≠ ⊤ := hmem.eLpNorm_ne_top
  have hsplit : X ^ q = X ^ 2 * X ^ (q - 2) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hX hXt]; norm_num
  rw [hsplit] at key
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX) hXt).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hXt)).1 key

end IntegrationByParts

section GagliardoNirenberg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem one_lt_gagliardoNirenbergExponent {k : ℕ} {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hnk : n ≤ k) : 1 < gagliardoNirenbergExponent k p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hk : (0 : ℝ) < k := by exact_mod_cast hn.trans_le hnk
  rw [gagliardoNirenbergExponent_of_pos (by positivity) hn, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  rw [lt_div_iff₀ (by exact_mod_cast hn)]
  have : (n : ℝ) ≤ k := by exact_mod_cast hnk
  nlinarith

/-- The exponent `gagliardoNirenbergExponent k p (m + 1)` is twice the exponent of the Hölder
triple `holderTriple_gagliardoNirenbergExponent`. -/
private theorem ofReal_div_two_mul_two_eq_gagliardoNirenbergExponent {k : ℕ} {p : ℝ}
    (hkp : 0 < k * p) (m : ℕ) :
    ENNReal.ofReal (k * p / (m + 1 : ℕ) / 2) * 2 = gagliardoNirenbergExponent k p (m + 1) := by
  rw [gagliardoNirenbergExponent_of_pos hkp (Nat.succ_pos m), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The one-step inequality for iterated derivatives: `D^(m + 1) u` in `L^(2 s)` is controlled by
`D^m u` in `L^a` and `D^(m + 2) u` in `L^b`, for `1 < a, b` and `1 / s = 1 / a + 1 / b`. -/
private theorem exists_eLpNorm_iteratedFDeriv_succ_sq_le {a b s : ℝ≥0∞} (ha : 1 < a)
    (hb : 1 < b) [ENNReal.HolderTriple a b s] (m : ℕ) :
    ∃ C : ℝ≥0, ∀ {k : ℕ} (u : E → F), ContDiff ℝ k u → HasCompactSupport u → m + 2 ≤ k →
      eLpNorm (iteratedFDeriv ℝ (m + 1) u) (s * 2) μ ^ 2 ≤
        C * eLpNorm (iteratedFDeriv ℝ m u) a μ * eLpNorm (iteratedFDeriv ℝ (m + 2) u) b μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_sq_le
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (s := s) μ ha hb
  refine ⟨C, fun {k} u hu hc hk ↦ ?_⟩
  have hU : ContDiff ℝ 2 (iteratedFDeriv ℝ m u) :=
    hu.iteratedFDeriv_right (by exact_mod_cast (show m + 2 ≤ k from hk).trans_eq' (add_comm _ _))
  have h := hC _ hU (hc.iteratedFDeriv m)
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
  rwa [eLpNorm_congr_norm_ae (hU.continuous_fderiv two_ne_zero).aestronglyMeasurable
      (hu.continuous_iteratedFDeriv hm1).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_fderiv_iteratedFDeriv),
    eLpNorm_congr_norm_ae (hU.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (hu.continuous_iteratedFDeriv (by exact_mod_cast hk)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (norm_iteratedFDeriv_iteratedFDeriv u 2 m x).trans (by rw [add_comm]))]
    at h

/-- **The geometric interpolation bound** for the `L^{k p / n}` norms `a n` of the derivatives of
order `n`: they satisfy `a n ^ 2 ≤ c a (n - 1) a (n + 1)`, hence
`a j ^ k ≤ c ^ (j (k - j) k / 2) a 0 ^ (k - j) a k ^ j`. -/
private theorem exists_toReal_eLpNorm_iteratedFDeriv_pow_le {p : ℝ} (hp : 1 < p) (k : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u → ∀ j ≤ k,
      (eLpNorm (iteratedFDeriv ℝ j u) (gagliardoNirenbergExponent k p j) μ).toReal ^ k ≤
        c ^ (j * (k - j) * k / 2) * (eLpNorm u ∞ μ).toReal ^ (k - j) *
          (eLpNorm (iteratedFDeriv ℝ k u) (gagliardoNirenbergExponent k p k) μ).toReal ^ j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, le_rfl, fun u _ _ j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    simp
  have hkp : 0 < (k : ℝ) * p := mul_pos (by exact_mod_cast hk) (by linarith)
  have hstep (m : ℕ) (hm : m + 2 ≤ k) : ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ k u →
      HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ (m + 1) u) (gagliardoNirenbergExponent k p (m + 1)) μ ^ 2 ≤
        C * eLpNorm (iteratedFDeriv ℝ m u) (gagliardoNirenbergExponent k p m) μ *
          eLpNorm (iteratedFDeriv ℝ (m + 2) u) (gagliardoNirenbergExponent k p (m + 2)) μ := by
    have := holderTriple_gagliardoNirenbergExponent hkp m
    obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_succ_sq_le (μ := μ) (F := F)
      (s := ENNReal.ofReal (k * p / (m + 1 : ℕ) / 2))
      (one_lt_gagliardoNirenbergExponent (k := k) (n := m) hp (by omega))
      (one_lt_gagliardoNirenbergExponent (k := k) (n := m + 2) hp hm) m
    refine ⟨C, fun u hu hc ↦ ?_⟩
    rw [← ofReal_div_two_mul_two_eq_gagliardoNirenbergExponent hkp m]
    exact hC u hu hc hm
  choose! C hC using hstep
  refine ⟨1 + ∑ m ∈ Finset.range k, (C m : ℝ), le_add_of_nonneg_right (by positivity),
    fun u hu hc j hj ↦ ?_⟩
  set a : ℕ → ℝ := fun n ↦
    (eLpNorm (iteratedFDeriv ℝ n u) (gagliardoNirenbergExponent k p n) μ).toReal
  have hfin (n : ℕ) (hn : n ≤ k) :
      eLpNorm (iteratedFDeriv ℝ n u) (gagliardoNirenbergExponent k p n) μ ≠ ∞ :=
    (hu.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn) hc).eLpNorm_ne_top
  have hrec (n : ℕ) (hn : 0 < n) (hnk : n < k) :
      a n ^ 2 ≤ (1 + ∑ m ∈ Finset.range k, (C m : ℝ)) * a (n - 1) * a (n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hfin m (by omega))) (hfin (m + 2) (by omega))) (hC m (by omega) u hu hc)
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    rw [Nat.add_sub_cancel]
    refine h.trans ?_
    gcongr
    calc (C m : ℝ) ≤ ∑ m ∈ Finset.range k, (C m : ℝ) :=
          Finset.single_le_sum (f := fun m ↦ (C m : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _)
            (Finset.mem_range.2 (by omega))
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have h := pow_le_mul_pow_mul_pow_of_sq_le_mul (a := a) (by positivity)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hrec hj
  simpa only [a, gagliardoNirenbergExponent_zero, eLpNorm_iteratedFDeriv_zero] using h

/-- Taking `k`-th roots in a geometric bound `x ^ k ≤ D ^ k A ^ (k - j) B ^ j`. -/
private theorem le_mul_rpow_mul_rpow_of_pow_le {j k : ℕ} (hk : k ≠ 0) (hjk : j ≤ k) {x A B D : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : x ^ k ≤ D ^ k * A ^ (k - j) * B ^ j) :
    x ≤ D * A ^ (1 - (j : ℝ) / k) * B ^ ((j : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (pow_le_pow_iff_left₀ hx (by positivity) hk).1 (h.trans_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hA, ← Real.rpow_mul_natCast hB,
    show (1 - (j : ℝ) / k) * k = ((k - j : ℕ) : ℝ) by rw [Nat.cast_sub hjk]; field_simp,
    show (j : ℝ) / k * k = (j : ℕ) by field_simp, Real.rpow_natCast, Real.rpow_natCast]

/-- Passing from a real bound on `toReal` values back to `ℝ≥0∞`. -/
private theorem le_ofReal_mul_rpow_mul_rpow {X A B : ℝ≥0∞} {C s t : ℝ} (hX : X ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : X.toReal ≤ C * A.toReal ^ s * B.toReal ^ t) :
    X ≤ ENNReal.ofReal C * A ^ s * B ^ t := by
  rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hB,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ht, ← ENNReal.ofReal_mul'
      (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The exponent `q` with `k / q = j / p` is the exponent `gagliardoNirenbergExponent k p j`. -/
private theorem eq_gagliardoNirenbergExponent {p q : ℝ≥0∞} (hp : p ≠ ∞) (hp0 : p ≠ 0) {j k : ℕ}
    (hk : k ≠ 0) (hq : (k : ℝ≥0∞) * q⁻¹ = j * p⁻¹) :
    q = gagliardoNirenbergExponent k p.toReal j := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← inv_inv q, gagliardoNirenbergExponent, inv_inj]
  refine (ENNReal.mul_right_inj (a := (k : ℝ≥0∞)) (by exact_mod_cast hk) (by simp)).1 ?_
  have hpinv : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hpr, ENNReal.ofReal_toReal hp]
  rw [hq, hpinv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp

/-- The Gagliardo–Nirenberg inequality for the `toReal` values of the norms, with the exponent
`gagliardoNirenbergExponent k p j = k p / j` of `D^j u`. -/
private theorem exists_toReal_eLpNorm_iteratedFDeriv_le {p : ℝ} (hp : 1 < p) {j k : ℕ}
    (hk : k ≠ 0) (hjk : j ≤ k) :
    ∃ C : ℝ, ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      (eLpNorm (iteratedFDeriv ℝ j u) (gagliardoNirenbergExponent k p j) μ).toReal ≤
        C * (eLpNorm u ∞ μ).toReal ^ (1 - (j : ℝ) / k) *
          (eLpNorm (iteratedFDeriv ℝ k u) (gagliardoNirenbergExponent k p k) μ).toReal ^
            ((j : ℝ) / k) := by
  obtain ⟨c, hc, hlog⟩ := exists_toReal_eLpNorm_iteratedFDeriv_pow_le (μ := μ) (F := F) hp k
  refine ⟨c ^ (j * (k - j)), fun u hu huc ↦ le_mul_rpow_mul_rpow_of_pow_le hk hjk
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by positivity) ?_⟩
  refine (hlog u hu huc j hjk).trans ?_
  rw [← pow_mul]
  gcongr
  exact Nat.div_le_self _ _

/-- **The Gagliardo–Nirenberg interpolation inequality** with an `L^∞` endpoint. Let `1 < p < ∞`,
`0 ≤ j ≤ k` with `k ≠ 0`, and let `q` be given by `1 / q = (j / k) (1 / p)`. There is a constant
`C` such that every `C^k` function `u` with compact support satisfies

`‖D^j u‖_{L^q} ≤ C ‖u‖_{L^∞} ^ (1 - j / k) ‖D^k u‖_{L^p} ^ (j / k)`.

For `j = 0` this is `‖u‖_∞ ≤ C ‖u‖_∞` (with `q = ∞`), for `j = k` it is `‖D^k u‖_p ≤ C ‖D^k u‖_p`.
-/
theorem exists_eLpNorm_iteratedFDeriv_le {p q : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {j k : ℕ}
    (hk : k ≠ 0) (hjk : j ≤ k) (hq : (k : ℝ≥0∞) * q⁻¹ = j * p⁻¹) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ j u) q μ ≤
        C * eLpNorm u ∞ μ ^ (1 - (j : ℝ) / k) *
          eLpNorm (iteratedFDeriv ℝ k u) p μ ^ ((j : ℝ) / k) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hgk : gagliardoNirenbergExponent k p.toReal k = p := by
    rw [gagliardoNirenbergExponent_of_pos (by positivity) (Nat.pos_of_ne_zero hk),
      mul_div_cancel_left₀ _ hkpos.ne', ENNReal.ofReal_toReal hp']
  obtain ⟨C, hGN⟩ := exists_toReal_eLpNorm_iteratedFDeriv_le (μ := μ) (F := F) hpr hk hjk
  refine ⟨C.toNNReal, fun u hu hc ↦ ?_⟩
  rw [eq_gagliardoNirenbergExponent hp' hp0 hk hq, ENNReal.ofNNReal_toNNReal]
  conv_rhs => rw [← hgk]
  refine le_ofReal_mul_rpow_mul_rpow ?_ ?_ ?_ (by
    rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hjk) (by positivity) (hGN u hu hc)
  · exact (hu.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hjk) hc).eLpNorm_ne_top
  · exact (hu.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
  · exact (hu.memLp_iteratedFDeriv_of_hasCompactSupport le_rfl hc).eLpNorm_ne_top

section Bilinear

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The interpolation step of the Moser product estimate: the product of the
Gagliardo–Nirenberg type bounds `X ^ (1 - a / k) Y ^ (a / k)` and `A ^ (1 - b / k) D ^ (b / k)`
for two factors of a Leibniz term is at most
`(A X) ^ (1 - (a + b) / k) (A Y + D X) ^ ((a + b) / k)`. For `a + b = k ≠ 0` the right side is
`A Y + D X`. -/
theorem rpow_mul_rpow_mul_rpow_mul_rpow_le {k a b : ℕ} (hab : a + b ≤ k) (X Y A D : ℝ≥0∞) :
    X ^ (1 - (a : ℝ) / k) * Y ^ ((a : ℝ) / k) * (A ^ (1 - (b : ℝ) / k) * D ^ ((b : ℝ) / k)) ≤
      (A * X) ^ (1 - ((a + b : ℕ) : ℝ) / k) * (A * Y + D * X) ^ (((a + b : ℕ) : ℝ) / k) := by
  have hα : 0 ≤ (a : ℝ) / k := by positivity
  have hβ : 0 ≤ (b : ℝ) / k := by positivity
  have hab' : ((a + b : ℕ) : ℝ) / k = (a : ℝ) / k + (b : ℝ) / k := by push_cast; rw [add_div]
  have hs : 0 ≤ 1 - ((a + b : ℕ) : ℝ) / k :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hab) (Nat.cast_nonneg k))
  set s := 1 - ((a + b : ℕ) : ℝ) / k with hs_def
  have h1 : 1 - (a : ℝ) / k = s + (b : ℝ) / k := by rw [hs_def, hab']; ring
  have h2 : 1 - (b : ℝ) / k = s + (a : ℝ) / k := by rw [hs_def, hab']; ring
  rw [h1, h2, hab', ENNReal.rpow_add_of_nonneg _ _ hs hβ, ENNReal.rpow_add_of_nonneg _ _ hs hα,
    ENNReal.rpow_add_of_nonneg _ _ hα hβ]
  calc X ^ s * X ^ ((b : ℝ) / k) * Y ^ ((a : ℝ) / k) *
        (A ^ s * A ^ ((a : ℝ) / k) * D ^ ((b : ℝ) / k))
      = (A * X) ^ s * ((A * Y) ^ ((a : ℝ) / k) * (D * X) ^ ((b : ℝ) / k)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ hα,
          ENNReal.mul_rpow_of_nonneg _ _ hβ]
        ring
    _ ≤ (A * X) ^ s * ((A * Y + D * X) ^ ((a : ℝ) / k) * (A * Y + D * X) ^ ((b : ℝ) / k)) := by
        gcongr
        · exact le_self_add
        · exact le_add_self

/-- **The Moser product estimate.** For `1 < p < ∞`, every order `k` and every continuous bilinear
map `B`, the `k`-th derivative of `x ↦ B (u x) (v x)` is controlled in `L^p` by the endpoint
products of `u` and `v`: there is a constant `C`, independent of `B`, `u` and `v`, with

`‖D^k (B (u, v))‖_{L^p} ≤ C ‖B‖ (‖u‖_{L^∞} ‖D^k v‖_{L^p} + ‖D^k u‖_{L^p} ‖v‖_{L^∞})`

for all `C^k` functions `u` and `v` with compact support. The intermediate terms of the Leibniz
expansion are estimated by Hölder's inequality and the Gagliardo–Nirenberg inequality
`TauCeti.exists_eLpNorm_iteratedFDeriv_le`. -/
theorem exists_eLpNorm_iteratedFDeriv_bilinear_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (B : F →L[ℝ] G →L[ℝ] H) (u : E → F) (v : E → G), ContDiff ℝ k u →
      HasCompactSupport u → ContDiff ℝ k v → HasCompactSupport v →
      eLpNorm (iteratedFDeriv ℝ k (fun x ↦ B (u x) (v x))) p μ ≤
        C * ‖B‖ₑ * (eLpNorm u ∞ μ * eLpNorm (iteratedFDeriv ℝ k v) p μ +
          eLpNorm (iteratedFDeriv ℝ k u) p μ * eLpNorm v ∞ μ) := by
  have hp1 : 1 ≤ p := hp.le
  rcases eq_or_ne k 0 with rfl | hk
  · -- `‖B (u, v)‖_p ≤ ‖B‖ ‖u‖_∞ ‖v‖_p`.
    refine ⟨1, fun B u v hu _ hv _ ↦ ?_⟩
    rw [eLpNorm_iteratedFDeriv_zero, eLpNorm_iteratedFDeriv_zero, eLpNorm_iteratedFDeriv_zero,
      ENNReal.coe_one, one_mul]
    refine (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := ∞) (q := p) B
      hu.continuous.aestronglyMeasurable hv.continuous.aestronglyMeasurable).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right le_self_add _
  set q : ℕ → ℝ≥0∞ := fun i ↦ ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹
  have hGNu : ∀ i ≤ k, ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (iteratedFDeriv ℝ i u) (q i) μ ≤ C * eLpNorm u ∞ μ ^ (1 - (i : ℝ) / k) *
        eLpNorm (iteratedFDeriv ℝ k u) p μ ^ ((i : ℝ) / k) := fun i hi ↦
    exists_eLpNorm_iteratedFDeriv_le hp hp' hk hi (ENNReal.natCast_mul_inv_inv_div hk i)
  have hGNv : ∀ i ≤ k, ∃ C : ℝ≥0, ∀ v : E → G, ContDiff ℝ k v → HasCompactSupport v →
      eLpNorm (iteratedFDeriv ℝ (k - i) v) (q (k - i)) μ ≤
        C * eLpNorm v ∞ μ ^ (1 - ((k - i : ℕ) : ℝ) / k) *
          eLpNorm (iteratedFDeriv ℝ k v) p μ ^ (((k - i : ℕ) : ℝ) / k) := fun i _ ↦
    exists_eLpNorm_iteratedFDeriv_le hp hp' hk (Nat.sub_le k i)
      (ENNReal.natCast_mul_inv_inv_div hk _)
  choose! CF hCF using hGNu
  choose! CG hCG using hGNv
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ≥0) * CF i * CG i,
    fun B u v hu hc hv hc' ↦ ?_⟩
  refine (B.eLpNorm_iteratedFDeriv_le_of_bilinear (μ := μ) hu hv le_rfl hp1 (q := q)
    (r := fun i ↦ q (k - i)) (fun i hi ↦ ENNReal.HolderTriple.natCast_mul_inv_div hk hi)).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc ‖B‖ₑ * (k.choose i : ℝ≥0∞) * eLpNorm (iteratedFDeriv ℝ i u) (q i) μ *
        eLpNorm (iteratedFDeriv ℝ (k - i) v) (q (k - i)) μ
      ≤ ‖B‖ₑ * (k.choose i : ℝ≥0∞) *
          (CF i * eLpNorm u ∞ μ ^ (1 - (i : ℝ) / k) *
            eLpNorm (iteratedFDeriv ℝ k u) p μ ^ ((i : ℝ) / k)) *
          (CG i * eLpNorm v ∞ μ ^ (1 - ((k - i : ℕ) : ℝ) / k) *
            eLpNorm (iteratedFDeriv ℝ k v) p μ ^ (((k - i : ℕ) : ℝ) / k)) := by
        gcongr
        exacts [hCF i hik u hu hc, hCG i hik v hv hc']
    _ = ‖B‖ₑ * (k.choose i : ℝ≥0∞) * CF i * CG i *
          (eLpNorm u ∞ μ ^ (1 - (i : ℝ) / k) *
            eLpNorm (iteratedFDeriv ℝ k u) p μ ^ ((i : ℝ) / k) *
          (eLpNorm v ∞ μ ^ (1 - ((k - i : ℕ) : ℝ) / k) *
            eLpNorm (iteratedFDeriv ℝ k v) p μ ^ (((k - i : ℕ) : ℝ) / k))) := by ring
    _ ≤ ‖B‖ₑ * (k.choose i : ℝ≥0∞) * CF i * CG i *
          (eLpNorm u ∞ μ * eLpNorm (iteratedFDeriv ℝ k v) p μ +
            eLpNorm (iteratedFDeriv ℝ k u) p μ * eLpNorm v ∞ μ) := by
        gcongr
        refine (rpow_mul_rpow_mul_rpow_mul_rpow_le (k := k) (a := i) (b := k - i) (by omega)
          _ _ _ _).trans_eq ?_
        rw [Nat.add_sub_cancel' hik, div_self (by exact_mod_cast hk), sub_self, ENNReal.rpow_zero,
          ENNReal.rpow_one, one_mul]
        ring
    _ = _ := by push_cast; ring

/-- **The Moser product estimate**, for the real-valued norms `lpNorm`: for `1 < p < ∞` and every
order `k` there is a constant `C ≥ 0`, independent of `B`, `u` and `v`, with

`‖D^k (B (u, v))‖_{L^p} ≤ C ‖B‖ (‖u‖_{L^∞} ‖D^k v‖_{L^p} + ‖D^k u‖_{L^p} ‖v‖_{L^∞})`

for all `C^k` functions `u` and `v` with compact support. Every norm involved is finite, so this
is `TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le` read through `ENNReal.toReal`. -/
theorem exists_lpNorm_iteratedFDeriv_bilinear_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (B : F →L[ℝ] G →L[ℝ] H) (u : E → F) (v : E → G), ContDiff ℝ k u →
      HasCompactSupport u → ContDiff ℝ k v → HasCompactSupport v →
      lpNorm (iteratedFDeriv ℝ k (fun x ↦ B (u x) (v x))) p μ ≤
        C * ‖B‖ * (lpNorm u ∞ μ * lpNorm (iteratedFDeriv ℝ k v) p μ +
          lpNorm (iteratedFDeriv ℝ k u) p μ * lpNorm v ∞ μ) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_bilinear_le (μ := μ) (F := F) (G := G)
    (H := H) hp hp' k
  refine ⟨C, C.coe_nonneg, fun B u v hu hc hv hc' ↦ ?_⟩
  -- Every norm on the right is finite, so the estimate passes to `toReal`.
  have huT := (hu.continuous.memLp_of_hasCompactSupport hc (p := ∞) (μ := μ)).eLpNorm_ne_top
  have hvT := (hv.continuous.memLp_of_hasCompactSupport hc' (p := ∞) (μ := μ)).eLpNorm_ne_top
  have huD := (hu.memLp_iteratedFDeriv_of_hasCompactSupport le_rfl hc (p := p)
    (μ := μ)).eLpNorm_ne_top
  have hvD := (hv.memLp_iteratedFDeriv_of_hasCompactSupport le_rfl hc' (p := p)
    (μ := μ)).eLpNorm_ne_top
  have hrhs : (C : ℝ≥0∞) * ‖B‖ₑ * (eLpNorm u ∞ μ * eLpNorm (iteratedFDeriv ℝ k v) p μ +
      eLpNorm (iteratedFDeriv ℝ k u) p μ * eLpNorm v ∞ μ) ≠ ∞ := by
    finiteness
  refine (ENNReal.toReal_mono hrhs (hC B u v hu hc hv hc')).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal]
  simp only [toReal_eLpNorm]

end Bilinear

end GagliardoNirenberg

section Scaling

open Module

/-- Testing a putative Gagliardo–Nirenberg inequality on the dilate `u (r⁻¹ •)` of a compactly
supported `Cᵏ` function `u` and collecting the powers of `r`: the left side carries
`r ^ (d / q)` and the right side `r ^ (d / 2 - θ)`. -/
private theorem ofReal_rpow_mul_eLpNorm_le_of_forall {q : ℝ≥0∞} {k : ℕ∞} {θ : ℝ} {C : ℝ≥0}
    (h : ∀ u : E → ℝ, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm u q μ ≤ C * (eLpNorm u 2 μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ))
    {u : E → ℝ} (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) (hB : eLpNorm u 2 μ ≠ ∞)
    (hG : eLpNorm (fderiv ℝ u) 2 μ ≠ ∞) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal)) * eLpNorm u q μ ≤
      C * (ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / 2 - θ)) *
        (eLpNorm u 2 μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ)) := by
  have h1 := h (fun x ↦ u (r⁻¹ • x))
    (hu.comp (ContDiff.const_smul r⁻¹ (contDiff_id (𝕜 := ℝ) (E := E))))
    (huc.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))))
  rw [μ.eLpNorm_comp_inv_smul _ hr.ne' q, μ.eLpNorm_comp_inv_smul _ hr.ne' 2,
    μ.eLpNorm_fderiv_comp_inv_smul _ hr.ne' 2, abs_of_pos hr, ENNReal.toReal_ofNat] at h1
  -- Each powered factor `(r ^ a * X) ^ t` splits as `r ^ (a * t) * X ^ t`.
  have hpow (a t : ℝ) {X : ℝ≥0∞} (hX : X ≠ ∞) :
      (ENNReal.ofReal (r ^ a) * X) ^ t = ENNReal.ofReal (r ^ (a * t)) * X ^ t := by
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hX,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), Real.rpow_mul hr.le]
  -- The powers of `r` on the right side combine to `r ^ (d / 2 - θ)`.
  have hexp : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / 2 * (1 - θ))) *
      ENNReal.ofReal (r ^ (((finrank ℝ E : ℝ) / 2 - 1) * θ)) =
        ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / 2 - θ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
    ring_nf
  rw [hpow _ _ hB, hpow _ _ hG] at h1
  refine h1.trans_eq ?_
  rw [← hexp]
  ring

/-- **Scaling forces the exponent of the Gagliardo–Nirenberg inequality.** Let `E` be a nontrivial
finite-dimensional real normed space of dimension `d` with an additive Haar measure `μ`, and let
`q ≠ 0`. If for some real `θ` and some constant `C` the inequality

`‖u‖_q ≤ C ‖u‖₂ ^ (1 - θ) ‖Du‖₂ ^ θ`

holds for every compactly supported `Cᵏ` function `u : E → ℝ`, then `θ = d / 2 - d / q`, where
`1 / q` is `0` for `q = ∞`. -/
theorem eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow [Nontrivial E] {q : ℝ≥0∞} (hq : q ≠ 0)
    {k : ℕ∞} {θ : ℝ} {C : ℝ≥0}
    (h : ∀ u : E → ℝ, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm u q μ ≤ C * (eLpNorm u 2 μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ)) :
    θ = finrank ℝ E / 2 - finrank ℝ E * (q⁻¹).toReal := by
  -- Fix one bump function; its dilates are admissible test functions.
  set φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφc : Continuous (φ : E → ℝ) := (φ.contDiff (n := 0)).continuous
  have hdφc : Continuous (fderiv ℝ (φ : E → ℝ)) :=
    (φ.contDiff (n := 1)).continuous_fderiv one_ne_zero
  have hφ0 : (φ : E → ℝ) 0 ≠ 0 := by
    rw [φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])]
    exact one_ne_zero
  -- The bump is not constant, since it vanishes at distance `2` from the origin.
  have hdφ : ∃ x, fderiv ℝ (φ : E → ℝ) x ≠ 0 := by
    by_contra! hcon
    obtain ⟨y, hy⟩ := exists_norm_eq E (zero_le_two (α := ℝ))
    refine hφ0 ((is_const_of_fderiv_eq_zero (φ.contDiff (n := 1)).differentiable_one hcon
      0 y).trans (φ.zero_of_le_dist ?_))
    rw [dist_zero_right, hy]
  obtain ⟨x₁, hx₁⟩ := hdφ
  set A := eLpNorm (φ : E → ℝ) q μ
  set B := eLpNorm (φ : E → ℝ) 2 μ
  set G := eLpNorm (fderiv ℝ (φ : E → ℝ)) 2 μ with hG
  -- A continuous function vanishing almost everywhere vanishes identically.
  have hφne : (φ : E → ℝ) ≠ 0 := fun h1 ↦ hφ0 (congrFun h1 0)
  have hA : A ≠ 0 := fun h0 ↦ hφne
    ((Continuous.ae_eq_iff_eq μ hφc continuous_zero).1 ((eLpNorm_eq_zero_iff hq).1 h0))
  have hB0 : B ≠ 0 := fun h0 ↦ hφne
    ((Continuous.ae_eq_iff_eq μ hφc continuous_zero).1 ((eLpNorm_eq_zero_iff two_ne_zero).1 h0))
  have hG0 : G ≠ 0 := by
    intro h0
    replace h0 := (eLpNorm_norm _ hdφc.aestronglyMeasurable).trans (hG ▸ h0)
    have h1 : (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖) = 0 :=
      (Continuous.ae_eq_iff_eq μ hdφc.norm continuous_zero).1
        ((eLpNorm_eq_zero_iff two_ne_zero).1 h0)
    exact hx₁ (norm_eq_zero.1 (congrFun h1 x₁))
  have hBt : B ≠ ∞ :=
    (hφc.memLp_of_hasCompactSupport (μ := μ) (p := 2) φ.hasCompactSupport).eLpNorm_lt_top.ne
  have hGt : G ≠ ∞ := (hdφc.memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))).eLpNorm_lt_top.ne
  have hK : B ^ (1 - θ) * G ^ θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hB0 hBt)
      (ENNReal.rpow_ne_top_of_ne_zero hG0 hGt)
  have he := Real.eq_zero_of_forall_rpow_le (K := C * (B ^ (1 - θ) * G ^ θ).toReal / A.toReal)
    fun r hr ↦ Real.rpow_sub_le_div_of_ofReal_rpow_mul_le hr hA hK
      (ofReal_rpow_mul_eLpNorm_le_of_forall h (φ.contDiff (n := k)) φ.hasCompactSupport hBt hGt hr)
  rw [ENNReal.toReal_inv, ← div_eq_mul_inv]
  linarith

end Scaling

end TauCeti
