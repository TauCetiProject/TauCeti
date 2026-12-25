/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Sobolev
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Bilinear
public import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.Analysis.PDE.HeatKernel.GradientEnergy
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.Analysis.PDE.HeatKernel.WeakDerivStep
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.MildSolution.Solenoidal
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.IntervalIndicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict

/-!
# The Fujita–Kato theorem

Let `E` be a real inner product space of dimension three. The seminorm of `\dot H^{1/2}` is
invariant under the scaling of the Navier–Stokes equations. This file constructs mild solutions in
`L⁴(0, T; H¹)` with initial data in `H^{1/2}`. They exist locally in time, and they exist on
`(0, T)` for every `T` when `|u₀|_{\dot H^{1/2}} ≤ c ν`. They are unique in `L⁴(0, T; H¹)`, and they
depend Lipschitz continuously on the datum.

The space `H¹` of vector fields is the weak-derivative graph `TauCeti.WeakDerivStep`. A path `u` in
`H¹` is a mild solution when its image in `Lʳ` under the Sobolev embedding satisfies
`TauCeti.IsNavierStokesMildSolutionAE`. The integral equation is imposed at almost every time,
because the Duhamel integral of a path in `L⁴(0, T; H¹)` need not converge at every time. In the
statements `r` is the Sobolev conjugate of `2`, given by `1/r + 1/d = 1/2`, and `p = r/2`. In
dimension three, `r = 6` and `p = 3`. The initial datum need not be solenoidal. If it is, the
solution takes values in `H¹_σ`.

## The argument

The tensor product maps `H¹ × H¹` to `W^{1,3/2}`, and `e^{νtΔ} ℙ div` maps `W^{1,3/2}` to `H¹` with
norm at most `C (νt)^(-3/4)`. By the Hardy–Littlewood–Sobolev inequality in time, the Duhamel term
is bounded on `L⁴(0, T; H¹)`, uniformly in `T`. The gradient of the Duhamel term is bounded by the
gradients of the two factors alone, and its graph norm by the gradient of either factor and the
graph norm of the other. Therefore only `∇e^{νtΔ} u₀` must be small in `L⁴(0, T; L²)`, and this is
bounded by `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}` for every `T`. The `L²` norm of `u₀` need not be small.
This linear estimate is `TauCeti.exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup`, in
`TauCeti.Analysis.PDE.HeatKernel.WeakDerivStep`.
The fixed-point argument is in `TauCeti.Analysis.ODE.WeaklySingular.Lp`.

The same estimates give Lipschitz dependence on the datum. If `∇e^{νtΔ} u₀` and `∇e^{νtΔ} v₀` are
small in `L⁴(0, T; L²)`, the difference of the two solutions is at most twice
`e^{νtΔ} (u₀ - v₀)` in `L⁴(0, T; H¹)` and in the seminorm `‖∇·‖_{L⁴(0, T; L²)}`. For a datum in
`H^{1/2}` the gradient of its heat flow is small on a short time interval, and it changes by at most
`(4ν)^(-1/4) |v₀ - u₀|_{\dot H^{1/2}}` when the datum changes, so a whole neighbourhood of the datum
shares this time interval.

For a datum in `H¹` the gradient of its heat flow has norm at most `T^(1/4) |u₀|_{\dot H^1}` in
`L⁴(0, T; L²)`, so the solution exists on `(0, T)` as soon as `T |u₀|⁴_{\dot H^1} ≤ c ν³`. This
time scales like `λ⁻²` under `u₀ ↦ λ u₀(λ ·)`. The interpolation inequality
`|u₀|²_{\dot H^{1/2}} ≤ ‖u₀‖₂ |u₀|_{\dot H^1}` turns the condition
`‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²` into the smallness condition for global solutions.

## Main results

* `TauCeti.exists_eLpNorm_weakFDeriv_integral_oseenConvolutionW1pL_le`: the bilinear estimate in
  `L⁴(0, T; \dot H^1)`, with the constant `C ν^(-3/4)`.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE`: local existence.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_le`: existence on `(0, T)` for every
  `T` for small data.
* `TauCeti.exists_eLpNorm_sub_le_of_isNavierStokesMildSolutionAE_of_le`: Lipschitz dependence on
  small data, on `(0, T)` for every `T`.
* `TauCeti.exists_pos_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le`: local Lipschitz
  dependence: every datum in `H^{1/2}` has a neighbourhood whose data have solutions on a common
  interval `(0, T)`, and the solution map is Lipschitz there.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le`: for data in `H¹`,
  existence on `(0, T)` whenever `T |u₀|⁴_{\dot H^1} ≤ c ν³`.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le`: existence on `(0, T)`
  for every `T` when `‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²`.
* `TauCeti.IsNavierStokesMildSolutionAE.ae_eq_of_memLp_four`: uniqueness.
* `TauCeti.eq_six_of_finrank_eq_three`, `TauCeti.two_div_four_add_finrank_div_eq_one` and
  `TauCeti.WeakDerivStep.memLp_four_sobolevEmbeddingTopL`: in dimension three the Sobolev conjugate
  of `2` is `6`, and the class `L⁴(0, T; L⁶)` of the solutions is the Prodi–Serrin class
  `2/4 + 3/6 = 1`. Dimension three lies in the range `2 ≤ d ≤ 4` of the Prodi–Serrin results
  (`TauCeti.finrank_mem_Icc_of_finrank_eq_three`).
* `TauCeti.IsNavierStokesMildSolutionAE.ae_mem_solenoidalW1pSubmodule`: solutions with solenoidal
  initial data take values in `H¹_σ`.

## References

* H. Fujita, T. Kato, *On the Navier–Stokes initial value problem I*, Arch. Rational Mech. Anal. 16
  (1964), 269–315.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 5.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Theorem 5.4.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Module Semigroups Set TopologicalSpace WeakDerivStep
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The tensor product of two `H¹` fields -/

section Tensor

variable {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] [ENNReal.HolderTriple 2 r s]

variable (s) in
/-- The tensor product `(u ⊗ v)(x) h = ⟪v(x), h⟫ u(x)` of two vector fields in `H¹`, as a continuous
bilinear map from `H¹ × H¹` to `W^{1,s}`. Here `r < ∞` is the Sobolev conjugate of `2`, given by
`1/r + 1/d = 1/2` with `d` the dimension of `E`, and `1/s = 1/2 + 1/r`. In dimension three,
`r = 6` and `s = 3/2`. -/
def tensorW1pL (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    WeakDerivStep volume ⊤ s (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) s ((volume : Measure E).restrict (⊤ : Opens E)))) :=
  ContinuousLinearMap.holderW1pL (H := E →L[ℝ] E) (r := s) (rankOne ℝ) hr hexp

variable (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
  (u v : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- The tensor product is represented by the pointwise rank-one fields. -/
theorem coeFn_prev_tensorW1pL : ⇑(prev _ (tensorW1pL s hr hexp u v)) =ᵐ[volume]
    fun x ↦ rankOne ℝ (prev _ u x) (prev _ v x) :=
  ContinuousLinearMap.coeFn_prev_holderW1pL (H := E →L[ℝ] E) _ hr hexp u v

/-- The weak derivative of the tensor product is given by the product rule,
`D(u ⊗ v) = (Du) ⊗ v + u ⊗ (Dv)`. -/
theorem coeFn_weakFDeriv_tensorW1pL : ⇑(weakFDeriv _ (tensorW1pL s hr hexp u v)) =ᵐ[volume]
    fun x ↦ (rankOne ℝ).precompL E (weakFDeriv _ u x) (prev _ v x) +
      (rankOne ℝ).precompR E (prev _ u x) (weakFDeriv _ v x) :=
  ContinuousLinearMap.coeFn_weakFDeriv_holderW1pL (H := E →L[ℝ] E) _ hr hexp u v

/-- The bounds for the tensor product of two `H¹` fields: `‖u ⊗ v‖_s` is at most `C ‖u‖₂ ‖∇v‖₂` and
at most `C ‖∇u‖₂ ‖v‖₂`, and `‖∇(u ⊗ v)‖_s` is at most `2 C ‖∇u‖₂ ‖∇v‖₂`, where
`C = TauCeti.sobolevConst d 2`. -/
theorem norm_tensorW1pL_le :
    ‖prev _ (tensorW1pL s hr hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) 2 * (‖prev _ u‖ * ‖weakFDeriv _ v‖) ∧
      ‖prev _ (tensorW1pL s hr hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) 2 * (‖weakFDeriv _ u‖ * ‖prev _ v‖) ∧
      ‖weakFDeriv _ (tensorW1pL s hr hexp u v)‖ ≤
        2 * sobolevConst (finrank ℝ E) 2 * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) :=
  ContinuousLinearMap.norm_holderW1pL_le (H := E →L[ℝ] E) _ hr hexp u v
    fun x y ↦ (norm_rankOne x y).le

end Tensor

/-! ### The bilinear estimate -/

section Bilinear

variable {p r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
  [ENNReal.HolderTriple r r p] [ENNReal.HolderTriple 2 r s] {ν T : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ r)] [Fact (1 ≤ s)] in
/-- In dimension three the operator `e^{tΔ} ℙ div` from `W^{1,s}`, `s = 3/2`, to `H¹` has the
singularity `t^(-3/4)`. -/
private theorem neg_half_sub_eq (hE : finrank ℝ E = 3)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    -(1 / 2 : ℝ) - finrank ℝ E / 2 * (1 / s.toReal - 1 / (2 : ℝ≥0∞).toReal) =
      -(1 - ((4 : ℝ≥0) : ℝ)⁻¹) := by
  have hr := ENNReal.toReal_inv_add_inv_eq_inv two_ne_zero hexp
  have hrinv : r⁻¹ ≠ ∞ := ne_top_of_le_ne_top (by simp) (hexp ▸ le_self_add)
  have hs : (2 : ℝ≥0∞).toReal⁻¹ + r.toReal⁻¹ = s.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add (by simp) hrinv,
      ENNReal.HolderTriple.inv_add_inv_eq_inv 2 r s, ENNReal.toReal_inv]
  rw [hE] at hr ⊢
  rw [one_div s.toReal, ← hs, one_div (2 : ℝ≥0∞).toReal]
  norm_num at hr ⊢
  linarith

/-- The graph norm bounds that follow from bounds on the components. Here `w`, `wp`, `wd` are the
graph norm of a product and the norms of its field and of its weak derivative. The letters `u` and
`v` have the same meaning for its factors. -/
private theorem le_mul_of_component_le {c K w wp wd u ud v vp vd up : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hw : w ≤ wp + wd) (hl : wp ≤ c * (K * (up * vd))) (hr : wp ≤ c * (K * (ud * vp)))
    (hd : wd ≤ c * (2 * K * (ud * vd))) (hud₀ : 0 ≤ ud) (hvd₀ : 0 ≤ vd) (hup : up ≤ u)
    (hud : ud ≤ u) (hvp : vp ≤ v) (hvd : vd ≤ v) :
    w ≤ c * (3 * K) * (ud * v) ∧ w ≤ c * (3 * K) * (u * vd) ∧
      wd ≤ c * (3 * K) * (ud * vd) := by
  refine ⟨?_, ?_, ?_⟩
  · calc w ≤ c * (K * (ud * vp)) + c * (2 * K * (ud * vd)) := hw.trans (add_le_add hr hd)
      _ ≤ c * (K * (ud * v)) + c * (2 * K * (ud * v)) := by gcongr
      _ = _ := by ring
  · calc w ≤ c * (K * (up * vd)) + c * (2 * K * (ud * vd)) := hw.trans (add_le_add hl hd)
      _ ≤ c * (K * (u * vd)) + c * (2 * K * (u * vd)) := by gcongr
      _ = _ := by ring
  · refine hd.trans ?_
    rw [mul_assoc c]
    gcongr
    norm_num

variable (E r s) in
/-- The singular bounds for `(u, v) ↦ e^{νtΔ} ℙ div (u ⊗ v)` from `H¹ × H¹` to `H¹` in dimension
three, in the form used by the abstract theory. -/
private theorem exists_norm_oseenConvolutionW1pL_tensorW1pL_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ t, 0 < t → ∀ u v : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t)
          (tensorW1pL s hr hexp u v)‖ ≤ (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
            t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDeriv _ u‖ * ‖v‖) ∧
      ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t)
          (tensorW1pL s hr hexp u v)‖ ≤ (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
            t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖u‖ * ‖weakFDeriv _ v‖) ∧
      ‖weakFDeriv _ (oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t)
          (tensorW1pL s hr hexp u v))‖ ≤ (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
            t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionW1pL_apply_le E
  have hK : (0 : ℝ) ≤ sobolevConst (finrank ℝ E) 2 := NNReal.zero_le_coe
  refine ⟨C * (3 * sobolevConst (finrank ℝ E) 2), by positivity, fun ν hν t ht u v ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hb (mul_pos hν ht) hs (ENNReal.HolderTriple.le 2 r s)
    (tensorW1pL s hr hexp u v)
  obtain ⟨hl, hr', hd⟩ := norm_tensorW1pL_le (s := s) hr hexp u v
  have hc : 0 ≤ C * (ν * t) ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) := by positivity
  have hcK : (C * (3 * sobolevConst (finrank ℝ E) 2) * ν ^ (-(3 / 4) : ℝ)).toNNReal *
      t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) =
        C * (ν * t) ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (3 * sobolevConst (finrank ℝ E) 2) := by
    rw [Real.coe_toNNReal _ (by positivity), Real.mul_rpow hν.le ht.le]
    norm_num
    ring
  rw [neg_half_sub_eq hE hexp] at h₁ h₂
  rw [hcK]
  exact le_mul_of_component_le hc hK (norm_le_norm_prev_add_norm_weakFDeriv _ _)
    (h₁.trans (mul_le_mul_of_nonneg_left hl hc)) (h₁.trans (mul_le_mul_of_nonneg_left hr' hc))
    (h₂.trans (mul_le_mul_of_nonneg_left hd hc)) (norm_nonneg _) (norm_nonneg _)
    (norm_prev_le _ u) (norm_weakFDeriv_le _ u) (norm_prev_le _ v) (norm_weakFDeriv_le _ v)

variable (E r s) in
/-- **The bilinear estimate of the Fujita–Kato theorem.** Let `E` have dimension three, so that
`r = 6` and `s = 3/2`. There is a constant `C ≥ 0` such that for every `ν > 0`, every `T` and all
almost everywhere strongly measurable paths `u`, `v` in `H¹` on `(0, T)`, the gradient of the
Duhamel term `t ↦ ∫₀ᵗ e^{ν(t-τ)Δ} ℙ div (u ⊗ v)(τ) dτ` has norm in `L⁴(0, T; L²)` at most
`C ν^(-3/4) ‖∇u‖_{L⁴(0, T; L²)} ‖∇v‖_{L⁴(0, T; L²)}`. The constant does not depend on `ν`, `T`,
`u` or `v`. -/
theorem exists_eLpNorm_weakFDeriv_integral_oseenConvolutionW1pL_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν T : ℝ⦄, 0 < ν → ∀ ⦃u v : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))⦄,
      AEStronglyMeasurable u (volume.restrict (Ioo 0 T)) →
      AEStronglyMeasurable v (volume.restrict (Ioo 0 T)) →
        eLpNorm (fun t ↦ weakFDeriv _ (∫ τ in 0..t,
            oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ))
              (tensorW1pL s hr hexp (u τ) (v τ)))) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (C * ν ^ (-(3 / 4) : ℝ)) *
            (eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) *
              eLpNorm (fun t ↦ weakFDeriv _ (v t)) 4 (volume.restrict (Ioo 0 T))) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionW1pL_tensorW1pL_le E r s hE hr hexp hs
  refine ⟨duhamelConst 4 * C, by positivity, fun ν T hν u v hu hv ↦ ?_⟩
  have h := eLpNorm_clm_integral_clm_apply_bilin_le (q := 4) (B := tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (P₁ := weakFDerivL _) (P₂ := weakFDerivL _) (by norm_num)
    (continuousOn_oseenConvolutionW1pL_mul_apply (q := 2) _ ENNReal.ofNat_ne_top ν) (weakFDerivL _)
    (fun t ht x y ↦ by simpa only [weakFDerivL_apply] using (hb hν t ht x y).2.2) hu hv
  rw [mul_assoc, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
  simpa only [weakFDerivL_apply, ENNReal.coe_ofNat, ENNReal.ofNNReal_toNNReal] using h

/-- The nonlinearity in `H¹` and in `Lʳ` agree: the Sobolev embedding maps
`e^{tΔ} ℙ div (u ⊗ v)`, computed in `H¹`, to the same expression computed in `Lʳ`. -/
theorem sobolevEmbeddingTopL_oseenConvolutionW1pL_tensorW1pL (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hs₂ : s ≤ 2) (t : ℝ)
    (u v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    sobolevEmbeddingTopL hr hexp
        (oseenConvolutionW1pL (E := E) hs hs₂ t (tensorW1pL s hr hexp u v)) =
      oseenConvolutionL (ENNReal.HolderTriple.le r r p) t
        (tensorLpL p (sobolevEmbeddingTopL hr hexp u) (sobolevEmbeddingTopL hr hexp v)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [oseenConvolutionW1pL_of_nonpos hs hs₂ ht, oseenConvolutionL_of_nonpos _ ht, zero_apply,
      zero_apply, map_zero]
  have hF : ⇑(prev _ (tensorW1pL s hr hexp u v)) =ᵐ[volume]
      tensorLpL p (sobolevEmbeddingTopL hr hexp u) (sobolevEmbeddingTopL hr hexp v) := by
    filter_upwards [coeFn_prev_tensorW1pL (s := s) hr hexp u v,
      coeFn_tensorLpL (p := p) (sobolevEmbeddingTopL hr hexp u) (sobolevEmbeddingTopL hr hexp v),
      coeFn_sobolevEmbeddingTopL hr hexp u, coeFn_sobolevEmbeddingTopL hr hexp v]
      with x h₁ h₂ hu hv
    rw [h₁, h₂, hu, hv]
  refine Lp.ext ((coeFn_sobolevEmbeddingTopL hr hexp _).trans
    ((coeFn_prev_oseenConvolutionW1pL hs hs₂ ht _).trans ?_))
  rw [convolution_congr _ .rfl hF]
  exact (coeFn_oseenConvolutionL _ ht _).symm

end Bilinear

/-! ### The Fujita–Kato theorem -/

section Existence

variable {p r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
  [ENNReal.HolderTriple r r p] [ENNReal.HolderTriple 2 r s] {ν T : ℝ}

/-- The singular bounds for the nonlinearity `-(u ⊗ v)` in the exact form of the hypotheses of the
abstract existence theorems. -/
private theorem exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν →
      (∀ t, 0 < t → ∀ u v, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t)
          ((-tensorW1pL s hr hexp) u v)‖ ≤ (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
            t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDerivL _ u‖ * ‖v‖)) ∧
      (∀ t, 0 < t → ∀ u v, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t)
          ((-tensorW1pL s hr hexp) u v)‖ ≤ (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
            t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖u‖ * ‖weakFDerivL _ v‖)) ∧
      ∀ t, 0 < t → ∀ u v, ‖weakFDerivL _ (oseenConvolutionW1pL (E := E) hs
          (ENNReal.HolderTriple.le 2 r s) (ν * t) ((-tensorW1pL s hr hexp) u v))‖ ≤
            (C * ν ^ (-(3 / 4) : ℝ)).toNNReal * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) *
              (‖weakFDerivL _ u‖ * ‖weakFDerivL _ v‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionW1pL_tensorW1pL_le E r s hE hr hexp hs
  refine ⟨C, hC, fun ν hν ↦ ⟨fun t ht u v ↦ ?_, fun t ht u v ↦ ?_, fun t ht u v ↦ ?_⟩⟩ <;>
  simp only [neg_apply, map_neg, norm_neg, weakFDerivL_apply]
  exacts [(hb hν t ht u v).1, (hb hν t ht u v).2.1, (hb hν t ht u v).2.2]

/-- The nonlinearity `-(u ⊗ u)` in `H¹` and in `Lʳ`. -/
private theorem sobolevEmbeddingTopL_oseenConvolutionW1pL_neg_tensorW1pL (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hs₂ : s ≤ 2) (t : ℝ)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    sobolevEmbeddingTopL hr hexp
        (oseenConvolutionW1pL (E := E) hs hs₂ t ((-tensorW1pL s hr hexp) u u)) =
      -oseenConvolutionL (ENNReal.HolderTriple.le r r p) t
        (tensorLpL p (sobolevEmbeddingTopL hr hexp u) (sobolevEmbeddingTopL hr hexp u)) := by
  rw [neg_apply, neg_apply, map_neg, map_neg,
    sobolevEmbeddingTopL_oseenConvolutionW1pL_tensorW1pL (p := p) hr hexp hs]

/-- For a path `u` in `L⁴(0, T; H¹)` the Duhamel integral of `e^{ν(t-τ)Δ} ℙ div (-(u ⊗ u))(τ)` in
`H¹` converges at almost every time `t ∈ (0, T)`. -/
private theorem ae_intervalIntegrable_oseenConvolutionW1pL (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hν : 0 < ν)
    {u : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : MemLp u (4 : ℝ≥0) (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntervalIntegrable (fun τ ↦ oseenConvolutionW1pL (E := E) hs
      (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ)) ((-tensorW1pL s hr hexp) (u τ) (u τ)))
      volume 0 t := by
  obtain ⟨C, -, hb⟩ := exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le hE hr hexp hs
  exact ae_intervalIntegrable_clm_apply_bilin (q := 4) (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (P₁ := weakFDerivL _) (P₂ := .id ℝ _) (by norm_num)
    (continuousOn_oseenConvolutionW1pL_mul_apply (q := 2) _ ENNReal.ofNat_ne_top ν)
    (fun t ht ↦ (hb hν).1 t ht.1) hu hu

/-- The image under the Sobolev embedding of the right-hand side of the integral equation in `H¹`,
whose free term represents the heat flow of `u₀`, is the right-hand side of the mild equation in
`Lʳ`, at every time `t > 0` at which the Duhamel integral in `H¹` converges. -/
private theorem coeFn_sobolevEmbeddingTopL_add_integral (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞)
    {u₀ : Lp E 2 (volume : Measure E)} {u U : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun τ ↦ oseenConvolutionW1pL (E := E) hs
      (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ)) ((-tensorW1pL s hr hexp) (u τ) (u τ)))
      volume 0 t) :
    ⇑(sobolevEmbeddingTopL hr hexp (U t + ∫ τ in 0..t, oseenConvolutionW1pL (E := E) hs
        (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ)) ((-tensorW1pL s hr hexp) (u τ) (u τ))))
      =ᵐ[volume]
      ⇑((heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) -
        ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t))
          t) := by
  have hD : sobolevEmbeddingTopL hr hexp (∫ τ in 0..t,
      oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ))
        ((-tensorW1pL s hr hexp) (u τ) (u τ))) =
      -oseenDuhamel (ENNReal.HolderTriple.le r r p) ν (fun t ↦ sobolevEmbeddingTopL hr hexp (u t))
        (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) t := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint, oseenDuhamel_def,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ _ ↦
      sobolevEmbeddingTopL_oseenConvolutionW1pL_neg_tensorW1pL hr hexp hs _ _ _
  have hheat : ⇑(sobolevEmbeddingTopL hr hexp (U t)) =ᵐ[volume]
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀ := by
    rw [← hU t ht, coeFn_topBaseL, ContinuousLinearMap.id_apply]
    exact coeFn_sobolevEmbeddingTopL hr hexp (U t)
  rw [map_add, hD, ← sub_eq_add_neg]
  exact (Lp.coeFn_sub _ _).trans (hheat.sub .rfl)

/-- A solution in `L⁴(0, T; H¹)` of the integral equation in `H¹`, whose free term represents the
heat flow of `u₀`, is a mild solution. -/
private theorem isNavierStokesMildSolutionAE_of_ae_eq_add_integral (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)} {u U : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hu : MemLp u (4 : ℝ≥0) (volume.restrict (Ioo 0 T)))
    (hu_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = U t + ∫ τ in 0..t,
      oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ))
        ((-tensorW1pL s hr hexp) (u τ) (u τ))) :
    IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) := by
  have hint := ae_intervalIntegrable_oseenConvolutionW1pL hE hr hexp hs hν hu
  rw [isNavierStokesMildSolutionAE_iff]
  filter_upwards [hu_eq, hint, ae_restrict_mem measurableSet_Ioo] with t ht hintt htT
  rw [ht]
  exact coeFn_sobolevEmbeddingTopL_add_integral hr hexp hs hU htT.1 hintt

/-- Conversely, a mild solution in `L⁴(0, T; H¹)` solves the integral equation in `H¹`, with the
free term `U` representing the heat flow of `u₀`. -/
private theorem ae_eq_add_integral_of_isNavierStokesMildSolutionAE (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)} {u U : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hu : MemLp u (4 : ℝ≥0) (volume.restrict (Ioo 0 T)))
    (hmild : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = U t + ∫ τ in 0..t,
      oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ))
        ((-tensorW1pL s hr hexp) (u τ) (u τ)) := by
  have hint := ae_intervalIntegrable_oseenConvolutionW1pL hE hr hexp hs hν hu
  rw [isNavierStokesMildSolutionAE_iff] at hmild
  filter_upwards [hmild, hint, ae_restrict_mem measurableSet_Ioo] with t ht hintt htT
  exact sobolevEmbeddingTopL_injective hr hexp (Lp.ext (ht.trans
    (coeFn_sobolevEmbeddingTopL_add_integral hr hexp hs hU htT.1 hintt).symm))

end Existence

variable {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] {ν T : ℝ}

/-! ### The exponents in dimension three -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ r)] in
/-- **The Sobolev conjugate of `2` in dimension three** is `6`: if `1/r + 1/3 = 1/2` with `r < ∞`,
then `r = 6`. -/
theorem eq_six_of_finrank_eq_three (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) : r = 6 := by
  have h := ENNReal.toReal_inv_add_inv_eq_inv two_ne_zero hexp
  rw [hE, ENNReal.toReal_ofNat] at h
  have h6 : r.toReal = 6 := by
    have h' : r.toReal⁻¹ = 6⁻¹ := by norm_num at h ⊢; linarith
    exact inv_injective h'
  rw [← ENNReal.ofReal_toReal hr, h6, ENNReal.ofReal_ofNat]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ r)] in
/-- In dimension three the Sobolev conjugate `r = 6` of `2` exceeds the dimension. -/
theorem finrank_lt_of_finrank_eq_three (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) : (finrank ℝ E : ℝ≥0∞) < r := by
  rw [eq_six_of_finrank_eq_three hE hr hexp, hE]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Dimension three lies in the range `2 ≤ d ≤ 4` of the Prodi–Serrin results. -/
theorem finrank_mem_Icc_of_finrank_eq_three (hE : finrank ℝ E = 3) : finrank ℝ E ∈ Icc 2 4 := by
  rw [hE]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ r)] in
/-- **The Fujita–Kato class is a Prodi–Serrin class.** In dimension three the Sobolev conjugate
`r = 6` of `2` and the time exponent `4` satisfy `2/4 + d/r = 1`, that is `2/4 + 3/6 = 1`. -/
theorem two_div_four_add_finrank_div_eq_one (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    2 / ((4 : ℝ≥0) : ℝ) + finrank ℝ E / r.toReal = 1 := by
  rw [eq_six_of_finrank_eq_three hE hr hexp, hE]
  norm_num

/-- **Fujita–Kato solutions lie in the Prodi–Serrin class `(q, r) = (4, 6)`.** The image in `Lʳ` of
a path `u ∈ L⁴(H¹)` under the Sobolev embedding lies in `L⁴(Lʳ)`, with the time exponent written as
the `ℝ≥0` exponent `4` of the Prodi–Serrin results. In dimension three `r = 6`
(`TauCeti.eq_six_of_finrank_eq_three`), and `2/4 + 3/6 = 1`
(`TauCeti.two_div_four_add_finrank_div_eq_one`). -/
theorem WeakDerivStep.memLp_four_sobolevEmbeddingTopL {hr : r ≠ ∞}
    {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {μ : Measure ℝ} {u : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : MemLp u 4 μ) :
    MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞) μ := by
  rw [ENNReal.coe_ofNat]
  exact (sobolevEmbeddingTopL hr hexp).comp_memLp' hu

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The exponent `s` with `1/s = 1/2 + 1/r`, which is `3/2` in dimension three, is finite and at
least `1`. -/
private theorem exists_holderTriple_two (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ s, 1 ≤ s ∧ s ≠ ∞ ∧ ENNReal.HolderTriple 2 r s := by
  refine ⟨(2⁻¹ + r⁻¹)⁻¹, ENNReal.one_le_inv.2 ?_, by simp, ENNReal.HolderTriple.of 2 r⟩
  have hr : r⁻¹ ≤ 2⁻¹ := hexp ▸ le_self_add
  exact (add_le_add_right hr _).trans_eq ENNReal.inv_two_add_inv_two

/-- **The Fujita–Kato theorem: uniqueness.** Let `E` have dimension three, so that `r = 6` and
`p = 3`, and let `ν > 0`. Two paths in `L⁴(0, T; H¹)` that are mild solutions on `(0, T)` with the
same initial datum agree at almost every time. This follows from uniqueness in the Prodi–Serrin
class `L⁴(0, T; L⁶)`. -/
theorem IsNavierStokesMildSolutionAE.ae_eq_of_memLp_four {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    {hp₀ : p₀ ≠ ∞} {u₀ : Lp E p₀ (volume : Measure E)} {hr : r ≠ ∞}
    {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {u v : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hv : IsNavierStokesMildSolutionAE p hp₀ ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (v t)))
    (hE : finrank ℝ E = 3) (hν : 0 < ν) (hu' : MemLp u 4 (volume.restrict (Ioo 0 T)))
    (hv' : MemLp v 4 (volume.restrict (Ioo 0 T))) :
    u =ᵐ[volume.restrict (Ioo 0 T)] v := by
  exact (hu.ae_eq hv (q := 4) (by norm_num) (two_div_four_add_finrank_div_eq_one hE hr hexp) hν
    (memLp_four_sobolevEmbeddingTopL hu') (memLp_four_sobolevEmbeddingTopL hv')).mono fun t ht ↦
    sobolevEmbeddingTopL_injective hr hexp ht

/-- **Mild solutions in `H¹` with solenoidal initial data take values in `H¹_σ`** at almost every
time. -/
theorem IsNavierStokesMildSolutionAE.ae_mem_solenoidalW1pSubmodule {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]
    {hp₀ : p₀ ≠ ∞} {u₀ : Lp E p₀ (volume : Measure E)} {hr : r ≠ ∞}
    {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {u : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu₀ : u₀ ∈ solenoidalLp E p₀ volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t ∈ solenoidalW1pSubmodule E 2 volume := by
  filter_upwards [hu.ae_mem_solenoidalLp hu₀] with t ht
  exact mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.2 <| (mem_solenoidalLp_iff.1 ht).congr_ae
    (ae_restrict_of_ae (coeFn_sobolevEmbeddingTopL hr hexp (u t)))

/-! ### Existence and Lipschitz dependence on the initial datum

Existence for small data and local existence are proved together with the Lipschitz estimates, from
one smallness condition on the gradient of the heat flow of the datum. -/

section Lipschitz

variable {s : ℝ≥0∞} [Fact (1 ≤ s)] [ENNReal.HolderTriple 2 r s] {C : ℝ≥0}

/-- Existence of a mild solution in `L⁴(0, T; H¹)` when the heat flow `U` of the datum has a small
gradient for the bilinear estimate with constant `C`. Its gradient is at most twice that of `U`. -/
private theorem exists_memLp_isNavierStokesMildSolutionAE_and_eLpNorm_weakFDeriv_le_of_lt_one
    (hE : finrank ℝ E = 3) (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞)
    (hν : 0 < ν)
    (hBl : ∀ t, 0 < t → ∀ x y, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s)
      (ν * t) ((-tensorW1pL s hr hexp) x y)‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDerivL _ x‖ * ‖y‖))
    (hBr : ∀ t, 0 < t → ∀ x y, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s)
      (ν * t) ((-tensorW1pL s hr hexp) x y)‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖x‖ * ‖weakFDerivL _ y‖))
    (hBD : ∀ t, 0 < t → ∀ x y, ‖weakFDerivL _ (oseenConvolutionW1pL (E := E) hs
      (ENNReal.HolderTriple.le 2 r s) (ν * t) ((-tensorW1pL s hr hexp) x y))‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDerivL _ x‖ * ‖weakFDerivL _ y‖))
    {u₀ : Lp E 2 (volume : Measure E)} {U : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hUm : MemLp U 4 (volume.restrict (Ioo 0 T)))
    (hsmall : 4 * duhamelConst 4 * C *
      eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) < 1) :
    ∃ u : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
      IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
        (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
      eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) ≤
        2 * eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨u, hu, hud, -, hu'⟩ := exists_memLp_eq_add_integral_clm_apply_bilin (q := 4)
    (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (D := weakFDerivL _) (by norm_num)
    (continuousOn_oseenConvolutionW1pL_mul_apply (q := 2) _ ENNReal.ofNat_ne_top ν)
    hBl hBr hBD (by simpa using hUm)
    (by simpa only [weakFDerivL_apply, ENNReal.coe_ofNat] using hsmall)
  simp only [weakFDerivL_apply, ENNReal.coe_ofNat] at hud
  exact ⟨u, by simpa using hu,
    isNavierStokesMildSolutionAE_of_ae_eq_add_integral hE hr hexp hs hν hU hu hu', hud⟩

/-- Two mild solutions in `L⁴(0, T; H¹)`, whose data have heat flows with small gradients for the
bilinear estimate with constant `C`, differ by at most twice the heat flow of the difference of the
data. -/
private theorem eLpNorm_sub_le_of_mul_eLpNorm_le_inv_two (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hs : s ≠ ∞) (hν : 0 < ν)
    (hBl : ∀ t, 0 < t → ∀ x y, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s)
      (ν * t) ((-tensorW1pL s hr hexp) x y)‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDerivL _ x‖ * ‖y‖))
    (hBr : ∀ t, 0 < t → ∀ x y, ‖oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s)
      (ν * t) ((-tensorW1pL s hr hexp) x y)‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖x‖ * ‖weakFDerivL _ y‖))
    (hBD : ∀ t, 0 < t → ∀ x y, ‖weakFDerivL _ (oseenConvolutionW1pL (E := E) hs
      (ENNReal.HolderTriple.le 2 r s) (ν * t) ((-tensorW1pL s hr hexp) x y))‖ ≤
        C * t ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖weakFDerivL _ x‖ * ‖weakFDerivL _ y‖))
    {u₀ v₀ : Lp E 2 (volume : Measure E)} {U V u v : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hU : ∀ t, 0 < t → topBaseL _ (U t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀)
    (hV : ∀ t, 0 < t → topBaseL _ (V t) =
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) v₀)
    (hUm : MemLp U 4 (volume.restrict (Ioo 0 T))) (hVm : MemLp V 4 (volume.restrict (Ioo 0 T)))
    (hUs : 4 * duhamelConst 4 * C *
      eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤ 2⁻¹)
    (hVs : 4 * duhamelConst 4 * C *
      eLpNorm (fun t ↦ weakFDeriv _ (V t)) 4 (volume.restrict (Ioo 0 T)) ≤ 2⁻¹)
    (hu : MemLp u 4 (volume.restrict (Ioo 0 T))) (hv : MemLp v 4 (volume.restrict (Ioo 0 T)))
    (hmu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hmv : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T v₀
      (fun t ↦ sobolevEmbeddingTopL hr hexp (v t))) :
    eLpNorm (fun t ↦ weakFDeriv _ (u t - v t)) 4 (volume.restrict (Ioo 0 T)) ≤
        2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
          ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) ∧
      eLpNorm (fun t ↦ u t - v t) 4 (volume.restrict (Ioo 0 T)) ≤
        2 * (ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖u₀ - v₀‖ₑ +
          ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) := by
  have hu' : MemLp u (4 : ℝ≥0) (volume.restrict (Ioo 0 T)) := by simpa using hu
  have hv' : MemLp v (4 : ℝ≥0) (volume.restrict (Ioo 0 T)) := by simpa using hv
  obtain ⟨h₁, h₂⟩ := eLpNorm_sub_le_of_ae_eq_add_integral_clm_apply_bilin (q := 4)
    (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (D := weakFDerivL _) (by norm_num)
    (continuousOn_oseenConvolutionW1pL_mul_apply (q := 2) _ ENNReal.ofNat_ne_top ν)
    hBl hBr hBD (ρ := 2⁻¹) (by norm_num) (by simpa using hUm) (by simpa using hVm)
    (by simpa only [weakFDerivL_apply, ENNReal.coe_ofNat] using hUs)
    (by simpa only [weakFDerivL_apply, ENNReal.coe_ofNat] using hVs) hu' hv'
    (ae_eq_add_integral_of_isNavierStokesMildSolutionAE hE hr hexp hs hν hU hu' hmu)
    (ae_eq_add_integral_of_isNavierStokesMildSolutionAE hE hr hexp hs hν hV hv' hmv)
  rw [ENNReal.one_sub_inv_two, inv_inv] at h₁ h₂
  simp only [weakFDerivL_apply, ENNReal.coe_ofNat] at h₁ h₂
  have hUV := topBaseL_sub_eq_realOperator_heatSemigroup hU hV
  refine ⟨h₁.trans (mul_le_mul_right ?_ _), h₂.trans (mul_le_mul_right
    (eLpNorm_le_of_topBaseL_eq_realOperator_heatSemigroup hν hUV T) _)⟩
  simpa only [map_sub] using eLpNorm_weakFDeriv_le_of_topBaseL_eq_realOperator_heatSemigroup hν
    hUV T

end Lipschitz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The powers of `ν` in the bilinear estimate and in the smallness threshold cancel, and the
constant `(8 K C + 1)⁻¹` makes the threshold small. -/
private theorem four_mul_mul_le_inv_two {ν K C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    4 * K * (C * ν ^ (-(3 / 4) : ℝ)) * ((8 * K * C + 1)⁻¹ * ν ^ (3 / 4 : ℝ)) ≤ 2⁻¹ := by
  have hpow : ν ^ (-(3 / 4) : ℝ) * ν ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hν]
    norm_num
  calc _ = 4 * K * C * (8 * K * C + 1)⁻¹ * (ν ^ (-(3 / 4) : ℝ) * ν ^ (3 / 4 : ℝ)) := by ring
    _ ≤ 2⁻¹ := by
        rw [hpow, mul_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith [mul_nonneg hK hC]

variable (E p r) in
/-- The common core of the existence and Lipschitz estimates for Fujita–Kato solutions. There is
`c > 0` such that for every `ν > 0` and every `T`, whenever the gradient of the heat flow `U` of a
datum `u₀` has norm at most `c ν^(3/4)` in `L⁴(0, T; L²)`, there is a mild solution in
`L⁴(0, T; H¹)` with datum `u₀` whose gradient is at most twice that of `U`; and any two mild
solutions in `L⁴(0, T; H¹)`, for data `u₀` and `v₀` whose heat flows are small in this sense,
differ by at most twice the heat flow of `u₀ - v₀`. -/
private theorem exists_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le
    (hE : finrank ℝ E = 3) (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν T : ℝ⦄, 0 < ν →
      (∀ ⦃u₀ : Lp E 2 (volume : Measure E)⦄ ⦃U : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))⦄,
        (∀ t, 0 < t → topBaseL _ (U t) =
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) →
        MemLp U 4 (volume.restrict (Ioo 0 T)) →
        eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ)) →
        ∃ u : ℝ → WeakDerivStep volume ⊤ 2
            (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
          MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
          IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
            (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
          eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) ≤
            2 * eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T))) ∧
      ∀ ⦃u₀ v₀ : Lp E 2 (volume : Measure E)⦄ ⦃U V u v : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))⦄,
        (∀ t, 0 < t → topBaseL _ (U t) =
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) →
        (∀ t, 0 < t → topBaseL _ (V t) =
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) v₀) →
        MemLp U 4 (volume.restrict (Ioo 0 T)) → MemLp V 4 (volume.restrict (Ioo 0 T)) →
        eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ)) →
        eLpNorm (fun t ↦ weakFDeriv _ (V t)) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ)) →
        MemLp u 4 (volume.restrict (Ioo 0 T)) → MemLp v 4 (volume.restrict (Ioo 0 T)) →
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) →
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T v₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (v t)) →
        eLpNorm (fun t ↦ weakFDeriv _ (u t - v t)) 4 (volume.restrict (Ioo 0 T)) ≤
            2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
              ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) ∧
          eLpNorm (fun t ↦ u t - v t) 4 (volume.restrict (Ioo 0 T)) ≤
            2 * (ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖u₀ - v₀‖ₑ +
              ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
                ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) := by
  obtain ⟨s, hs₁, hs, hs₂⟩ := exists_holderTriple_two (E := E) hexp
  have : Fact (1 ≤ s) := ⟨hs₁⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le hE hr hexp hs
  refine ⟨(8 * duhamelConst 4 * C + 1)⁻¹, by positivity, fun ν T hν ↦ ?_⟩
  -- Below the threshold the quadratic term is a contraction with constant `1 / 2`.
  have hkey {e : ℝ≥0∞} (he : e ≤ ENNReal.ofReal ((8 * duhamelConst 4 * C + 1)⁻¹ *
      ν ^ (3 / 4 : ℝ))) : 4 * duhamelConst 4 * (C * ν ^ (-(3 / 4) : ℝ)).toNNReal * e ≤ 2⁻¹ := by
    refine (mul_le_mul_right he _).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofNNReal_toNNReal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (four_mul_mul_le_inv_two hν hC NNReal.zero_le_coe)).trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ⟨fun u₀ U hU hUm hUs ↦
    exists_memLp_isNavierStokesMildSolutionAE_and_eLpNorm_weakFDeriv_le_of_lt_one hE hr hexp hs
      hν (hb hν).1 (hb hν).2.1 (hb hν).2.2 hU hUm ((hkey hUs).trans_lt (by norm_num)),
    fun u₀ v₀ U V u v hU hV hUm hVm hUs hVs hu hv hmu hmv ↦
      eLpNorm_sub_le_of_mul_eLpNorm_le_inv_two hE hr hexp hs hν (hb hν).1 (hb hν).2.1 (hb hν).2.2
        hU hV hUm hVm (hkey hUs) (hkey hVs) hu hv hmu hmv⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The linear estimate `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}` for `|u₀|_{\dot H^{1/2}} ≤ c 4^(1/4) ν` is
at most `c ν^(3/4)`. -/
private theorem ofReal_rpow_mul_le_of_le {ν c : ℝ} (hν : 0 < ν) {e : ℝ≥0∞}
    (he : e ≤ ENNReal.ofReal (c * 4 ^ (1 / 4 : ℝ) * ν)) :
    ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * e ≤ ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ)) := by
  have h4 : (4 : ℝ) ^ (-(1 / 4) : ℝ) * 4 ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have heq : (4 * ν) ^ (-(1 / 4) : ℝ) * (c * 4 ^ (1 / 4 : ℝ) * ν) = c * ν ^ (3 / 4 : ℝ) := by
    calc _ = c * ((4 : ℝ) ^ (-(1 / 4) : ℝ) * 4 ^ (1 / 4 : ℝ)) * (ν ^ (-(1 / 4) : ℝ) * ν) := by
          rw [Real.mul_rpow (by norm_num) hν.le]
          ring
      _ = c * ν ^ (3 / 4 : ℝ) := by
          rw [h4, ← Real.rpow_add_one hν.ne']
          norm_num
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), heq]

variable (E p r) in
/-- **Lipschitz dependence of Fujita–Kato solutions on small data.** Let `E` have dimension three,
so that `r = 6` and `p = 3`. There is a constant `c > 0`, independent of `ν`, `T` and the data, with
the following property. Let `ν > 0`, and let `u` and `v` be paths in `L⁴(0, T; H¹)` that are mild
solutions with data `u₀, v₀ ∈ L²` whose `\dot H^{1/2}` seminorms are at most `c ν`. Then
`‖∇(u - v)‖_{L⁴(0, T; L²)} ≤ 2 (4ν)^(-1/4) |u₀ - v₀|_{\dot H^{1/2}}`, a bound that does not depend
on `T`, and
`‖u - v‖_{L⁴(0, T; H¹)} ≤ 2 (T^(1/4) ‖u₀ - v₀‖₂ + (4ν)^(-1/4) |u₀ - v₀|_{\dot H^{1/2}})`.
Solutions with such data exist on `(0, T)` for every `T` by
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_le`. -/
theorem exists_eLpNorm_sub_le_of_isNavierStokesMildSolutionAE_of_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν T : ℝ⦄, 0 < ν → ∀ ⦃u₀ v₀ : Lp E 2 (volume : Measure E)⦄
      ⦃u v : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))⦄,
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
        (1 / 2) ≤ ENNReal.ofReal (c * ν) →
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v₀)
        (1 / 2) ≤ ENNReal.ofReal (c * ν) →
      MemLp u 4 (volume.restrict (Ioo 0 T)) → MemLp v 4 (volume.restrict (Ioo 0 T)) →
      IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
        (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) →
      IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T v₀
        (fun t ↦ sobolevEmbeddingTopL hr hexp (v t)) →
      eLpNorm (fun t ↦ weakFDeriv _ (u t - v t)) 4 (volume.restrict (Ioo 0 T)) ≤
          2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) ∧
        eLpNorm (fun t ↦ u t - v t) 4 (volume.restrict (Ioo 0 T)) ≤
          2 * (ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖u₀ - v₀‖ₑ +
            ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
              ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u₀ - v₀)) (1 / 2)) := by
  obtain ⟨c, hc, h⟩ :=
    exists_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le E p r hE hr hexp
  refine ⟨c * 4 ^ (1 / 4 : ℝ), by positivity, fun ν T hν u₀ v₀ u v hu₀ hv₀ hu hv hmu hmv ↦ ?_⟩
  obtain ⟨U, hU, hU'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu₀)
  obtain ⟨V, hV, hV'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv₀)
  exact (h hν).2 hU hV (hU' T).1 (hV' T).1 ((hU' T).2.trans (ofReal_rpow_mul_le_of_le hν hu₀))
    ((hV' T).2.trans (ofReal_rpow_mul_le_of_le hν hv₀)) hu hv hmu hmv

variable (E p r) in
/-- **The Fujita–Kato theorem for small data.** Let `E` have dimension three, so that `r = 6` and
`p = 3`. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, such that for every `ν > 0`
and every vector field `u₀ ∈ L²` with `|u₀|_{\dot H^{1/2}} ≤ c ν` there is, for every `T`, a path
`u` in `L⁴(0, T; H¹)` that is a mild solution with initial datum `u₀`, and the norm of `∇u` in
`L⁴(0, T; L²)` is at most `2 (4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`. The `L²` norm of `u₀` need not be
small, and `u₀` need not be solenoidal. -/
theorem exists_memLp_four_isNavierStokesMildSolutionAE_of_le (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : Lp E 2 (volume : Measure E),
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
        (1 / 2) ≤ ENNReal.ofReal (c * ν) →
      ∀ T : ℝ, ∃ u : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) ≤
          2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2)) := by
  obtain ⟨c, hc, h⟩ :=
    exists_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le E p r hE hr hexp
  refine ⟨c * 4 ^ (1 / 4 : ℝ), by positivity, fun ν hν u₀ hu₀ T ↦ ?_⟩
  obtain ⟨U, hU, hU'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu₀)
  obtain ⟨u, hu, hmu, hud⟩ :=
    (h hν).1 hU (hU' T).1 ((hU' T).2.trans (ofReal_rpow_mul_le_of_le hν hu₀))
  exact ⟨u, hu, hmu, hud.trans (by gcongr; exact (hU' T).2)⟩

/-- **Local Lipschitz dependence of Fujita–Kato solutions on the datum.** Let `E` have dimension
three, so that `r = 6` and `p = 3`, and let `ν > 0`. For every vector field `u₀` in `H^{1/2}` there
are `T > 0` and `δ > 0` with the following two properties.

* Every datum `v₀ ∈ L²` with `|v₀ - u₀|_{\dot H^{1/2}} < δ` has a mild solution in `L⁴(0, T; H¹)`.
* If `v` and `w` are mild solutions in `L⁴(0, T; H¹)` with data `v₀` and `w₀` in this neighbourhood,
  then `‖∇(v - w)‖_{L⁴(0, T; L²)} ≤ 2 (4ν)^(-1/4) |v₀ - w₀|_{\dot H^{1/2}}` and
  `‖v - w‖_{L⁴(0, T; H¹)} ≤ 2 (T^(1/4) ‖v₀ - w₀‖₂ + (4ν)^(-1/4) |v₀ - w₀|_{\dot H^{1/2}})`.

Solutions in `L⁴(0, T; H¹)` are unique
(`TauCeti.IsNavierStokesMildSolutionAE.ae_eq_of_memLp_four`), so the solution map is defined on a
neighbourhood of `u₀` with a common time of existence, and it is Lipschitz there from
`L² ∩ \dot H^{1/2}` to `L⁴(0, T; H¹)`. -/
theorem exists_pos_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)}
    (hu₀ : TemperedDistribution.MemSobolev (1 / 2) 2 (Lp.toTemperedDistribution
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀))) :
    ∃ T > 0, ∃ δ : ℝ≥0∞, 0 < δ ∧
      (∀ v₀ : Lp E 2 (volume : Measure E), Lp.eHomogeneousSobolevNorm
          ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - u₀)) (1 / 2) < δ →
        ∃ v : ℝ → WeakDerivStep volume ⊤ 2
            (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
          MemLp v 4 (volume.restrict (Ioo 0 T)) ∧
          IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T v₀
            (fun t ↦ sobolevEmbeddingTopL hr hexp (v t))) ∧
      ∀ ⦃v₀ w₀ : Lp E 2 (volume : Measure E)⦄ ⦃v w : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))⦄,
        Lp.eHomogeneousSobolevNorm
          ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - u₀)) (1 / 2) < δ →
        Lp.eHomogeneousSobolevNorm
          ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (w₀ - u₀)) (1 / 2) < δ →
        MemLp v 4 (volume.restrict (Ioo 0 T)) → MemLp w 4 (volume.restrict (Ioo 0 T)) →
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T v₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (v t)) →
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T w₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (w t)) →
        eLpNorm (fun t ↦ weakFDeriv _ (v t - w t)) 4 (volume.restrict (Ioo 0 T)) ≤
            2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
              ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - w₀)) (1 / 2)) ∧
          eLpNorm (fun t ↦ v t - w t) 4 (volume.restrict (Ioo 0 T)) ≤
            2 * (ENNReal.ofReal T ^ (1 / 4 : ℝ) * ‖v₀ - w₀‖ₑ +
              ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
                ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - w₀)) (1 / 2)) := by
  obtain ⟨c, hc, h⟩ :=
    exists_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le E p r hE hr hexp
  have hfin := (Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev (by norm_num) _).2 hu₀
  obtain ⟨U, hU, hU'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν hfin
  set θ := ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ))
  have hθ : θ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- On a short interval `(0, T)` the gradient of the heat flow of `u₀` is at most `θ / 2`.
  have hDU : MemLp (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 1)) := by
    simpa only [Function.comp_def, weakFDerivL_apply] using (weakFDerivL _).comp_memLp' (hU' 1).1
  obtain ⟨δT, hδT, hsmallT⟩ := MemLp.exists_pos_eLpNorm_indicator_le_of_subset_Icc
    Measure.restrict_le_self hDU (by norm_num) (by norm_num) (ENNReal.half_pos hθ)
  have hsub : Ioo 0 (min 1 δT) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (min_le_left _ _)
  have hUT : eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 (min 1 δT))) ≤
      θ / 2 := by
    have hle := hsmallT (s := Ioo 0 (min 1 δT)) measurableSet_Ioo Ioo_subset_Icc_self
      ((sub_zero (min 1 δT)).trans_le (min_le_right _ _))
    rwa [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub] at hle
  -- Every datum within `δ = θ / (2 a)` of `u₀`, where `a = (4ν)^(-1/4)`, has a heat flow whose
  -- gradient is at most `θ` on `(0, T)`.
  set a := ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ))
  have hball (v₀ : Lp E 2 (volume : Measure E)) (hv₀ : Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (v₀ - u₀)) (1 / 2) < θ / 2 / a) :
      ∃ V : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        (∀ t, 0 < t → topBaseL _ (V t) =
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) v₀) ∧
        MemLp V 4 (volume.restrict (Ioo 0 (min 1 δT))) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (V t)) 4 (volume.restrict (Ioo 0 (min 1 δT))) ≤ θ := by
    have hv₀' : Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v₀) (1 / 2) ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hv₀.ne_top⟩) ?_
      rw [← add_sub_cancel u₀ v₀, map_add, add_sub_cancel_left]
      exact Lp.eHomogeneousSobolevNorm_add_le _ _ _
    obtain ⟨V, hV, hV'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν hv₀'
    refine ⟨V, hV, (hV' _).1, ?_⟩
    exact (eLpNorm_weakFDeriv_le_add_of_topBaseL_eq_realOperator_heatSemigroup hν hU hV _).trans
      ((add_le_add hUT (ENNReal.mul_le_of_le_div' hv₀.le)).trans_eq (ENNReal.add_halves θ))
  refine ⟨min 1 δT, lt_min one_pos hδT, θ / 2 / a,
    ENNReal.div_pos (ENNReal.half_pos hθ).ne' ENNReal.ofReal_ne_top, fun v₀ hv₀ ↦ ?_,
    fun v₀ w₀ v w hv₀ hw₀ hv hw hmv hmw ↦ ?_⟩
  · obtain ⟨V, hV, hVm, hVs⟩ := hball v₀ hv₀
    exact ((h hν).1 hV hVm hVs).imp fun _ hv ↦ ⟨hv.1, hv.2.1⟩
  · obtain ⟨V, hV, hVm, hVs⟩ := hball v₀ hv₀
    obtain ⟨W, hW, hWm, hWs⟩ := hball w₀ hw₀
    exact (h hν).2 hV hW hVm hWm hVs hWs hv hw hmv hmw

/-- **The Fujita–Kato theorem: local existence.** Let `E` have dimension three, so that `r = 6` and
`p = 3`, and let `ν > 0`. For every vector field `u₀` in `H^{1/2}` there are `T > 0` and a path `u`
in `L⁴(0, T; H¹)` that is a mild solution with initial datum `u₀`. Membership of a real field in
`H^{1/2}` is that of its complexification, and `u₀` need not be solenoidal. -/
theorem exists_memLp_four_isNavierStokesMildSolutionAE (hE : finrank ℝ E = 3) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)}
    (hu₀ : TemperedDistribution.MemSobolev (1 / 2) 2 (Lp.toTemperedDistribution
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀))) :
    ∃ T > 0, ∃ u : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
      IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
        (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) := by
  obtain ⟨T, hT, δ, hδ, hex, -⟩ :=
    exists_pos_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le (p := p) hE hr hexp hν hu₀
  exact ⟨T, hT, hex u₀ (by rwa [sub_self, map_zero, Lp.eHomogeneousSobolevNorm_zero_left])⟩

/-! ### Data in `H¹` -/

variable (E p r) in
/-- **The existence time of Fujita–Kato solutions for data in `H¹`.** Let `E` have dimension three,
so that `r = 6` and `p = 3`. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, with the
following property. Let `ν > 0` and let `u₀ ∈ L²` be a vector field. For every `T` with
`T |u₀|⁴_{\dot H^1} ≤ c ν³`, that is, for `T ≤ c ν³ / ‖∇u₀‖₂⁴`, there is a path `u` in
`L⁴(0, T; H¹)` that is a mild solution with initial datum `u₀`, and the norm of `∇u` in
`L⁴(0, T; L²)` is at most `2 T^(1/4) |u₀|_{\dot H^1}`. When `u₀` has a weak gradient in `L²`,
`|u₀|_{\dot H^1}` is the `L²` norm of that gradient
(`TauCeti.HasWeakFDerivOn.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm`). The
`L²` norm of `u₀` need not be small, and `u₀` need not be solenoidal. -/
theorem exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ (u₀ : Lp E 2 (volume : Measure E)) (T : ℝ),
      ENNReal.ofReal T * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 ^ 4 ≤
          ENNReal.ofReal (c * ν ^ 3) →
      ∃ u : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) ≤
          2 * (ENNReal.ofReal T ^ (1 / 4 : ℝ) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1) := by
  obtain ⟨c, hc, h⟩ :=
    exists_forall_isNavierStokesMildSolutionAE_and_eLpNorm_sub_le E p r hE hr hexp
  refine ⟨c ^ 4, by positivity, fun ν hν u₀ T hT ↦ ?_⟩
  obtain ⟨U, hU⟩ := exists_forall_topBaseL_eq_realOperator_heatSemigroup hν u₀
  -- The gradient of the heat flow is at most `T^(1/4) |u₀|_{\dot H^1} ≤ c ν^(3/4)`.
  have hUs := (eLpNorm_weakFDeriv_le_rpow_mul_of_topBaseL_eq_realOperator_heatSemigroup hν hU T)
  -- Taking fourth roots: `T |u₀|⁴ ≤ c⁴ ν³` gives `T^(1/4) |u₀| ≤ c ν^(3/4)`.
  have hroot : ENNReal.ofReal T ^ (1 / 4 : ℝ) * Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 ≤
        ENNReal.ofReal (c * ν ^ (3 / 4 : ℝ)) := by
    rw [← ENNReal.pow_le_pow_left_iff four_ne_zero, ← ENNReal.ofReal_pow (by positivity)]
    norm_num [mul_pow, ← ENNReal.rpow_mul_natCast, ← Real.rpow_mul_natCast hν.le, hT]
  have hsmall := hUs.trans hroot
  obtain ⟨u, hu, hmu, hud⟩ := (h hν).1 hU
    (memLp_four_of_eLpNorm_weakFDeriv_ne_top hU (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsmall))
    hsmall
  exact ⟨u, hu, hmu, hud.trans (by gcongr)⟩

variable (E p r) in
/-- **Global Fujita–Kato solutions for data in `H¹`.** Let `E` have dimension three, so that `r = 6`
and `p = 3`. There is a constant `c > 0`, independent of `ν`, `u₀` and `T`, such that for every
`ν > 0` and every vector field `u₀ ∈ L²` with `‖u₀‖₂ |u₀|_{\dot H^1} ≤ c ν²` there is, for every
`T`, a path `u` in `L⁴(0, T; H¹)` that is a mild solution with initial datum `u₀`, and the norm of
`∇u` in `L⁴(0, T; L²)` is at most `2 (4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`. The smallness condition is
scale-invariant, and it implies the condition `|u₀|_{\dot H^{1/2}} ≤ c' ν` of
`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_le` through the interpolation inequality
`|u₀|²_{\dot H^{1/2}} ≤ ‖u₀‖₂ |u₀|_{\dot H^1}`. -/
theorem exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le (hE : finrank ℝ E = 3)
    (hr : r ≠ ∞) (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ c, 0 < c ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : Lp E 2 (volume : Measure E),
      ‖u₀‖ₑ * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 ≤ ENNReal.ofReal (c * ν ^ 2) →
      ∀ T : ℝ, ∃ u : ℝ → WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
        MemLp u 4 (volume.restrict (Ioo 0 T)) ∧
        IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T u₀
          (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 4 (volume.restrict (Ioo 0 T)) ≤
          2 * (ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2)) := by
  obtain ⟨c, hc, h⟩ := exists_memLp_four_isNavierStokesMildSolutionAE_of_le E p r hE hr hexp
  refine ⟨c ^ 2, by positivity, fun ν hν u₀ hu₀ ↦ h hν u₀ ?_⟩
  -- `|u₀|²_{\dot H^{1/2}} ≤ ‖u₀‖₂ |u₀|_{\dot H^1} ≤ (c ν)²`.
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity)]
  refine (Lp.eHomogeneousSobolevNorm_half_sq_le _).trans ?_
  rw [LinearIsometry.eNorm_map]
  exact hu₀.trans_eq (by ring_nf)

end TauCeti
