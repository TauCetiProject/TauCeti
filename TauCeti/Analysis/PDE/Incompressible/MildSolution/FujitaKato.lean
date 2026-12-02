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
public import TauCeti.Analysis.Sobolev.Homogeneous
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.MildSolution.Solenoidal
import TauCeti.Analysis.Sobolev.GraphStep.Homogeneous
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# The Fujita–Kato theorem

Let `E` be a real inner product space of dimension three. The seminorm of `\dot H^{1/2}` is
invariant under the scaling of the Navier–Stokes equations. This file constructs mild solutions in
`L⁴(0, T; H¹)` with initial data in `H^{1/2}`. They exist locally in time, and they exist on
`(0, T)` for every `T` when `|u₀|_{\dot H^{1/2}} ≤ c ν`. They are unique in `L⁴(0, T; H¹)`.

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
The fixed-point argument is in `TauCeti.Analysis.ODE.WeaklySingular.Lp`.

## Main results

* `TauCeti.exists_eLpNorm_weakFDeriv_integral_oseenConvolutionW1pL_le`: the bilinear estimate in
  `L⁴(0, T; \dot H^1)`, with the constant `C ν^(-3/4)`.
* `TauCeti.exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup`: the linear estimate, with the
  constant `(4ν)^(-1/4)`.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE`: local existence.
* `TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_le`: existence on `(0, T)` for every
  `T` for small data.
* `TauCeti.IsNavierStokesMildSolutionAE.ae_eq_of_memLp_four`: uniqueness.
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

/-- The bounds for the product of two `H¹` functions along a bilinear map of norm at most one. The
spaces are variables because instance search does not find the norm on the bilinear maps
`E × E → (E →L[ℝ] E)`. -/
private theorem norm_holderW1pL_le {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] [ENNReal.HolderTriple 2 r s]
    (B : X →L[ℝ] X →L[ℝ] V) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (hr : r ≠ ∞)
    (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u v : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp X 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖prev _ (B.holderW1pL (r := s) hr hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) 2 * (‖prev _ u‖ * ‖weakFDeriv _ v‖) ∧
      ‖prev _ (B.holderW1pL (r := s) hr hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) 2 * (‖weakFDeriv _ u‖ * ‖prev _ v‖) ∧
      ‖weakFDeriv _ (B.holderW1pL (r := s) hr hexp u v)‖ ≤
        2 * sobolevConst (finrank ℝ E) 2 * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) := by
  have hB₁ : ‖B‖ ≤ 1 :=
    B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using hB x y
  have hK : ‖B‖ * sobolevConst (finrank ℝ E) (2 : ℝ≥0∞).toReal ≤ sobolevConst (finrank ℝ E) 2 := by
    rw [ENNReal.toReal_ofNat]
    exact mul_le_of_le_one_left NNReal.zero_le_coe hB₁
  refine ⟨(B.norm_prev_holderW1pL_le_left hr hexp u v).trans ?_,
    (B.norm_prev_holderW1pL_le_right hr hexp u v).trans ?_,
    (B.norm_weakFDeriv_holderW1pL_le hr hexp u v).trans ?_⟩
  all_goals gcongr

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
  norm_holderW1pL_le (V := E →L[ℝ] E) _ (fun x y ↦ (norm_rankOne x y).le) hr hexp u v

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
  have hr := toReal_inv_add_inv_eq_inv two_ne_zero hexp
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

omit [Fact (1 ≤ r)] [ENNReal.HolderTriple 2 r s] in
/-- For `ν > 0` the operator `e^{νtΔ} ℙ div` from `W^{1,s}` to `H¹` is strongly continuous in
`t > 0`. -/
private theorem continuousOn_oseenConvolutionW1pL_mul_apply (hs : s ≠ ∞) (hs₂ : s ≤ 2) (hν : 0 < ν)
    (F : WeakDerivStep volume ⊤ s (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) s ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ContinuousOn (fun t ↦ oseenConvolutionW1pL (E := E) hs hs₂ (ν * t) F) (Ioi 0) :=
  (continuousOn_oseenConvolutionW1pL_apply hs hs₂ ENNReal.ofNat_ne_top F).comp
    (f := (ν * ·)) (by fun_prop) fun _ ht ↦ mul_pos hν ht

variable (E r s) in
/-- **The bilinear estimate of the Fujita–Kato theorem.** -/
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
    (continuousOn_oseenConvolutionW1pL_mul_apply hs _ hν) (weakFDerivL _)
    (fun t ht x y ↦ by simpa only [weakFDerivL_apply] using (hb hν t ht x y).2.2) hu hv
  rw [mul_assoc, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
  simpa only [weakFDerivL_apply, ENNReal.coe_ofNat, ENNReal.ofReal] using h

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

/-! ### The linear estimate -/

section Linear

/-- The heat flow of an `L²` function has a finite `\dot H^1` seminorm at positive times. -/
private theorem eHomogeneousSobolevNorm_heatSemigroup_one_ne_top {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {t : ℝ≥0} (ht : 0 < t)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) 1 ≠ ∞ := by
  intro htop
  -- The seminorm does not increase in time, so it would be infinite on `(0, t)`. This contradicts
  -- the energy inequality.
  have hinf (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) t) : Lp.eHomogeneousSobolevNorm
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (1 * τ).toNNReal f) (0 + 1) ^ 2 = ∞ := by
    have hle : (1 * τ).toNNReal ≤ t := by
      rw [one_mul]
      exact Real.toNNReal_le_iff_le_coe.2 hτ.2.le
    have h := eHomogeneousSobolevNorm_heatSemigroup_le 1 (t - (1 * τ).toNNReal)
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (1 * τ).toNNReal f)
    have hadd := (heatSemigroup (E := E) (F := F) (p := 2)
      ENNReal.ofNat_ne_top).toStronglyContinuousSemigroup.map_add_apply (t - (1 * τ).toNNReal)
        (1 * τ).toNNReal f
    simp only [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      tsub_add_cancel_of_le hle] at hadd
    rw [← hadd, htop, top_le_iff] at h
    rw [zero_add, h, ENNReal.top_pow two_ne_zero]
  have hle := (lintegral_mono_set (μ := volume) 
    (show Ioo (0 : ℝ) t ⊆ Ioi 0 from fun _ hτ ↦ hτ.1)).trans
    (lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_le one_pos le_rfl f)
  rw [setLIntegral_congr_fun measurableSet_Ioo hinf, setLIntegral_const,
    Lp.eHomogeneousSobolevNorm_zero] at hle
  refine hle.not_gt ?_
  rw [Real.volume_Ioo, sub_zero, ENNReal.top_mul (by simpa using ht.ne')]
  finiteness

/-- Complexification commutes with the heat flow. -/
private theorem compLpₗᵢ_realOperator_heatSemigroup {t : ℝ} (ht : 0 < t)
    (f : Lp E 2 (volume : Measure E)) :
    (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator t f) =
      heatSemigroup (p := 2) ENNReal.ofNat_ne_top t.toNNReal
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume f) := by
  have h := compLpL_convolutionLp (μ := (volume : Measure E)) (p := 2) ENNReal.ofNat_ne_top
    (heatKernel t.toNNReal) (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap f
  simp only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] at h
  have ht' := (Real.toNNReal_pos.2 ht).ne'
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, heatSemigroup_apply _ ht',
    heatSemigroup_apply _ ht']
  exact h

/-- At a positive time the heat flow of `u₀` is the field of an element of `H¹`, whose weak
derivative is bounded by the `\dot H^1` seminorm. -/
private theorem exists_topBaseL_eq_realOperator_heatSemigroup {t : ℝ} (ht : 0 < t)
    (u₀ : Lp E 2 (volume : Measure E)) :
    ∃ w : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      topBaseL _ w = (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator t u₀ ∧
        ‖weakFDeriv _ w‖ₑ ≤ Lp.eHomogeneousSobolevNorm
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t.toNNReal
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)) 1 := by
  have hfin := eHomogeneousSobolevNorm_heatSemigroup_one_ne_top (Real.toNNReal_pos.2 ht)
    ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
  rw [← compLpₗᵢ_realOperator_heatSemigroup ht] at hfin ⊢
  exact exists_topBaseL_eq_and_enorm_weakFDeriv_le hfin

/-- **The linear estimate of the Fujita–Kato theorem in `H¹`.** Let `ν > 0`, and let `u₀ ∈ L²` be a
vector field for which `|u₀|_{\dot H^{1/2}}` is finite. Then the heat flow `e^{νtΔ} u₀` is given at
every time `t > 0` by a path `U` in `H¹`. This path belongs to `L⁴(0, T; H¹)` for every `T`, and the
norm of `∇U` in `L⁴(0, T; L²)` is at most `(4ν)^(-1/4) |u₀|_{\dot H^{1/2}}`, which does not depend
on `T`. This holds in every dimension. -/
theorem exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup {ν : ℝ} (hν : 0 < ν)
    {u₀ : Lp E 2 (volume : Measure E)}
    (hu₀ : Lp.eHomogeneousSobolevNorm
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) ≠ ∞) :
    ∃ U : ℝ → WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))),
      (∀ t, 0 < t → topBaseL _ (U t) =
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀) ∧
      ∀ T, MemLp U 4 (volume.restrict (Ioo 0 T)) ∧
        eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) (1 / 2) := by
  set g := (WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀
  have hex (t : ℝ) := fun ht : 0 < t ↦
    exists_topBaseL_eq_realOperator_heatSemigroup (mul_pos hν ht) u₀
  choose! U hU using hex
  refine ⟨U, fun t ht ↦ (hU t ht).1, fun T ↦ ?_⟩
  have hmem : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 < t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ht.1
  have hUm : AEStronglyMeasurable U (volume.restrict (Ioo 0 T)) :=
    (aestronglyMeasurable_topBaseL_comp_iff (p := 2) ENNReal.ofNat_ne_top).1 <|
      ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top)
        |>.continuous_realOperator_apply u₀).comp (by fun_prop : Continuous (ν * ·))
        |>.aestronglyMeasurable.congr (hmem.mono fun t ht ↦ (hU t ht).1.symm)
  have hDm : AEStronglyMeasurable (fun t ↦ weakFDeriv _ (U t)) (volume.restrict (Ioo 0 T)) := by
    simpa only [weakFDerivL_apply] using (weakFDerivL _).continuous.comp_aestronglyMeasurable hUm
  have hD : eLpNorm (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal ((4 * ν) ^ (-(1 / 4) : ℝ)) * Lp.eHomogeneousSobolevNorm g (1 / 2) := by
    rw [← ENNReal.pow_le_pow_left_iff four_ne_zero, mul_pow,
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 4) four_ne_zero hDm
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at hpow
    rw [hpow]
    refine (lintegral_mono_ae (hmem.mono fun t ht ↦ pow_le_pow_left' (hU t ht).2 4)).trans ?_
    refine (lintegral_mono_set (show Ioo 0 T ⊆ Ioi 0 from fun _ ht ↦ ht.1)).trans ?_
    have h := lintegral_eHomogeneousSobolevNorm_heatSemigroup_pow_four_le hν
      (by norm_num : (0 : ℝ) ≤ 1 / 2) g
    norm_num [Real.rpow_neg_one] at h ⊢
    exact h
  have hD' : MemLp (fun t ↦ weakFDeriv _ (U t)) 4 (volume.restrict (Ioo 0 T)) :=
    memLp_iff.2 (hD.trans_lt (by finiteness))
  refine ⟨((memLp_const ‖u₀‖).add hD'.norm).mono hUm ?_, hD⟩
  filter_upwards [hmem] with t ht
  have hp : ‖prev _ (U t)‖ ≤ ‖u₀‖ := by
    have hnorm := norm_topBaseL _ (U t)
    rw [ContinuousLinearMap.id_apply, (hU t ht).1] at hnorm
    rw [← hnorm]
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _
      ((heatSemigroup (E := E) (F := E) (p := 2) ENNReal.ofNat_ne_top).contracting_real (ν * t)) u₀
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  exact (norm_le_norm_prev_add_norm_weakFDeriv _ (U t)).trans (add_le_add_left hp _)

end Linear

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
  obtain ⟨C, -, hb⟩ := exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le hE hr hexp hs
  have hint := ae_intervalIntegrable_clm_apply_bilin (q := 4) (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (P₁ := weakFDerivL _) (P₂ := .id ℝ _) (by norm_num)
    (continuousOn_oseenConvolutionW1pL_mul_apply hs _ hν) (hb hν).1 hu hu
  rw [isNavierStokesMildSolutionAE_iff]
  filter_upwards [hu_eq, hint, ae_restrict_mem measurableSet_Ioo] with t ht hintt htT
  have hD : sobolevEmbeddingTopL hr hexp (∫ τ in 0..t,
      oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * (t - τ))
        ((-tensorW1pL s hr hexp) (u τ) (u τ))) =
      -oseenDuhamel (ENNReal.HolderTriple.le r r p) ν (fun t ↦ sobolevEmbeddingTopL hr hexp (u t))
        (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) t := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hintt, oseenDuhamel_def,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ _ ↦
      sobolevEmbeddingTopL_oseenConvolutionW1pL_neg_tensorW1pL hr hexp hs _ _ _
  have hheat : ⇑(sobolevEmbeddingTopL hr hexp (U t)) =ᵐ[volume]
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top).realOperator (ν * t) u₀ := by
    rw [← hU t htT.1, coeFn_topBaseL, ContinuousLinearMap.id_apply]
    exact coeFn_sobolevEmbeddingTopL hr hexp (U t)
  rw [ht, map_add, hD, ← sub_eq_add_neg]
  exact (Lp.coeFn_sub _ _).trans (hheat.sub .rfl)

end Existence

variable {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] {ν T : ℝ}

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The exponent `s` with `1/s = 1/2 + 1/r`, which is `3/2` in dimension three, is finite and at
least `1`. -/
private theorem exists_holderTriple_two (hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    ∃ s, 1 ≤ s ∧ s ≠ ∞ ∧ ENNReal.HolderTriple 2 r s := by
  refine ⟨(2⁻¹ + r⁻¹)⁻¹, ENNReal.one_le_inv.2 ?_, by simp, ENNReal.HolderTriple.of 2 r⟩
  have hr : r⁻¹ ≤ 2⁻¹ := hexp ▸ le_self_add
  exact (add_le_add_right hr _).trans_eq ENNReal.inv_two_add_inv_two

/-- The powers of `ν` in the linear and bilinear estimates combine to `ν⁻¹`. -/
private theorem four_mul_mul_lt_one {ν K C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    4 * K * (C * ν ^ (-(3 / 4) : ℝ)) * ((4 * ν) ^ (-(1 / 4) : ℝ) *
      ((4 * K * C * 4 ^ (-(1 / 4) : ℝ) + 1)⁻¹ * ν)) < 1 := by
  have hpow : ν ^ (-(3 / 4) : ℝ) * ν ^ (-(1 / 4) : ℝ) * ν = 1 := by
    rw [← Real.rpow_add hν]
    norm_num [Real.rpow_neg_one, hν.ne']
  calc _ = 4 * K * C * 4 ^ (-(1 / 4) : ℝ) * (4 * K * C * 4 ^ (-(1 / 4) : ℝ) + 1)⁻¹ *
        (ν ^ (-(3 / 4) : ℝ) * ν ^ (-(1 / 4) : ℝ) * ν) := by
        rw [Real.mul_rpow (by norm_num) hν.le]
        ring
    _ < 1 := by
        rw [hpow, mul_one, ← div_eq_mul_inv, div_lt_one (by positivity)]
        exact lt_add_one _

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
  obtain ⟨s, hs₁, hs, hs₂⟩ := exists_holderTriple_two (E := E) hexp
  have : Fact (1 ≤ s) := ⟨hs₁⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le hE hr hexp hs
  refine ⟨(4 * duhamelConst 4 * C * 4 ^ (-(1 / 4) : ℝ) + 1)⁻¹, by positivity,
    fun ν hν u₀ hu₀ T ↦ ?_⟩
  obtain ⟨U, hU, hU'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu₀)
  obtain ⟨hUm, hUD⟩ := hU' T
  have hsmall : 4 * duhamelConst 4 * (C * ν ^ (-(3 / 4) : ℝ)).toNNReal *
      eLpNorm (fun t ↦ weakFDerivL _ (U t)) (4 : ℝ≥0) (volume.restrict (Ioo 0 T)) < 1 := by
    simp only [weakFDerivL_apply, ENNReal.coe_ofNat]
    refine (mul_le_mul_right (hUD.trans (mul_le_mul_right hu₀ _)) _).trans_lt ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_one]
    exact four_mul_mul_lt_one hν hC NNReal.zero_le_coe
  obtain ⟨u, hu, hud, -, hu'⟩ := exists_memLp_eq_add_integral_clm_apply_bilin (q := 4)
    (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (D := weakFDerivL _) (by norm_num) (continuousOn_oseenConvolutionW1pL_mul_apply hs _ hν)
    (hb hν).1 (hb hν).2.1 (hb hν).2.2 (by simpa using hUm) hsmall
  refine ⟨u, by simpa using hu,
    isNavierStokesMildSolutionAE_of_ae_eq_add_integral hE hr hexp hs hν hU hu hu', ?_⟩
  simp only [weakFDerivL_apply, ENNReal.coe_ofNat] at hud
  exact hud.trans (by gcongr)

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
  obtain ⟨s, hs₁, hs, hs₂⟩ := exists_holderTriple_two (E := E) hexp
  have : Fact (1 ≤ s) := ⟨hs₁⟩
  obtain ⟨C, -, hb⟩ := exists_norm_oseenConvolutionW1pL_neg_tensorW1pL_le hE hr hexp hs
  obtain ⟨U, hU, hU'⟩ := exists_memLp_four_topBaseL_eq_realOperator_heatSemigroup hν
    ((Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev (by norm_num) _).2 hu₀)
  obtain ⟨T, hT, u, hu, hu'⟩ := exists_pos_memLp_eq_add_integral_clm_apply_bilin (q := 4)
    (B := -tensorW1pL s hr hexp)
    (S := fun t ↦ oseenConvolutionW1pL (E := E) hs (ENNReal.HolderTriple.le 2 r s) (ν * t))
    (D := weakFDerivL _) (by norm_num) (continuousOn_oseenConvolutionW1pL_mul_apply hs _ hν)
    (hb hν).1 (hb hν).2.1 (hb hν).2.2 one_pos (by simpa using (hU' 1).1)
  exact ⟨T, hT.1, u, by simpa using hu,
    isNavierStokesMildSolutionAE_of_ae_eq_add_integral hE hr hexp hs hν hU hu hu'⟩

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
  have hqr : 2 / ((4 : ℝ≥0) : ℝ) + finrank ℝ E / r.toReal = 1 := by
    have h := toReal_inv_add_inv_eq_inv two_ne_zero hexp
    rw [hE] at h ⊢
    rw [div_eq_mul_inv _ r.toReal]
    norm_num at h ⊢
    linarith
  refine (hu.ae_eq hv (q := 4) (by norm_num) hqr hν ?_ ?_).mono fun t ht ↦
    sobolevEmbeddingTopL_injective hr hexp ht
  · simpa [Function.comp_def] using (sobolevEmbeddingTopL hr hexp).comp_memLp' hu'
  · simpa [Function.comp_def] using (sobolevEmbeddingTopL hr hexp).comp_memLp' hv'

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

end TauCeti
