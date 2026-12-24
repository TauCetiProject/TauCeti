/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContDiff.SmoothClamp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds

/-!
# Regularity of holomorphic bigons

Let `u` be a holomorphic function on a strip `-ε < Im z < 1 + ε` whose derivative satisfies
`c m ≤ |u'| ≤ C m` with `m(z) = exp (min (θ₁ Re z) (-θ₂ Re z))` and `θ₁, θ₂ ∈ (0, π)`. On the
closed strip `0 ≤ Im z ≤ 1` it has limits at both ends, and runs between the curves `s ↦ u(s)` and
`s ↦ u(s + i)`. These are the asymptotics of a conformal parametrization of a bigon whose sides
meet at the angles `θ₁` at `-∞` and `θ₂` at `∞`. The linearization of the Cauchy–Riemann equation
at `u`, with the boundary lines constrained to these curves, is `ξ ↦ ∂s ξ + i ∂t ξ` on sections with
`ξ (s, 0) ∈ ℝ u'(s)` and `ξ (s, 1) ∈ ℝ u'(s + i)`.

This file proves that it is onto from `W^{1,2}` to `L²`, so that `u` is regular, and that its kernel
is the line spanned by `u'`, the tangent of the translations of the strip. No perturbation of the
standard complex structure is needed.

The second derivative of `u` is bounded by a multiple of `m` on a smaller strip, by Cauchy's
estimate, and composing with a smooth map of the line to a neighbourhood of `[0, 1]` extends `u'`
from the closed strip to the plane with the same bounds. The results are then those of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon.Basic`.

For `θ ∈ (0, π)` the function `u(z) = tanh (θ z / 2)` parametrizes the lens with corners `-1` and
`1`, bounded by the segment between them and by the circular arc through `i tan (θ / 2)`, which
meets the segment at the angle `θ`. It satisfies the hypotheses with `θ₁ = θ₂ = θ`.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `surjective_movingCauchyRiemann_deriv`: the linearization at a holomorphic bigon is onto.
* `finrank_ker_movingCauchyRiemann_deriv`: its kernel has dimension one.
* `exists_ker_movingCauchyRiemann_deriv_eq_span`: its kernel is spanned by `u'`.
* `exists_bounds_deriv_tanh`, `surjective_movingCauchyRiemann_tanh`,
  `finrank_ker_movingCauchyRiemann_tanh`: the lens.

## References

* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080 (smooth lunes and the Fredholm operator of a strip in a surface).
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3 (embedded bigons).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

/-- The derivative of `(s, t) ↦ s + ψ(t) i`, in terms of the derivative `a` of `ψ`. -/
private def planeParamDeriv (a : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (a • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I

/-- `planeParamDeriv a` sends `(x, y)` to `x + a y i`. -/
private theorem planeParamDeriv_apply (a : ℝ) (v : ℝ × ℝ) :
    planeParamDeriv a v = v.1 + a * v.2 * Complex.I := by
  simp [planeParamDeriv]

/-- The derivative of `(s, t) ↦ s + ψ(t) i`. -/
private theorem hasFDerivAt_planeParam {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 + ψ z.2 * Complex.I : ℂ)) (planeParamDeriv (deriv ψ z.2))
      z := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))).add
    (((hψ z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd).smul_const Complex.I)
  simp only [Complex.real_smul] at h
  exact h

/-- The norm of the derivative of `(s, t) ↦ s + ψ(t) i` is at most `1 + |ψ'(t)|`. -/
private theorem norm_planeParamDeriv_le {a B : ℝ} (ha : ‖a‖ ≤ B) :
    ‖planeParamDeriv a‖ ≤ 1 + B := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  · rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ha

/-- Points at distance `r` have comparable corner weights. -/
private theorem exp_min_le {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π) {a b r : ℝ}
    (hab : |a - b| ≤ r) :
    rexp (min (θ₁ * a) (-(θ₂ * a))) ≤ rexp (π * r) * rexp (min (θ₁ * b) (-(θ₂ * b))) := by
  rw [← exp_add, exp_le_exp, ← min_add_add_left]
  have hr := (abs_nonneg _).trans hab
  have h (θ x : ℝ) (hθ : θ ∈ Ioo 0 π) (hx : x ≤ r) : θ * x ≤ π * r :=
    (mul_le_mul_of_nonneg_left hx hθ.1.le).trans (by gcongr; exact hθ.2.le)
  refine min_le_min ?_ ?_
  · linarith [h θ₁ (a - b) hθ₁ (abs_le.1 hab).2]
  · linarith [h θ₂ (b - a) hθ₂ (by linarith [(abs_le.1 hab).1])]

section Holomorphic

variable {u : ℂ → ℂ} {ε θ₁ θ₂ c C : ℝ} (hε : 0 < ε) (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
  (hu : DifferentiableOn ℂ u (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) (hc : 0 < c)
  (hlow : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖)
  (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))))

include hε hθ₁ hθ₂ hu hup in
/-- **Cauchy's estimate.** The bound on `u'` on a strip bounds `u''` on a smaller strip. -/
private theorem norm_deriv_deriv_le {z : ℂ} (hz : z.im ∈ Icc (-(ε / 2)) (1 + ε / 2)) :
    ‖deriv (deriv u) z‖ ≤
      C * rexp (π * (ε / 4)) / (ε / 4) * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) := by
  have hopen : IsOpen (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) := isOpen_Ioo.preimage Complex.continuous_im
  have hball : Metric.closedBall z (ε / 4) ⊆ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := fun ζ hζ ↦ by
    have h := (Complex.abs_im_le_norm (ζ - z)).trans (mem_closedBall_iff_norm.1 hζ)
    rw [Complex.sub_im, abs_le] at h
    constructor <;> linarith [hz.1, hz.2, h.1, h.2]
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hup z (hball (Metric.mem_closedBall_self (by positivity))))) (exp_pos _)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (DifferentiableOn.diffContOnCl_ball (hu.deriv hopen) hball) fun ζ hζ ↦ ?_).trans_eq
    (div_mul_eq_mul_div _ _ _).symm
  refine (hup ζ (hball (Metric.sphere_subset_closedBall hζ))).trans ?_
  rw [mul_assoc]
  gcongr
  refine exp_min_le hθ₁ hθ₂ ?_
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (mem_sphere_iff_norm.1 hζ).le

include hε hθ₁ hθ₂ hu hlow hup in
/-- The derivative `u'` on the closed strip is the restriction of a `C²` function on the plane
with the same bounds, and a first derivative with the same bound. -/
private theorem exists_contDiff_eq_deriv :
    ∃ (h : ℝ × ℝ → ℂ) (C' : ℝ), ContDiff ℝ 2 h ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, h (s, t) = deriv u (s + t * Complex.I)) ∧
      (∀ᵐ z ∂stripMeasure, fderiv ℝ h z (1, 0) + Complex.I * fderiv ℝ h z (0, 1) = 0) ∧
      (∀ z, c * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) ≤ ‖h z‖) ∧
      (∀ z, ‖h z‖ ≤ C' * rexp (min (θ₁ * z.1) (-(θ₂ * z.1)))) ∧
      ∀ z, ‖fderiv ℝ h z‖ ≤ C' * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) := by
  obtain ⟨ψ, hψ', hψid, hψI, B, hB⟩ :=
    exists_contDiff_eventuallyEq_id_and_mem_Icc zero_le_one (half_pos hε)
  rw [zero_sub] at hψI
  have hψ : ContDiff ℝ 2 ψ := hψ'.of_le (by norm_cast)
  have hψ1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ t = t ∧ deriv ψ t = 1 :=
    ⟨(hψid t ht).eq_of_nhds, by rw [(hψid t ht).deriv_eq, deriv_id]⟩
  have hopen : IsOpen (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) := isOpen_Ioo.preimage Complex.continuous_im
  set P : ℝ × ℝ → ℂ := fun z ↦ z.1 + ψ z.2 * Complex.I
  have hPim (z : ℝ × ℝ) : (P z).im = ψ z.2 := by simp [P]
  have hPre (z : ℝ × ℝ) : (P z).re = z.1 := by simp [P]
  have hPmem (z : ℝ × ℝ) : P z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := by
    rw [mem_preimage, hPim]
    constructor <;> linarith [(hψI z.2).1, (hψI z.2).2]
  have hP (z : ℝ × ℝ) : HasFDerivAt P (planeParamDeriv (deriv ψ z.2)) z :=
    hasFDerivAt_planeParam (hψ.differentiable two_ne_zero) z
  have hu' := hu.deriv hopen
  have hD (z : ℝ × ℝ) := (hu'.differentiableAt (hopen.mem_nhds (hPmem z))).hasDerivAt
    |>.hasFDerivAt.restrictScalars ℝ |>.comp z (hP z)
  set M := C * rexp (π * (ε / 4)) / (ε / 4)
  have hM₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hup _ (hPmem 0))) (exp_pos _)
  refine ⟨deriv u ∘ P, max C (M * (1 + B)), ?_, fun s t ht ↦ ?_, ?_, fun z ↦ ?_,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    have hPc : ContDiff ℝ 2 P := (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (hψ.comp contDiff_snd)).mul contDiff_const)
    exact (((hu'.contDiffOn hopen).contDiffAt (hopen.mem_nhds (hPmem z))).restrict_scalars ℝ).comp z
      hPc.contDiffAt
  · simp only [comp_apply, P, (hψ1 t ht).1]
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    rw [(hD z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, planeParamDeriv_apply,
      (hψ1 z.2 hz.2).2, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination deriv (deriv u) (P z) * Complex.I_mul_I
  · simpa only [comp_apply, hPre] using hlow _ (hPmem z)
  · refine (hup _ (hPmem z)).trans ?_
    rw [hPre]
    gcongr
    exact le_max_left _ _
  · rw [(hD z).fderiv]
    have hL := norm_planeParamDeriv_le (hB z.2)
    have hd := norm_deriv_deriv_le hε hθ₁ hθ₂ hu hup (z := P z) (hPim z ▸ hψI z.2)
    rw [hPre] at hd
    have _hB₀ : 0 ≤ 1 + B := (norm_nonneg _).trans hL
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
    calc _ ≤ M * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) * (1 + B) := by gcongr
      _ = M * (1 + B) * rexp (min (θ₁ * z.1) (-(θ₂ * z.1))) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The boundary lines of an extension of `u'` are those of `u'`. -/
private theorem span_boundary_eq {u : ℂ → ℂ} {h : ℝ × ℝ → ℂ}
    (hhu : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, h (s, t) = deriv u (s + t * Complex.I)) :
    ((fun s : ℝ ↦ ℝ ∙ h (s, 0)) = fun s : ℝ ↦ ℝ ∙ deriv u s) ∧
      (fun s : ℝ ↦ ℝ ∙ h (s, 1)) = fun s : ℝ ↦ ℝ ∙ deriv u (s + Complex.I) := by
  constructor <;> funext s
  · simp [hhu s 0]
  · simp [hhu s 1]

include hε hθ₁ hθ₂ hu hc hlow hup

/-- **Holomorphic bigons are regular.** Let `u` be holomorphic on the strip `-ε < Im z < 1 + ε`,
with `|u'|` comparable there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, where `θ₁, θ₂ ∈ (0, π)`, as
for a bigon with corners of these angles. Then the linearization `∂s + i ∂t` at `u`, on `W^{1,2}`
sections of `0 ≤ Im z ≤ 1` with boundary values tangent to the curves `s ↦ u(s)` and
`s ↦ u(s + i)`, is onto `L²`. -/
theorem surjective_movingCauchyRiemann_deriv :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv u s) fun s ↦ ℝ ∙ deriv u (s + Complex.I)) := by
  obtain ⟨h, C', hh, hhu, hCR, hl, hC', hd⟩ :=
    exists_contDiff_eq_deriv hε hθ₁ hθ₂ hu hlow hup
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hhu
  have key := surjective_movingCauchyRiemann_span hθ₁ hθ₂ hh hCR hc hl hC' hd
  rw [h₀, h₁] at key
  exact key

/-- **The linearization at a holomorphic bigon has a one-dimensional kernel**, under the hypotheses
of `TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv`. -/
theorem finrank_ker_movingCauchyRiemann_deriv :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv u s)
      fun s ↦ ℝ ∙ deriv u (s + Complex.I)).ker = 1 := by
  obtain ⟨h, C', hh, hhu, hCR, hl, hC', hd⟩ :=
    exists_contDiff_eq_deriv hε hθ₁ hθ₂ hu hlow hup
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hhu
  have key := finrank_ker_movingCauchyRiemann_span hθ₁ hθ₂ hh hCR hc hl hC' hd
  rw [h₀, h₁] at key
  exact key

/-- **The kernel of the linearization at a holomorphic bigon is spanned by `u'`**, the tangent of
the translations of the strip, under the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv`. -/
theorem exists_ker_movingCauchyRiemann_deriv_eq_span :
    ∃ x : jetClosure 2 (movingTestSection (fun s : ℝ ↦ ℝ ∙ deriv u s)
        fun s : ℝ ↦ ℝ ∙ deriv u (s + Complex.I)),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ) _ _).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1) =ᵐ[stripMeasure]
        fun z ↦ deriv u (z.1 + z.2 * Complex.I) := by
  obtain ⟨h, C', hh, hhu, hCR, hl, hC', hd⟩ :=
    exists_contDiff_eq_deriv hε hθ₁ hθ₂ hu hlow hup
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hhu
  have key := exists_ker_movingCauchyRiemann_span_eq_span hθ₁ hθ₂ hh hCR hc hl hC' hd
  rw [h₀, h₁] at key
  obtain ⟨x, hx, hxh⟩ := key
  refine ⟨x, hx, hxh.trans ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact hhu z.1 z.2 hz.2

end Holomorphic

/-! ### The lens -/

section Lens

variable {θ : ℝ}

/-- For equal angles, the corner weight is `exp (-θ |s|)`. -/
private theorem min_mul_neg_mul (hθ : 0 < θ) (s : ℝ) : min (θ * s) (-(θ * s)) = -(θ * |s|) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, min_eq_right (by nlinarith)]
  · rw [abs_of_nonpos hs, min_eq_left (by nlinarith)]
    ring

/-- **The lens is a holomorphic bigon.** For `θ ∈ (0, π)` the function `z ↦ tanh (θ z / 2)`, which
parametrizes a lens with two corners of angle `θ`, satisfies the hypotheses of
`TauCeti.StripSobolev.surjective_movingCauchyRiemann_deriv` with `θ₁ = θ₂ = θ`. -/
theorem exists_bounds_deriv_tanh (hθ : θ ∈ Ioo 0 π) :
    ∃ ε > 0, ∃ c > 0, ∃ C : ℝ,
      DifferentiableOn ℂ (fun z ↦ Complex.tanh (θ / 2 * z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
      ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
        c * rexp (min (θ * z.re) (-(θ * z.re))) ≤
            ‖deriv (fun z ↦ Complex.tanh (θ / 2 * z)) z‖ ∧
          ‖deriv (fun z ↦ Complex.tanh (θ / 2 * z)) z‖ ≤
            C * rexp (min (θ * z.re) (-(θ * z.re))) := by
  obtain ⟨hθ₀, hθπ⟩ := hθ
  -- On the wider strip the imaginary part of `θ z / 2` stays in `[-y, y]` with `y < π / 2`.
  set y := (π + θ) / 4
  have hy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  set ε := (π - θ) / (2 * θ)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hθε : θ / 2 * (1 + ε) = y := by
    simp only [ε, y]
    field_simp
    ring
  have hre (z : ℂ) : (θ / 2 * z : ℂ).re = θ / 2 * z.re := by simp
  have him (z : ℂ) : (θ / 2 * z : ℂ).im = θ / 2 * z.im := by simp
  have hexp (z : ℂ) : rexp (min (θ * z.re) (-(θ * z.re))) = (rexp |(θ / 2 * z : ℂ).re| ^ 2)⁻¹ := by
    rw [min_mul_neg_mul hθ₀, ← exp_natCast_mul, ← exp_neg, hre, abs_mul,
      abs_of_pos (half_pos hθ₀)]
    congr 1
    push_cast
    ring
  have hcosh (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      cos y / 2 * rexp |(θ / 2 * z : ℂ).re| ≤ ‖Complex.cosh (θ / 2 * z)‖ := by
    refine Complex.cos_div_two_mul_exp_abs_re_le_norm_cosh (by simp only [y]; linarith) ?_
    rw [him, ← hθε, abs_mul, abs_of_pos (half_pos hθ₀)]
    gcongr
    exact abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩
  have hderiv (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Complex.tanh (θ / 2 * z)) (θ / 2 / Complex.cosh (θ / 2 * z) ^ 2) z := by
    have hne : Complex.cosh (θ / 2 * z) ≠ 0 :=
      norm_pos_iff.1 ((mul_pos (half_pos hy) (exp_pos _)).trans_le (hcosh z hz))
    have h := (Complex.hasDerivAt_tanh _ hne).comp z ((hasDerivAt_id z).const_mul (θ / 2 : ℂ))
    refine h.congr_deriv ?_
    ring
  refine ⟨ε, hε, θ / 2, half_pos hθ₀, θ / 2 / (cos y / 2) ^ 2,
    fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hn : ‖(θ / 2 : ℂ)‖ = θ / 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real,
      norm_of_nonneg (half_pos hθ₀).le]
  rw [(hderiv z hz).deriv, norm_div, norm_pow, hn, hexp]
  have hpos : 0 < cos y / 2 * rexp |(θ / 2 * z : ℂ).re| := by positivity
  constructor
  · rw [← div_eq_mul_inv]
    gcongr
    · exact pow_pos (hpos.trans_le (hcosh z hz)) 2
    · exact Complex.norm_cosh_le_exp_abs_re _
  · calc θ / 2 / ‖Complex.cosh (θ / 2 * z)‖ ^ 2 ≤
          θ / 2 / (cos y / 2 * rexp |(θ / 2 * z : ℂ).re|) ^ 2 := by
          gcongr
          exact hcosh z hz
      _ = θ / 2 / (cos y / 2) ^ 2 * (rexp |(θ / 2 * z : ℂ).re| ^ 2)⁻¹ := by ring

/-- **The lens is regular**: the linearization of the Cauchy–Riemann equation at the strip
`z ↦ tanh (θ z / 2)`, for `θ ∈ (0, π)`, is onto. -/
theorem surjective_movingCauchyRiemann_tanh (hθ : θ ∈ Ioo 0 π) :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s)
      fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)) := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact surjective_movingCauchyRiemann_deriv hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    fun z hz ↦ (hb z hz).2

/-- The linearization of the Cauchy–Riemann equation at the lens `z ↦ tanh (θ z / 2)`, for
`θ ∈ (0, π)`, has a one-dimensional kernel. -/
theorem finrank_ker_movingCauchyRiemann_tanh (hθ : θ ∈ Ioo 0 π) :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule ℂ)
      (fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s)
      fun s ↦ ℝ ∙ deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)).ker = 1 := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact finrank_ker_movingCauchyRiemann_deriv hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    fun z hz ↦ (hb z hz).2

end Lens

end TauCeti.StripSobolev
