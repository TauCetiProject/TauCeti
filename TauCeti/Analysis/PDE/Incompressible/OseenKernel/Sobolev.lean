/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Convolution
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution

/-!
# Convolution with the Oseen kernel on `W^{1,p}`

Let `O_t` be the Oseen kernel (`TauCeti.oseenKernel`) on a finite-dimensional real inner product
space `E` of dimension `d`, so that `F ↦ O_t ⋆ F` is the operator `e^{tΔ} ℙ div` on matrix fields.
Convolution commutes with weak derivatives, so for `t > 0`, `1 ≤ p ≤ q ≤ ∞` and `p < ∞` this
operator maps `W^{1,p}(E; E →L[ℝ] E)` to `W^{1,q}(E; E)`. The `Lᵖ`–`L^q` estimate for the Oseen
kernel holds for the fields and for their weak derivatives separately. This file bundles the
operator, `TauCeti.oseenConvolutionW1pL`. It is the counterpart of `TauCeti.oseenConvolutionL` on
Sobolev spaces.

## Main declarations

* `TauCeti.oseenConvolutionW1pL`: the operator `F ↦ O_t ⋆ F` from `W^{1,p}` to `W^{1,q}`,
  represented by the pointwise convolution (`TauCeti.coeFn_prev_oseenConvolutionW1pL`), with weak
  derivative `O_t ⋆ DF` (`TauCeti.coeFn_weakFDeriv_oseenConvolutionW1pL`).
* `TauCeti.exists_norm_oseenConvolutionW1pL_apply_le`: the bounds on the field and on its weak
  derivative, with one constant for all `t`, `p` and `q`.
* `TauCeti.continuousOn_oseenConvolutionW1pL_apply`: strong continuity in `t > 0`, `q < ∞`, and
  `TauCeti.continuousOn_oseenConvolutionW1pL_mul_apply` for `t ↦ O_{νt} ⋆ F`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set Topology TopologicalSpace WeakDerivStep
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {t : ℝ}

/-- **Convolution with the Oseen kernel on Sobolev spaces**, the operator `F ↦ O_t ⋆ F` from matrix
fields in `W^{1,p}` to vector fields in `W^{1,q}`, for `1 ≤ p ≤ q ≤ ∞`, `p < ∞` and `t > 0`. This is
the operator `e^{tΔ} ℙ div`. For `t ≤ 0` it is defined to be `0`. -/
def oseenConvolutionW1pL (hp : p ≠ ∞) (hpq : p ≤ q) (t : ℝ) :
    WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
        (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      WeakDerivStep volume ⊤ q (ContinuousLinearMap.id ℝ
        (Lp E q ((volume : Measure E).restrict (⊤ : Opens E)))) :=
  have hr := ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq
  if ht : 0 < t then
    MemLp.convolutionW1pL (V := E →L[ℝ] E) (W := E) (memLp_oseenKernel ht hr.1) hr.1 hp hr.2.1
  else 0

/-- At a positive time the operator is convolution with the Oseen kernel
(`MeasureTheory.MemLp.convolutionW1pL`). -/
theorem oseenConvolutionW1pL_of_pos (hp : p ≠ ∞) (hpq : p ≤ q) (ht : 0 < t) :
    oseenConvolutionW1pL (E := E) hp hpq t =
      MemLp.convolutionW1pL (V := E →L[ℝ] E) (W := E)
        (memLp_oseenKernel ht (ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq).1)
        (ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).1 hp
        (ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).2.1 :=
  dite_eq_left ht

/-- At nonpositive times the operator is `0`. -/
@[simp]
theorem oseenConvolutionW1pL_of_nonpos (hp : p ≠ ∞) (hpq : p ≤ q) (ht : t ≤ 0) :
    oseenConvolutionW1pL (E := E) hp hpq t = 0 :=
  dite_eq_right ht.not_gt

/-- At a positive time the operator is represented by the pointwise convolution
`x ↦ ∫ y, O_t(y) (F (x - y)) dy`. -/
theorem coeFn_prev_oseenConvolutionW1pL (hp : p ≠ ∞) (hpq : p ≤ q) (ht : 0 < t)
    (F : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(prev _ (oseenConvolutionW1pL (E := E) hp hpq t F)) =ᵐ[volume]
      convolution (𝕜 := ℝ) (oseenKernel t) ⇑(prev _ F)
        (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume := by
  rw [oseenConvolutionW1pL_of_pos hp hpq ht]
  exact MemLp.coeFn_prev_convolutionW1pL (V := E →L[ℝ] E) (W := E) _ _ _ _ F

/-- At a positive time the weak derivative of `O_t ⋆ F` is `O_t ⋆ DF`, represented by the pointwise
convolution `x ↦ ∫ y, O_t(y) ∘L DF(x - y) dy`. -/
theorem coeFn_weakFDeriv_oseenConvolutionW1pL (hp : p ≠ ∞) (hpq : p ≤ q) (ht : 0 < t)
    (F : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(weakFDeriv _ (oseenConvolutionW1pL (E := E) hp hpq t F)) =ᵐ[volume]
      convolution (𝕜 := ℝ) (oseenKernel t) ⇑(weakFDeriv _ F)
        ((ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)).precompR E) volume := by
  rw [oseenConvolutionW1pL_of_pos hp hpq ht]
  exact MemLp.coeFn_weakFDeriv_convolutionW1pL (V := E →L[ℝ] E) (W := E) _ _ _ _ F

/-- **The estimate for `e^{tΔ} ℙ div` on Sobolev spaces.** There is a constant `C`, independent of
`t`, `p` and `q`, such that for `t > 0`, `1 ≤ p ≤ q ≤ ∞`, `p < ∞` and `F ∈ W^{1,p}`, with
`c = C t^(-1/2 - (d/2)(1/p - 1/q))`, the field satisfies `‖O_t ⋆ F‖_q ≤ c ‖F‖_p` and its weak
derivative satisfies `‖D(O_t ⋆ F)‖_q ≤ c ‖DF‖_p`. -/
theorem exists_norm_oseenConvolutionW1pL_apply_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃p q : ℝ≥0∞⦄ [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
      (hpq : p ≤ q) (F : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
        (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E))))),
      ‖prev _ (oseenConvolutionW1pL (E := E) hp hpq t F)‖ ≤
          C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 / p.toReal - 1 / q.toReal)) *
            ‖prev _ F‖ ∧
        ‖weakFDeriv _ (oseenConvolutionW1pL (E := E) hp hpq t F)‖ ≤
          C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 / p.toReal - 1 / q.toReal)) *
            ‖weakFDeriv _ F‖ := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  refine ⟨C, hC, fun t ht p q _ _ hp hpq F ↦ ?_⟩
  obtain ⟨hr, -, he⟩ := ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq
  have h := hb ht hr
  rw [he] at h
  have h' := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [oseenConvolutionW1pL_of_pos hp hpq ht]
  exact ⟨(MemLp.norm_prev_convolutionW1pL_le (V := E →L[ℝ] E) (W := E) _ _ _ _ F).trans
      (by gcongr),
    (MemLp.norm_weakFDeriv_convolutionW1pL_le (V := E →L[ℝ] E) (W := E) _ _ _ _ F).trans
      (by gcongr)⟩

/-- **Strong continuity of `e^{tΔ} ℙ div` in time on Sobolev spaces.** For `p ≤ q < ∞` and a matrix
field `F ∈ W^{1,p}`, the map `t ↦ O_t ⋆ F` is continuous from `(0, ∞)` to `W^{1,q}`. -/
theorem continuousOn_oseenConvolutionW1pL_apply (hpq : p ≤ q) (hq : q ≠ ∞)
    (F : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ContinuousOn (fun t ↦ oseenConvolutionW1pL (E := E) (ne_top_of_le_ne_top hq hpq) hpq t F)
      (Ioi 0) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  intro t (ht : 0 < t)
  have hr := (ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq).1
  have hr' := ENNReal.inv_one_add_inv_sub_inv_ne_top (Fact.out : 1 ≤ p) hq
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_oseenKernel_sub (E := E) ht hr hr')).mul_const ‖F‖
  rw [ENNReal.toReal_zero, zero_mul] at hlim
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [oseenConvolutionW1pL_of_pos hp hpq hs, oseenConvolutionW1pL_of_pos hp hpq ht]
  exact MemLp.norm_convolutionW1pL_apply_sub_le (V := E →L[ℝ] E) (W := E) _ _ _ _ _ F

/-- For `p ≤ q < ∞`, the operator `e^{νtΔ} ℙ div` from `W^{1,p}` to `W^{1,q}` is strongly continuous
in `t > 0`. For `ν ≤ 0` it is `0` by convention. -/
theorem continuousOn_oseenConvolutionW1pL_mul_apply (hpq : p ≤ q) (hq : q ≠ ∞) (ν : ℝ)
    (F : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp (E →L[ℝ] E) p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ContinuousOn
      (fun t ↦ oseenConvolutionW1pL (E := E) (ne_top_of_le_ne_top hq hpq) hpq (ν * t) F)
      (Ioi 0) := by
  rcases le_or_gt ν 0 with hν | hν
  · refine (continuousOn_const (c := 0)).congr fun t ht ↦ ?_
    rw [oseenConvolutionW1pL_of_nonpos _ hpq (mul_nonpos_of_nonpos_of_nonneg hν (le_of_lt ht)),
      zero_apply]
  · exact (continuousOn_oseenConvolutionW1pL_apply hpq hq F).comp
      (f := (ν * ·)) (by fun_prop) fun _ ht ↦ mul_pos hν ht

end TauCeti
