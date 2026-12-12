/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Young

/-!
# Convolution with the Oseen kernel as an operator from `Lᵖ` to `L^q`

Let `O_t` be the Oseen kernel (`TauCeti.oseenKernel`) on a finite-dimensional real inner product
space `E` of dimension `d`. For `1 ≤ p ≤ q ≤ ∞` and `t > 0`, convolution with `O_t` maps matrix
fields in `Lᵖ` to vector fields in `L^q`. This is the operator `e^{tΔ} ℙ div` of the
Navier–Stokes equations. This file bundles it as a continuous linear map,
`TauCeti.oseenConvolutionL`, with the norm bound `C t^(-1/2 - (d/2)(1/p - 1/q))`.

For `q < ∞` the operator is continuous in `t > 0` for the operator norm. Let `r` be the exponent of
Young's inequality, `1/r + 1/p = 1 + 1/q`. Then the operator depends continuously on its kernel in
`Lʳ`, and `‖O_s - O_t‖_r → 0` as `s → t` by dominated convergence. Together these results let
`e^{tΔ} ℙ div` be used inside a Duhamel integral with values in `L^q`.

## Main declarations

* `TauCeti.tendsto_eLpNorm_oseenKernel_sub`: continuity of `t ↦ O_t` in `Lʳ` for `1 ≤ r < ∞`.
* `TauCeti.oseenConvolutionL`: the operator `F ↦ O_t ⋆ F` from `Lᵖ` to `L^q`, represented by the
  pointwise convolution (`TauCeti.coeFn_oseenConvolutionL`).
* `TauCeti.exists_norm_oseenConvolutionL_le`: the bound on its norm, with one constant for all
  `t`, `p` and `q`.
* `TauCeti.continuousOn_oseenConvolutionL`: continuity in `t > 0` for the operator norm, `q < ∞`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r : ℝ≥0∞} {t : ℝ}

/-- Continuity in `Lʳ` of a family of kernels with the decay of the Oseen kernel. The codomain is
a variable because instance unification on the operator space `(E →L[ℝ] E) →L[ℝ] E` is slow. -/
private theorem tendsto_eLpNorm_sub_of_norm_le {V : Type*} [NormedAddCommGroup V]
    {k : ℝ → E → V} {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ ⦃s⦄, 0 < s → ∀ x, ‖k s x‖ ≤ C * (‖x‖ + √s) ^ (-(Module.finrank ℝ E + 1 : ℝ)))
    (hkm : ∀ ⦃s⦄, 0 < s → AEStronglyMeasurable (k s) volume) (ht : 0 < t)
    (hkt : ∀ x, ContinuousAt (fun s ↦ k s x) t) (hr : 1 ≤ r) (hr' : r ≠ ∞) :
    Tendsto (fun s ↦ eLpNorm (k s - k t) r volume) (𝓝 t) (𝓝 0) := by
  obtain ⟨M, -, hM⟩ := exists_eLpNorm_rpow_neg_norm_add_le (volume : Measure E)
    (s := Module.finrank ℝ E + 1) (by linarith)
  have hc : 0 < √(t / 2) := sqrt_pos.2 (half_pos ht)
  have hd : -(Module.finrank ℝ E + 1 : ℝ) ≤ 0 := neg_nonpos.2 (by positivity)
  -- For `s ≥ t / 2` the kernels have a common majorant in `Lʳ`.
  have hle : ∀ s, t / 2 ≤ s → ∀ x : E, ‖k s x‖ ≤
      C * (‖x‖ + √(t / 2)) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := fun s hs x ↦
    (hk ((half_pos ht).trans_le hs) x).trans <| mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hd) hC
  refine tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 * C).toNNReal) hr'
    ((lt_mem_nhds ht).mono fun s hs ↦ hkm hs)
    (bound := fun x : E ↦ (‖x‖ + √(t / 2)) ^ (-(Module.finrank ℝ E + 1 : ℝ)))
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne').2
      ((hM hc hr).trans_lt ENNReal.ofReal_lt_top)) ?_ (.of_forall hkt)
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  refine .of_forall fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
  linarith [hle s hs.le x, hle t (half_le_self ht.le) x]

/-- **Continuity of the Oseen kernel in `Lʳ`.** For `1 ≤ r < ∞` and `t > 0`,
`‖O_s - O_t‖_r → 0` as `s → t`. -/
theorem tendsto_eLpNorm_oseenKernel_sub (ht : 0 < t) (hr : 1 ≤ r) (hr' : r ≠ ∞) :
    Tendsto (fun s ↦ eLpNorm (oseenKernel s - oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume)
      (𝓝 t) (𝓝 0) := by
  obtain ⟨C, hC, hO⟩ := exists_norm_oseenKernel_le (E := E)
  exact tendsto_eLpNorm_sub_of_norm_le (V := (E →L[ℝ] E) →L[ℝ] E) hC hO
    (fun s hs ↦ (memLp_oseenKernel hs hr).aestronglyMeasurable) ht
    (continuousAt_oseenKernel_time ht) hr hr'

section Operator

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Convolution with the Oseen kernel**, the operator `F ↦ O_t ⋆ F` from matrix fields in `Lᵖ`
to vector fields in `L^q`, for `1 ≤ p ≤ q ≤ ∞` and `t > 0`. This is the operator `e^{tΔ} ℙ div`.
For `t ≤ 0` it is defined to be `0`. -/
def oseenConvolutionL (hpq : p ≤ q) (t : ℝ) :
    Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] Lp E q (volume : Measure E) :=
  have hr := ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq
  if ht : 0 < t then (memLp_oseenKernel ht hr.1).convolutionLpL hr.1 hr.2.1 else 0

/-- At a positive time, `oseenConvolutionL` is convolution with the kernel `O_t` in the exponent of
Young's inequality. -/
private theorem oseenConvolutionL_of_pos (hpq : p ≤ q) (ht : 0 < t) :
    oseenConvolutionL (E := E) hpq t =
      (memLp_oseenKernel ht (ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).1).convolutionLpL
        (ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).1
        (ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).2.1 :=
  dite_eq_left ht

/-- At nonpositive times the operator is `0`. -/
@[simp]
theorem oseenConvolutionL_of_nonpos (hpq : p ≤ q) (ht : t ≤ 0) :
    oseenConvolutionL (E := E) hpq t = 0 :=
  dite_eq_right ht.not_gt

/-- At a positive time the operator is represented almost everywhere by the pointwise convolution
`x ↦ ∫ y, O_t(y) (F (x - y)) dy`. -/
theorem coeFn_oseenConvolutionL (hpq : p ≤ q) (ht : 0 < t)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    oseenConvolutionL hpq t F =ᵐ[volume] convolution (𝕜 := ℝ) (oseenKernel t) (F : E → E →L[ℝ] E)
      (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume := by
  rw [oseenConvolutionL_of_pos hpq ht]
  exact MemLp.coeFn_convolutionLpL _ _ _ F

/-- Oseen convolution at positive time agrees across exponents on almost-everywhere equal
input fields. -/
theorem oseenConvolutionL_ae_eq_of_ae_eq {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    (hpq : p ≤ q) (hpq' : p' ≤ q') (ht : 0 < t)
    {F : Lp (E →L[ℝ] E) p (volume : Measure E)} {G : Lp (E →L[ℝ] E) p' (volume : Measure E)}
    (h : F =ᵐ[volume] G) : oseenConvolutionL hpq t F =ᵐ[volume] oseenConvolutionL hpq' t G := by
  refine (coeFn_oseenConvolutionL hpq ht F).trans ?_
  rw [convolution_congr _ .rfl h]
  exact (coeFn_oseenConvolutionL hpq' ht G).symm

/-- **The `Lᵖ`–`L^q` estimate for `e^{tΔ} ℙ div`, for the operator norm.** There is a constant `C`,
independent of `t`, `p` and `q`, such that the norm of `F ↦ O_t ⋆ F` from `Lᵖ` to `L^q` is at most
`C t^(-1/2 - (d/2)(1/p - 1/q))` for all `t > 0` and `1 ≤ p ≤ q ≤ ∞`. -/
theorem exists_norm_oseenConvolutionL_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃p q : ℝ≥0∞⦄ [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q),
      ‖oseenConvolutionL (E := E) hpq t‖ ≤
        C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 / p.toReal - 1 / q.toReal)) := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  refine ⟨C, hC, fun t ht p q _ _ hpq ↦ ?_⟩
  obtain ⟨hr, -, he⟩ := ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq
  have h := hb ht hr
  rw [he] at h
  rw [oseenConvolutionL_of_pos hpq ht]
  exact (MemLp.norm_convolutionLpL_le _ _ _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) h)

/-- A bound on the operator norm of the difference gives continuity. The spaces are variables
because unifying the topologies of the space of operators is slow for `Lᵖ` spaces of operators. -/
private theorem continuousAt_of_norm_sub_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ → V →L[ℝ] W}
    {e : ℝ → ℝ≥0∞} (hT : ∀ᶠ s in 𝓝 t, ‖T s - T t‖ ≤ (e s).toReal)
    (he : Tendsto e (𝓝 t) (𝓝 0)) : ContinuousAt T t :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hT
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he)

/-- **Continuity of `e^{tΔ} ℙ div` in time.** For `q < ∞` the operator `F ↦ O_t ⋆ F` from `Lᵖ` to
`L^q` is continuous in `t > 0` for the operator norm. -/
theorem continuousOn_oseenConvolutionL (hpq : p ≤ q) (hq : q ≠ ∞) :
    ContinuousOn (oseenConvolutionL (E := E) hpq) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hr := (ENNReal.inv_one_add_inv_sub_inv_spec (Fact.out : 1 ≤ p) hpq).1
  have hr' := ENNReal.inv_one_add_inv_sub_inv_ne_top (Fact.out : 1 ≤ p) hq
  refine (continuousAt_of_norm_sub_le (V := Lp (E →L[ℝ] E) p (volume : Measure E))
    (W := Lp E q (volume : Measure E)) (T := oseenConvolutionL hpq) ?_
    (tendsto_eLpNorm_oseenKernel_sub (E := E) ht hr hr')).continuousWithinAt
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [oseenConvolutionL_of_pos hpq hs, oseenConvolutionL_of_pos hpq ht]
  exact MemLp.norm_convolutionLpL_sub_le _ _ _ _

end Operator

end TauCeti
