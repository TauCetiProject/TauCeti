/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.Adaptive.Residual
public import TauCeti.Analysis.ODE.OneStep.EulerPolygon
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation

/-!
# Residual certificates for the Euler and Heun methods

A step of a one-step method for `y' = f (t, y)` from the state `u` at time `t` gives a value at
time `t + h`. A *reconstruction* is a curve on `[t, t + h]` joining the two values. Its residual
`U' - f (·, U)` is computable, and a bound for it, a *residual envelope*, is what the meshwise
certificates of `TauCeti.Analysis.ODE.Adaptive.Residual` turn into a bound for the global error.
This file supplies residual envelopes for two methods.

* **Euler.** The reconstruction is the segment `U (t + s) = u + s • f t u`. If `f (t + s)` is
  `K`-Lipschitz and `‖f (t + s) u - f t u‖ ≤ M s`, its residual at `t + s` is at most
  `(M + K ‖f t u‖) s`, hence at most `(M + K ‖f t u‖) h` on the step.
* **Heun.** With the stages `k₁ = f t u` and `k₂ = f (t + h) (u + h • k₁)`, the reconstruction is
  the quadratic curve `U (t + s) = u + s • k₁ + (s² / (2 h)) • (k₂ - k₁)`. Its derivative
  `k₁ + (s / h) • (k₂ - k₁)` interpolates the two stages. The residual `r` vanishes at `s = 0` and
  is at most `K h ‖k₂ - k₁‖ / 2` at `s = h`, so if `r'` is `M`-Lipschitz, the remainder of linear
  interpolation gives
  `‖r s‖ ≤ (s / h) ‖r h‖ + M s (h - s) / 2 ≤ K h ‖k₂ - k₁‖ / 2 + M h² / 8`.
  If `f` is `C²` along the curve, with first and second derivatives bounded by `M₁` and `M₂`, and
  `‖k₂ - k₁‖ ≤ C h`, one can take `M = M₂ (1 + ‖k₁‖ + C h)² + M₁ C`.

The Euler envelope is of first order in `h` and the Heun envelope of second order: the Euler bound
at `s = h`, with its constant `M`, gives `‖k₂ - k₁‖ ≤ C h` for `C = M + K ‖k₁‖`.

## Main definitions

* `TauCeti.heunReconstruction u k₁ k₂ h`: the quadratic curve above, as a function of `s`.
* `TauCeti.heunStepResidual f t u h`: the residual of the reconstruction of a Heun step.

## Main results

* `TauCeti.norm_euler_residual_le`: the Euler envelope.
* `TauCeti.heunReconstruction_self_eq_add_smul_increment`: the reconstruction ends at the value of
  Heun's method.
* `TauCeti.norm_heunStepResidual_le_of_lipschitzOnWith`,
  `TauCeti.norm_heunStepResidual_le_add_of_lipschitzOnWith`: the pointwise and the uniform bound
  for the residual of a Heun step in terms of a Lipschitz constant of its derivative.
* `TauCeti.norm_heunStepResidual_le_of_contDiffAt`: the envelope for a `C²` field.
* `TauCeti.norm_sub_eulerPolygon_le_residualBudget`,
  `TauCeti.norm_sub_heunReconstruction_le_residualBudget`: the resulting a posteriori bounds for the
  distance between the exact solution and the reconstruction on a mesh.

## References

* H. Ranocha and J. Giesselmann, *Stability of step size control based on a posteriori error
  estimates*, arXiv:2307.12677v3, 2024, Section 2: residual indicators of continuous
  reconstructions.
-/

public section

open Function
open Set (Icc Ico Ici)
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t h s : ℝ} {u : E} {K : ℝ≥0}

/-! ### The Euler step -/

/-- **The Euler residual envelope.** Let `f (t + s)` be `K`-Lipschitz on a set containing `u` and
the point `u + s • f t u` of the Euler segment, and let `‖f (t + s) u - f t u‖ ≤ M s`. Then the
residual `f t u - f (t + s) (u + s • f t u)` of the Euler segment at time `t + s` is at most
`(M + K ‖f t u‖) s`. For `s = h` this bounds the difference of the two stages of Heun's method. -/
theorem norm_euler_residual_le {S : Set E} {M : ℝ} (hs : 0 ≤ s)
    (hf : LipschitzOnWith K (f (t + s)) S) (hu : u ∈ S) (hus : u + s • f t u ∈ S)
    (hM : ‖f (t + s) u - f t u‖ ≤ M * s) :
    ‖f t u - f (t + s) (u + s • f t u)‖ ≤ (M + K * ‖f t u‖) * s := by
  have hK := hf.norm_sub_le hu hus
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs] at hK
  calc ‖f t u - f (t + s) (u + s • f t u)‖
      ≤ ‖f t u - f (t + s) u‖ + ‖f (t + s) u - f (t + s) (u + s • f t u)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * s + K * (s * ‖f t u‖) := add_le_add (norm_sub_rev (f t u) _ ▸ hM) hK
    _ = (M + K * ‖f t u‖) * s := by ring

/-! ### The reconstruction of a Heun step -/

/-- The quadratic curve `s ↦ u + s • k₁ + (s² / (2 h)) • (k₂ - k₁)`. It starts at `u` and its
derivative `k₁ + (s / h) • (k₂ - k₁)` interpolates linearly between `k₁` at `s = 0` and `k₂` at
`s = h`. For the stages `k₁`, `k₂` of Heun's method it reconstructs a step of length `h`. -/
noncomputable def heunReconstruction (u k₁ k₂ : E) (h s : ℝ) : E :=
  u + s • k₁ + (s ^ 2 / (2 * h)) • (k₂ - k₁)

theorem heunReconstruction_def (u k₁ k₂ : E) (h s : ℝ) :
    heunReconstruction u k₁ k₂ h s = u + s • k₁ + (s ^ 2 / (2 * h)) • (k₂ - k₁) := (rfl)

/-- The reconstruction starts at `u`. -/
@[simp]
theorem heunReconstruction_zero (u k₁ k₂ : E) (h : ℝ) : heunReconstruction u k₁ k₂ h 0 = u := by
  simp [heunReconstruction_def]

/-- The reconstruction ends at `u + (h / 2) • (k₁ + k₂)`. -/
@[simp]
theorem heunReconstruction_self (u k₁ k₂ : E) (h : ℝ) :
    heunReconstruction u k₁ k₂ h h = u + (h / 2) • (k₁ + k₂) := by
  have hh : h ^ 2 / (2 * h) = h / 2 := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · field_simp
  rw [heunReconstruction_def, hh]
  module

/-- For the two stages of Heun's method, the reconstruction ends at the value of the method. -/
theorem heunReconstruction_self_eq_add_smul_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h h =
      u + h • ButcherTableau.heun.increment f t u h := by
  rw [heunReconstruction_self, ButcherTableau.heun_increment, smul_smul, mul_one_div]

/-- The derivative of the reconstruction interpolates linearly between `k₁` and `k₂`. -/
theorem hasDerivAt_heunReconstruction (u k₁ k₂ : E) (h s : ℝ) :
    HasDerivAt (heunReconstruction u k₁ k₂ h) (k₁ + (s / h) • (k₂ - k₁)) s := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * h)) (s / h) s :=
    ((hasDerivAt_pow 2 s).div_const (2 * h)).congr_deriv (by
      rw [Nat.cast_ofNat, pow_one, mul_div_mul_left _ _ two_ne_zero])
  rw [funext (heunReconstruction_def u k₁ k₂ h)]
  exact ((((hasDerivAt_id s).smul_const k₁).const_add u).add (h₁.smul_const (k₂ - k₁))).congr_deriv
    (by rw [one_smul])

/-- The residual `U' - f (·, U)`, at time `t + s`, of the reconstruction `U` of the step of length
`h` of Heun's method for the field `f` from the state `u` at time `t`. -/
noncomputable def heunStepResidual (f : ℝ → E → E) (t : ℝ) (u : E) (h s : ℝ) : E :=
  f t u + (s / h) • (f (t + h) (u + h • f t u) - f t u) -
    f (t + s) (heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s)

theorem heunStepResidual_def (f : ℝ → E → E) (t : ℝ) (u : E) (h s : ℝ) :
    heunStepResidual f t u h s = f t u + (s / h) • (f (t + h) (u + h • f t u) - f t u) -
      f (t + s) (heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s) := (rfl)

/-- The residual of a Heun step vanishes at the start of the step. -/
@[simp]
theorem heunStepResidual_zero (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunStepResidual f t u h 0 = 0 := by
  simp [heunStepResidual_def]

/-- The residual of a Heun step at the end of the step is at most `K h ‖k₂ - k₁‖ / 2`, for the two
stages `k₁` and `k₂`, if `f (t + h)` is `K`-Lipschitz on a set containing the Euler predictor and
the value of the method. -/
theorem norm_heunStepResidual_self_le {S : Set E} (hh : 0 ≤ h)
    (hf : LipschitzOnWith K (f (t + h)) S) (hpred : u + h • f t u ∈ S)
    (hend : u + h • ButcherTableau.heun.increment f t u h ∈ S) :
    ‖heunStepResidual f t u h h‖ ≤ K * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp
  have hK := hf.norm_sub_le hpred hend
  rw [← heunReconstruction_self_eq_add_smul_increment] at hK
  have hdiff : u + h • f t u -
      heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h h =
        -((h / 2) • (f (t + h) (u + h • f t u) - f t u)) := by
    rw [heunReconstruction_self]
    module
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hK
  rw [heunStepResidual_def, div_self hpos.ne', one_smul, add_sub_cancel]
  exact hK.trans_eq (by ring)

/-- **The residual of a Heun step, pointwise.** If the residual `r` of a Heun step has a derivative
`r'` within `[0, h]` that is `M`-Lipschitz there, in particular if `r` is `C²` with `‖r''‖ ≤ M`,
then `‖r s‖ ≤ (s / h) ‖r h‖ + M s (h - s) / 2` for `0 ≤ s ≤ h`. -/
theorem norm_heunStepResidual_le_of_lipschitzOnWith {r' : ℝ → E} {M : ℝ≥0}
    (hr : ∀ s ∈ Icc 0 h, HasDerivWithinAt (heunStepResidual f t u h) (r' s) (Icc 0 h) s)
    (hM : LipschitzOnWith M r' (Icc 0 h)) (hs : s ∈ Icc 0 h) :
    ‖heunStepResidual f t u h s‖ ≤
      s / h * ‖heunStepResidual f t u h h‖ + M * s * (h - s) / 2 := by
  have hint := norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hr hM le_rfl hs.1 hs.2
    (zero_add h).le
  simp only [zero_add, heunStepResidual_zero, sub_zero] at hint
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (le_of_eq ?_) hint)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 (hs.1.trans hs.2))]

/-- **The Heun residual envelope.** Let the residual of a Heun step have a derivative within
`[0, h]` that is `M`-Lipschitz there, and let `f (t + h)` be `K`-Lipschitz on a set containing the
Euler predictor and the value of the method. Then the residual is at most
`K h ‖k₂ - k₁‖ / 2 + M h² / 8` on the whole step, for the two stages `k₁` and `k₂`. -/
theorem norm_heunStepResidual_le_add_of_lipschitzOnWith {S : Set E} {r' : ℝ → E} {M : ℝ≥0}
    (hr : ∀ s ∈ Icc 0 h, HasDerivWithinAt (heunStepResidual f t u h) (r' s) (Icc 0 h) s)
    (hM : LipschitzOnWith M r' (Icc 0 h)) (hf : LipschitzOnWith K (f (t + h)) S)
    (hpred : u + h • f t u ∈ S) (hend : u + h • ButcherTableau.heun.increment f t u h ∈ S)
    (hs : s ∈ Icc 0 h) :
    ‖heunStepResidual f t u h s‖ ≤
      K * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 + M * h ^ 2 / 8 := by
  have hh : 0 ≤ h := hs.1.trans hs.2
  refine (norm_heunStepResidual_le_of_lipschitzOnWith hr hM hs).trans (add_le_add ?_ ?_)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hs.2 hh)).trans
      (norm_heunStepResidual_self_le hh hf hpred hend)
  · nlinarith [mul_nonneg M.coe_nonneg (sq_nonneg (h - 2 * s))]

/-! ### The Heun envelope for a twice continuously differentiable field -/

/-- If `f` is `C²` along the reconstruction of a Heun step, with first and second derivatives
bounded by `M₁` and `M₂`, and the stages satisfy `‖k₂ - k₁‖ ≤ C h`, then the residual of the step
has a derivative on `[0, h]` that is Lipschitz with constant `M₂ (1 + ‖k₁‖ + C h)² + M₁ C`. -/
theorem exists_hasDerivAt_heunStepResidual_lipschitzOnWith {M₁ M₂ C : ℝ}
    (hF : ∀ s ∈ Icc 0 h, ContDiffAt ℝ 2 (uncurry f)
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s))
    (hM₁ : ∀ s ∈ Icc 0 h, ‖fderiv ℝ (uncurry f)
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s)‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖fderiv ℝ (fderiv ℝ (uncurry f))
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s)‖ ≤ M₂)
    (hC : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ C * h) :
    ∃ r' : ℝ → E, (∀ s ∈ Icc 0 h, HasDerivAt (heunStepResidual f t u h) (r' s) s) ∧
      LipschitzOnWith (M₂ * (1 + ‖f t u‖ + C * h) ^ 2 + M₁ * C).toNNReal r' (Icc 0 h) := by
  set k₁ := f t u
  set Δ := f (t + h) (u + h • k₁) - k₁
  -- The lifted curve `γ`, its derivative `γ'`, and its constant second derivative `γ''`.
  set γ : ℝ → ℝ × E := fun s ↦ (t + s, heunReconstruction u k₁ (f (t + h) (u + h • k₁)) h s)
  set γ' : ℝ → ℝ × E := fun s ↦ (1, k₁ + (s / h) • Δ)
  set γ'' : ℝ × E := (0, h⁻¹ • Δ)
  have hγ (s : ℝ) : HasDerivAt γ (γ' s) s :=
    ((hasDerivAt_id s).const_add t).prodMk (hasDerivAt_heunReconstruction _ _ _ _ _)
  have hslope (s : ℝ) : HasDerivAt (fun s : ℝ ↦ k₁ + (s / h) • Δ) (h⁻¹ • Δ) s :=
    ((((hasDerivAt_id s).div_const h).smul_const Δ).const_add k₁).congr_deriv (by rw [one_div])
  have hγ' (s : ℝ) : HasDerivAt γ' γ'' s := (hasDerivAt_const s 1).prodMk (hslope s)
  have hcomp (s : ℝ) (hs : s ∈ Icc 0 h) :=
    (hF s hs).hasDerivAt_comp_and_fderiv_apply (.of_forall hγ) (hγ' s)
  have hres : heunStepResidual f t u h = fun s ↦ k₁ + (s / h) • Δ - uncurry f (γ s) :=
    funext (heunStepResidual_def f t u h)
  refine ⟨fun s ↦ h⁻¹ • Δ - fderiv ℝ (uncurry f) (γ s) (γ' s),
    fun s hs ↦ hres ▸ (hslope s).fun_sub (hcomp s hs).1.self_of_nhds, ?_⟩
  rcases le_or_gt h 0 with hh | hh
  · exact fun x hx y hy ↦ by simp [Set.subsingleton_Icc_of_ge hh hx hy]
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hC) hh
  have hγ''C : ‖γ''‖ ≤ C := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, norm_inv,
      Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh, mul_comm]
    exact hC
  have hγ'C (s : ℝ) (hs : s ∈ Icc 0 h) : ‖γ' s‖ ≤ 1 + ‖k₁‖ + C * h := by
    have hle : ‖k₁ + (s / h) • Δ‖ ≤ ‖k₁‖ + C * h := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hh.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hs.2 hh.le)).trans hC
    rw [Prod.norm_mk, norm_one]
    exact max_le (by linarith [norm_nonneg k₁, mul_nonneg hC₀ hh.le]) (by linarith)
  refine (convex_Icc 0 h).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun s hs ↦ ((hcomp s hs).2.const_sub (h⁻¹ • Δ)).hasDerivWithinAt) fun s hs ↦ ?_
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ?_
  have hD : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) (γ s) :=
    ((hF s hs).hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [norm_neg, fderiv_clm_apply_const_apply hD]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖fderiv ℝ (fderiv ℝ (uncurry f)) (γ s) (γ' s) (γ' s)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (uncurry f)) (γ s)‖ * ‖γ' s‖ * ‖γ' s‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ = ‖fderiv ℝ (fderiv ℝ (uncurry f)) (γ s)‖ * ‖γ' s‖ ^ 2 := by ring
      _ ≤ M₂ * (1 + ‖k₁‖ + C * h) ^ 2 :=
          mul_le_mul (hM₂ s hs) (pow_le_pow_left₀ (norm_nonneg _) (hγ'C s hs) 2) (sq_nonneg _)
            ((ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ s hs))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hM₁ s hs) hγ''C (norm_nonneg _) ((norm_nonneg _).trans (hM₁ s hs)))

/-- **The Heun residual envelope for a `C²` field.** Let `f` be `C²` along the reconstruction of a
Heun step, with first and second derivatives bounded by `M₁` and `M₂` there, let the two stages
satisfy `‖k₂ - k₁‖ ≤ C h`, and let `f (t + h)` be `K`-Lipschitz on a set containing the Euler
predictor and the value of the method. Then the residual of the step is at most
`K h ‖k₂ - k₁‖ / 2 + (M₂ (1 + ‖k₁‖ + C h)² + M₁ C) h² / 8`. -/
theorem norm_heunStepResidual_le_of_contDiffAt {S : Set E} {M₁ M₂ C : ℝ}
    (hF : ∀ s ∈ Icc 0 h, ContDiffAt ℝ 2 (uncurry f)
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s))
    (hM₁ : ∀ s ∈ Icc 0 h, ‖fderiv ℝ (uncurry f)
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s)‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖fderiv ℝ (fderiv ℝ (uncurry f))
      (t + s, heunReconstruction u (f t u) (f (t + h) (u + h • f t u)) h s)‖ ≤ M₂)
    (hC : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ C * h)
    (hf : LipschitzOnWith K (f (t + h)) S) (hpred : u + h • f t u ∈ S)
    (hend : u + h • ButcherTableau.heun.increment f t u h ∈ S) (hs : s ∈ Icc 0 h) :
    ‖heunStepResidual f t u h s‖ ≤ K * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 +
      (M₂ * (1 + ‖f t u‖ + C * h) ^ 2 + M₁ * C) * h ^ 2 / 8 := by
  rcases (hs.1.trans hs.2).eq_or_lt with rfl | hh
  · simp [le_antisymm hs.2 hs.1]
  obtain ⟨r', hr, hM⟩ :=
    exists_hasDerivAt_heunStepResidual_lipschitzOnWith hF hM₁ hM₂ hC
  have hnonneg : 0 ≤ M₂ * (1 + ‖f t u‖ + C * h) ^ 2 + M₁ * C :=
    add_nonneg (mul_nonneg ((ContinuousLinearMap.opNorm_nonneg _).trans (hM₂ s hs)) (sq_nonneg _))
      (mul_nonneg ((norm_nonneg _).trans (hM₁ s hs))
        (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hC) hh))
  have := norm_heunStepResidual_le_add_of_lipschitzOnWith
    (fun s hs ↦ (hr s hs).hasDerivWithinAt) hM hf hpred hend hs
  rwa [Real.coe_toNNReal _ hnonneg] at this

/-- For the field `f t u = t` the reconstruction of a Heun step is exact. -/
example (t u h : ℝ) (hh : h ≠ 0) (s : ℝ) : heunStepResidual (fun t _ ↦ t) t u h s = 0 := by
  simp only [heunStepResidual_def, smul_eq_mul]
  field_simp
  ring

/-- For the field `f t u = u` and the initial state `1`, the residual of a Heun step is `-s² / 2`,
so for `h > 0` its largest norm on the step is `h² / 2`, attained at the end. -/
example (t h : ℝ) (hh : h ≠ 0) (s : ℝ) :
    heunStepResidual (fun _ u ↦ u) t (1 : ℝ) h s = -s ^ 2 / 2 := by
  simp only [heunStepResidual_def, heunReconstruction_def, smul_eq_mul]
  field_simp
  ring

/-! ### Global error bounds on a mesh -/

variable {y : ℝ → E} {y₀ : E} {S : ℝ → Set E} {a δ : ℝ} {N : ℕ}

/-- **A posteriori error bound for Euler's method.** Let `y` solve `y' = f (t, y)` on `[a, t_N]`,
for the nodes `t_n = meshNode a h n` of a mesh with nonnegative steps, and let `Y n` be the Euler
values started at `y₀`, with `‖y a - y₀‖ ≤ δ`. Suppose that on `[t_n, t_(n+1))` the field `f t` is
`K`-Lipschitz on a set `S t` containing `y t`, the Euler value `Y n` and the Euler polygon, and that
`‖f (t_n + s) (Y n) - f t_n (Y n)‖ ≤ M n s` for `0 ≤ s < h n`. Then the distance between `y` and the
Euler polygon on `[a, t_N]` is at most the residual budget of the envelopes
`(M n + K ‖f t_n (Y n)‖) h n`. For a field that is `K`-Lipschitz on the whole space, take
`S t = univ`. -/
theorem norm_sub_eulerPolygon_le_residualBudget {h M : ℕ → ℝ} (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hYS : ∀ n < N, ∀ t ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      oneStepSeq (fun r u _ ↦ f r u) a h y₀ n ∈ S t)
    (hUS : ∀ t ∈ Ico a (meshNode a h N), eulerPolygon f a h y₀ N t ∈ S t)
    (hM : ∀ n < N, ∀ s ∈ Ico 0 (h n),
      ‖f (meshNode a h n + s) (oneStepSeq (fun r u _ ↦ f r u) a h y₀ n) -
        f (meshNode a h n) (oneStepSeq (fun r u _ ↦ f r u) a h y₀ n)‖ ≤ M n * s)
    (hinit : ‖y a - y₀‖ ≤ δ) (ht : t ∈ Icc a (meshNode a h N)) :
    ‖y t - eulerPolygon f a h y₀ N t‖ ≤ residualBudget δ K h (fun n ↦
      (M n + K * ‖f (meshNode a h n) (oneStepSeq (fun r u _ ↦ f r u) a h y₀ n)‖) * h n) N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · obtain rfl : t = a := le_antisymm (by simpa using ht.2) ht.1
    simpa using hinit
  obtain ⟨n, hn, htn⟩ := exists_mem_Icc_meshNode hN ht
  set Y := oneStepSeq (fun r u _ ↦ f r u) a h y₀
  -- On each interval the polygon is the Euler segment.
  have hU (n : ℕ) (hn : n < N) (t : ℝ) (ht : t ∈ Icc (meshNode a h n) (meshNode a h (n + 1))) :
      eulerPolygon f a h y₀ N t = Y n + (t - meshNode a h n) • f (meshNode a h n) (Y n) :=
    eulerPolygon_of_mem_Icc hh hn ht
  have hIco (n : ℕ) (hn : n < N) (t : ℝ) (ht : t ∈ Ico (meshNode a h n) (meshNode a h (n + 1))) :
      t ∈ Ico a (meshNode a h N) :=
    ⟨(self_le_meshNode hh hn.le).trans ht.1, ht.2.trans_le (meshNode_le_meshNode_of_le hh hn)⟩
  have hder (n : ℕ) (t : ℝ) :
      HasDerivAt (fun t ↦ Y n + (t - meshNode a h n) • f (meshNode a h n) (Y n))
        (f (meshNode a h n) (Y n)) t :=
    ((((hasDerivAt_id t).sub_const _).smul_const _).const_add _).congr_deriv (one_smul _ _)
  rw [hU n hn t htn]
  refine norm_sub_le_residualBudget_of_mem hh hf hy hy' hyS
    (U := fun n t ↦ Y n + (t - meshNode a h n) • f (meshNode a h n) (Y n))
    (U' := fun n _ ↦ f (meshNode a h n) (Y n))
    (fun n _ ↦ (continuous_iff_continuousAt.2 fun t ↦ (hder n t).continuousAt).continuousOn)
    (fun n _ t _ ↦ (hder n t).hasDerivWithinAt) (fun n hn t ht ↦ ?_)
    (fun n hn t ht ↦ hU n hn t (Set.Ico_subset_Icc_self ht) ▸ hUS t (hIco n hn t ht))
    (fun n _ ↦ by simp [Y]) (by simpa [Y] using hinit) n hn t htn
  -- The residual bound on the `n`-th interval, at time `t_n + s`.
  obtain ⟨s, rfl⟩ : ∃ s, t = meshNode a h n + s := ⟨t - meshNode a h n, by ring⟩
  have hs : s ∈ Ico 0 (h n) := by simpa using ht
  have hhn : 0 < h n := hs.1.trans_lt hs.2
  have hUt := hUS _ (hIco n hn _ ht)
  rw [hU n hn _ (Set.Ico_subset_Icc_self ht)] at hUt
  have hMn : 0 ≤ M n := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hM n hn (h n / 2) ⟨by positivity, half_lt_self hhn⟩)) (by positivity)
  simp only [add_sub_cancel_left] at hUt ⊢
  exact (norm_euler_residual_le hs.1 (hf _ (hIco n hn _ ht)) (hYS n hn _ ht) hUt
    (hM n hn s hs)).trans (mul_le_mul_of_nonneg_left hs.2.le (by positivity))

/-- **A posteriori error bound for Heun's method.** Let `y` solve `y' = f (t, y)` on `[a, t_N]`,
for the nodes `t_n = meshNode a h n` of a mesh with nonnegative steps, and let `Y n` be the values
of Heun's method, with `‖y a - Y 0‖ ≤ δ`. Suppose that on `[t_n, t_(n+1))` the field `f t` is
`K`-Lipschitz on a set `S t` containing `y t` and the reconstruction of the step, and that the
residual of the step is at most `ε n`, for instance by
`TauCeti.norm_heunStepResidual_le_of_contDiffAt`. Then on every interval the distance between `y`
and the reconstruction is at most the residual budget of the `ε n`. For a field that is
`K`-Lipschitz on the whole space, take `S t = univ`. -/
theorem norm_sub_heunReconstruction_le_residualBudget {h ε : ℕ → ℝ} {Y : ℕ → E}
    (hY : ∀ n < N,
      Y (n + 1) = Y n + h n • ButcherTableau.heun.increment f (meshNode a h n) (Y n) (h n))
    (hh : ∀ n < N, 0 ≤ h n)
    (hf : ∀ t ∈ Ico a (meshNode a h N), LipschitzOnWith K (f t) (S t))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ t ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f t (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ico a (meshNode a h N), y t ∈ S t)
    (hUS : ∀ n < N, ∀ s ∈ Ico 0 (h n), heunReconstruction (Y n) (f (meshNode a h n) (Y n))
      (f (meshNode a h n + h n) (Y n + h n • f (meshNode a h n) (Y n))) (h n) s ∈
        S (meshNode a h n + s))
    (hε : ∀ n < N, ∀ s ∈ Ico 0 (h n),
      ‖heunStepResidual f (meshNode a h n) (Y n) (h n) s‖ ≤ ε n)
    (hinit : ‖y a - Y 0‖ ≤ δ) :
    ∀ n < N, ∀ s ∈ Icc 0 (h n),
      ‖y (meshNode a h n + s) - heunReconstruction (Y n) (f (meshNode a h n) (Y n))
        (f (meshNode a h n + h n) (Y n + h n • f (meshNode a h n) (Y n))) (h n) s‖ ≤
          residualBudget δ K h ε N := by
  set V : ℕ → ℝ → E := fun n ↦ heunReconstruction (Y n) (f (meshNode a h n) (Y n))
    (f (meshNode a h n + h n) (Y n + h n • f (meshNode a h n) (Y n))) (h n)
  have hder (n : ℕ) (t : ℝ) := (hasDerivAt_heunReconstruction (Y n) (f (meshNode a h n) (Y n))
    (f (meshNode a h n + h n) (Y n + h n • f (meshNode a h n) (Y n))) (h n)
    (t - meshNode a h n)).comp_sub_const t (meshNode a h n)
  have hmem {n : ℕ} {t : ℝ} (ht : t ∈ Ico (meshNode a h n) (meshNode a h (n + 1))) :
      t - meshNode a h n ∈ Ico 0 (h n) := by
    rw [meshNode_succ] at ht
    exact ⟨sub_nonneg.2 ht.1, sub_lt_iff_lt_add'.2 ht.2⟩
  intro n hn s hs
  have key := norm_sub_le_residualBudget_of_mem hh hf hy hy' hyS
    (U := fun n t ↦ V n (t - meshNode a h n)) (ε := ε) (δ := δ)
    (fun n _ ↦ (continuous_iff_continuousAt.2 fun t ↦ (hder n t).continuousAt).continuousOn)
    (fun n _ t _ ↦ (hder n t).hasDerivWithinAt)
    (fun n hn t ht ↦ by simpa [heunStepResidual_def] using hε n hn _ (hmem ht))
    (fun n hn t ht ↦ by simpa using hUS n hn _ (hmem ht))
    (fun n hn ↦ by
      simp only [V, sub_self, heunReconstruction_zero, meshNode_succ, add_sub_cancel_left,
        heunReconstruction_self_eq_add_smul_increment, hY n (n.lt_succ_self.trans hn)])
    (by simpa [V] using hinit) n hn (meshNode a h n + s) (by simpa using hs)
  simpa using key

end TauCeti
