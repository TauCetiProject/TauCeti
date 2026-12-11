/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.SecondOrder.Comparison

/-!
# Existence and uniqueness for the second-order boundary value problem

For `L u = ε u'' + a u' + b u` (`TauCeti.bvpOperator`) we prove that the two-point boundary value
problem `L u = f` on `[0, 1]`, `u 0 = A₀`, `u 1 = A₁`, has exactly one `C²` solution when `ε > 0`
is small against a convection coefficient `a ≥ α > 0`.

## Main results

* `TauCeti.exists_contDiff_bvpOperator_eq`: for `ε ≠ 0` and continuous `a`, `b`, `f`, the
  equation `L u = f` has a solution on all of `ℝ`, of class `C²`, with any prescribed value and
  derivative at `0`. It is the first component of the solution of the first-order system
  `(u, u')' = M(t) (u, u') + (0, f/ε)`, given by the propagator `TauCeti.dysonSeriesLeft`.
* `TauCeti.eqOn_of_bvpOperator_eq_of_small`: for `0 ≤ ε ≤ α² / (2 (B + 1)²)`, `a ≥ α > 0` and
  `b ≤ B` on `(l, r)`, two functions continuous on `[l, r]` and `C²` on `(l, r)` with the same
  image under `L` on `(l, r)` and the same boundary values agree on `[l, r]`. For `ε > 0` this
  is the stability estimate `TauCeti.abs_le_of_convection_of_small` (or, when `B < 0`,
  `TauCeti.abs_le_of_convection`) with zero residual; for `ε = 0`, where the equation is
  `a u' + b u = 0`, it follows from the monotonicity of `e^{2 K x} u²` for `K = max B 0 / α`.
* `TauCeti.exists_bvp_solution_and_unique`: existence and uniqueness of a `C²` solution of the
  boundary value problem on `[0, 1]`, for `0 < ε ≤ α² / (2 (B + 1)²)`, continuous `a`, `b`,
  `f`, `a ≥ α > 0` and `b ≤ B` on `[0, 1]`. Existence is by shooting: with `p` the solution of
  `L p = f`, `p 0 = A₀`, `p' 0 = 0`, and `φ` the solution of `L φ = 0`, `φ 0 = 0`, `φ' 0 = 1`,
  uniqueness gives `φ 1 ≠ 0`, and `p + ((A₁ - p 1) / φ 1) φ` is the solution.

## References

H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
Differential Equations*, 2nd ed., Springer, 2008, Part I, the remark after Lemma 1.1, pp. 10-11,
where uniqueness and existence follow from the comparison principle under a sign condition on
the zeroth-order coefficient; here that condition is replaced by the smallness of `ε`. Their
operator has the opposite sign.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {ε : ℝ} {a b f : ℝ → ℝ}

/-- The coefficient path of the first-order system `(u, v)' = (v, -(b u + a v) / ε)`. -/
private noncomputable def bvpSystem (ε : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (-(b t / ε)) • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (-(a t / ε)) • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The action of `bvpSystem` on a state `(u, v)`. -/
private lemma bvpSystem_apply (t : ℝ) (p : ℝ × ℝ) :
    bvpSystem ε a b t p = (p.2, -(b t / ε) * p.1 + -(a t / ε) * p.2) := by
  simp [bvpSystem]

/-- The coefficient path is continuous for continuous `a` and `b`. -/
private lemma continuous_bvpSystem (ha : Continuous a) (hb : Continuous b) :
    Continuous (bvpSystem ε a b) :=
  (continuous_const.add ((hb.div_const ε).neg.smul continuous_const)).add
    ((ha.div_const ε).neg.smul continuous_const)

/-- **Initial value problems for `ε u'' + a u' + b u = f`.** For `ε ≠ 0` and continuous `a`, `b`,
`f`, and any `u₀`, `u₁`, there is a function `u`, of class `C²` on `ℝ`, with
`ε u'' + a u' + b u = f` on `ℝ`, `u 0 = u₀` and `u' 0 = u₁`. -/
theorem exists_contDiff_bvpOperator_eq (hε : ε ≠ 0) (ha : Continuous a) (hb : Continuous b)
    (hf : Continuous f) (u₀ u₁ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ x, bvpOperator ε a b u x = f x) ∧ u 0 = u₀ ∧
      deriv u 0 = u₁ := by
  set M := bvpSystem ε a b
  have hM : Continuous M := continuous_bvpSystem ha hb
  set F : ℝ → ℝ × ℝ := fun t ↦ (0, f t / ε)
  have hF : Continuous F := continuous_const.prodMk (hf.div_const ε)
  set y : ℝ → ℝ × ℝ := fun t ↦
    dysonSeriesLeft M t ((u₀, u₁) + ∫ s in 0..t, dysonSeries (-M) s (F s))
  have hy (t : ℝ) : HasDerivAt y (M t (y t) + F t) t :=
    hasDerivAt_dysonSeriesLeft_apply_add_integral hM hF _ t
  have h1 (t : ℝ) : HasDerivAt (fun t ↦ (y t).1) (y t).2 t := by
    refine ((hasFDerivAt_fst (p := y t)).comp_hasDerivAt t (hy t)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', Prod.fst_add, M, F, bvpSystem_apply, add_zero]
  have h2 (t : ℝ) :
      HasDerivAt (fun t ↦ (y t).2) ((f t - a t * (y t).2 - b t * (y t).1) / ε) t := by
    refine ((hasFDerivAt_snd (p := y t)).comp_hasDerivAt t (hy t)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd', Prod.snd_add, M, F, bvpSystem_apply]
    ring
  have hy0 : y 0 = (u₀, u₁) := by simp [y, dysonSeriesLeft_zero]
  have hc1 : Continuous fun t ↦ (y t).1 := continuous_iff_continuousAt.2 (h1 · |>.continuousAt)
  have hc2 : Continuous fun t ↦ (y t).2 := continuous_iff_continuousAt.2 (h2 · |>.continuousAt)
  have hd2 : Continuous fun t ↦ (f t - a t * (y t).2 - b t * (y t).1) / ε :=
    ((hf.sub (ha.mul hc2)).sub (hb.mul hc1)).div_const ε
  refine ⟨fun t ↦ (y t).1, ?_, fun x ↦ ?_, by simp [hy0], by rw [(h1 0).deriv, hy0]⟩
  · -- the orders `2` and `1` are written as `1 + 1` and `0 + 1` to peel off one derivative
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (h1 t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t ↦ (y t).1) = fun t ↦ (y t).2 from funext fun t ↦ (h1 t).deriv,
      contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (h2 t).differentiableAt, by rwa [funext fun t ↦ (h2 t).deriv]⟩
  · rw [bvpOperator_eq_of_hasDerivAt (.of_forall h1) (h2 x)]
    field_simp
    ring

/-- For `ε = 0`: a solution of `a w' + b w = 0` on `(l, r)`, with `a ≥ α > 0` and `b ≤ B`
there, continuous on `[l, r]` and vanishing at `r`, vanishes on `[l, r]`, since
`e^{2 K x} w²` with `K = max B 0 / α` is nondecreasing. -/
private lemma eqOn_zero_of_bvpOperator_zero_eq_zero {l r α B : ℝ} {w : ℝ → ℝ} (hα : 0 < α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, DifferentiableAt ℝ w x)
    (hL : ∀ x ∈ Ioo l r, bvpOperator 0 a b w x = 0) (hr : w r = 0) :
    ∀ x ∈ Icc l r, w x = 0 := by
  set K := max B 0 / α
  set g : ℝ → ℝ := fun x ↦ Real.exp (2 * K * x) * w x ^ 2
  have hd (x : ℝ) (hx : x ∈ Ioo l r) : HasDerivAt g
      (Real.exp (2 * K * x) * (2 * K) * w x ^ 2 + Real.exp (2 * K * x) *
        (2 * w x * deriv w x)) x := by
    have h := ((hasDerivAt_id x).const_mul (2 * K)).exp.mul ((hw' x hx).hasDerivAt.pow 2)
    exact h.congr_deriv (by simp)
  have hK : 0 ≤ K := div_nonneg (le_max_right _ _) hα.le
  have hmono : MonotoneOn g (Icc l r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc l r)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hw.pow 2)) (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Icc] at hx
    · exact (hd x hx).differentiableAt.differentiableWithinAt
    rw [(hd x hx).deriv]
    have hax := haα x hx
    have hb := (hbB x hx).trans (le_max_left B 0)
    have hKa : max B 0 ≤ K * a x := by
      calc max B 0 = K * α := (div_mul_cancel₀ _ hα.ne').symm
        _ ≤ K * a x := mul_le_mul_of_nonneg_left hax hK
    have h0 := hL x hx
    rw [bvpOperator_def, zero_mul, zero_add] at h0
    have hpos : 0 < a x := hα.trans_le hax
    have key : 0 ≤ a x * (K * w x ^ 2 + w x * deriv w x) := by
      rw [show a x * (K * w x ^ 2 + w x * deriv w x) = w x ^ 2 * (K * a x - b x) by
        linear_combination w x * h0]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    rw [show Real.exp (2 * K * x) * (2 * K) * w x ^ 2 + Real.exp (2 * K * x) *
      (2 * w x * deriv w x) = 2 * Real.exp (2 * K * x) * (K * w x ^ 2 + w x * deriv w x) by ring]
    exact mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right key hpos)
  intro x hx
  have hgx := hmono hx (right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
  simp only [g, hr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hgx
  have h2 : w x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hgx (Real.exp_pos _)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))

/-- A function continuous on `[l, r]`, `C²` on `(l, r)`, annihilated by `bvpOperator ε a b` on
`(l, r)` and vanishing at `l` and `r`, vanishes on `[l, r]`, under the hypotheses of
`TauCeti.eqOn_of_bvpOperator_eq_of_small`. -/
private lemma eqOn_zero_of_bvpOperator_eq_zero {l r α B : ℝ} {w : ℝ → ℝ} (hε : 0 ≤ ε)
    (hα : 0 < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x) (hL : ∀ x ∈ Ioo l r, bvpOperator ε a b w x = 0)
    (hl : w l = 0) (hr : w r = 0) : ∀ x ∈ Icc l r, w x = 0 := by
  rcases hε.eq_or_lt with rfl | hε
  · exact eqOn_zero_of_bvpOperator_zero_eq_zero hα haα hbB hw
      (fun x hx ↦ (hw' x hx).differentiableAt (by norm_num)) hL hr
  have hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ 0 := fun x hx ↦ by simp [hL x hx]
  intro x hx
  rw [← abs_nonpos_iff]
  rcases lt_or_ge B 0 with hB | hB
  · simpa [hl, hr] using abs_le_of_convection hε hα haα (fun y hy ↦ (hbB y hy).trans hB.le) hw
      hw' hR x hx
  rcases (hx.1.trans hx.2).eq_or_lt with hlr | hlr
  · rw [← hlr] at hx
    rw [show x = l from le_antisymm hx.2 hx.1, hl, abs_zero]
  simpa [hl, hr] using abs_le_of_convection_of_small hlr hε hα haα hB hbB hsmall hw hw' hR x hx

/-- **Uniqueness for the boundary value problem.** Let `0 ≤ ε ≤ α² / (2 (B + 1)²)`, with
`α > 0`, `a ≥ α` and `b ≤ B` on `(l, r)`. Two functions continuous on `[l, r]` and `C²` on
`(l, r)`, with the same image under `bvpOperator ε a b` on `(l, r)` and the same values at `l`
and `r`, agree on `[l, r]`. No continuity of `a` or `b` is needed. -/
theorem eqOn_of_bvpOperator_eq_of_small {l r α B : ℝ} {u₁ u₂ : ℝ → ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hu₁ : ContinuousOn u₁ (Icc l r))
    (hu₁' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u₁ x) (hu₂ : ContinuousOn u₂ (Icc l r))
    (hu₂' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u₂ x)
    (heq : ∀ x ∈ Ioo l r, bvpOperator ε a b u₁ x = bvpOperator ε a b u₂ x)
    (hl : u₁ l = u₂ l) (hr : u₁ r = u₂ r) : EqOn u₁ u₂ (Icc l r) := fun x hx ↦
  sub_eq_zero.1 <| eqOn_zero_of_bvpOperator_eq_zero (w := u₁ - u₂) hε hα haα hbB hsmall
    (hu₁.sub hu₂) (fun y hy ↦ (hu₁' y hy).sub (hu₂' y hy))
    (fun y hy ↦ by rw [bvpOperator_sub (hu₁' y hy) (hu₂' y hy), heq y hy, sub_self])
    (sub_eq_zero.2 hl) (sub_eq_zero.2 hr) x hx

/-- **Existence and uniqueness for the boundary value problem.** Let `0 < ε` and `α > 0`, let
`a`, `b`, `f` be continuous, with `a ≥ α` and `b ≤ B` on `[0, 1]`, and let
`ε ≤ α² / (2 (B + 1)²)`. Then `ε u'' + a u' + b u = f` on `[0, 1]`, `u 0 = A₀`, `u 1 = A₁` has a
solution of class `C²` on `ℝ`, and any two `C²` solutions agree on `[0, 1]`. -/
theorem exists_bvp_solution_and_unique {ε α B A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hε : 0 < ε)
    (hα : 0 < α) (ha : Continuous a) (hb : Continuous b) (hf : Continuous f)
    (haα : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ a x) (hbB : ∀ x ∈ Icc (0 : ℝ) 1, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) :
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ x ∈ Icc (0 : ℝ) 1, bvpOperator ε a b u x = f x) ∧
        u 0 = A₀ ∧ u 1 = A₁) ∧
      ∀ u₁ u₂ : ℝ → ℝ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
        (∀ x ∈ Icc (0 : ℝ) 1, bvpOperator ε a b u₁ x = f x) →
        (∀ x ∈ Icc (0 : ℝ) 1, bvpOperator ε a b u₂ x = f x) →
        u₁ 0 = u₂ 0 → u₁ 1 = u₂ 1 → ∀ x ∈ Icc (0 : ℝ) 1, u₁ x = u₂ x := by
  have huniq {u₁ u₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂)
      (heq : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u₁ x = bvpOperator ε a b u₂ x)
      (h0 : u₁ 0 = u₂ 0) (h1 : u₁ 1 = u₂ 1) : EqOn u₁ u₂ (Icc 0 1) :=
    eqOn_of_bvpOperator_eq_of_small hε.le hα (fun x hx ↦ haα x (Ioo_subset_Icc_self hx))
      (fun x hx ↦ hbB x (Ioo_subset_Icc_self hx)) hsmall h₁.continuous.continuousOn
      (fun _ _ ↦ h₁.contDiffAt) h₂.continuous.continuousOn (fun _ _ ↦ h₂.contDiffAt) heq h0 h1
  refine ⟨?_, fun u₁ u₂ h₁ h₂ e₁ e₂ h0 h1 x hx ↦ huniq h₁ h₂ (fun y hy ↦ by
    rw [e₁ y (Ioo_subset_Icc_self hy), e₂ y (Ioo_subset_Icc_self hy)]) h0 h1 hx⟩
  obtain ⟨p, hp, hpL, hp0, -⟩ := exists_contDiff_bvpOperator_eq hε.ne' ha hb hf A₀ 0
  obtain ⟨φ, hφ, hφL, hφ0, hφ1⟩ :=
    exists_contDiff_bvpOperator_eq (f := fun _ ↦ 0) hε.ne' ha hb continuous_const 0 1
  -- `φ 1 ≠ 0`: otherwise uniqueness gives `φ = 0` on `[0, 1]`, so `φ' 0 = 0`
  have hφne : φ 1 ≠ 0 := by
    intro h
    have hz : EqOn φ 0 (Icc 0 1) := huniq hφ contDiff_const
      (fun x _ ↦ by rw [hφL x, bvpOperator_zero]) hφ0 h
    have hd : HasDerivWithinAt φ 0 (Icc 0 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr hz hφ0
    have := (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      ((hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt) hd
    rw [hφ1] at this
    exact one_ne_zero this
  set c := (A₁ - p 1) / φ 1
  refine ⟨p + c • φ, hp.add (hφ.const_smul c), fun x _ ↦ ?_, ?_, ?_⟩
  · rw [bvpOperator_add (v := c • φ) hp.contDiffAt (hφ.const_smul c).contDiffAt,
      bvpOperator_const_smul,
      hpL, hφL, mul_zero, add_zero]
  · simp [hp0, hφ0]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    ring

end TauCeti
