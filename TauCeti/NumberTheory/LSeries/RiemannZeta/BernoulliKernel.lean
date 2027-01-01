/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.MellinTransform.NormalizedContinuation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The Bernoulli kernel `t / (exp t - 1)`

The Bernoulli kernel `β(t) = t / (exp t - 1)` is the exponential generating function of the
Bernoulli numbers `B_n` (with `B₁ = -1/2`). Its expression has a removable singularity at `t = 0`;
we define it as the inverse of the divided difference `(exp t - 1) / t` of the exponential at
`0`, which is positive on all of `ℝ` and equals `1` at `0`. This gives one real analytic function
with `β(0) = 1`, so no case split on `t = 0` enters its analytic theory.

The kernel is the basic test function for the Mellin-transform approach to special values of the
Riemann zeta function: its Mellin transform is `Γ(s + 1) ζ(s + 1)` on `Re s > 0`, its derivatives
at `0` are the Bernoulli numbers, and its derivatives decay exponentially at `+∞`. Dividing the
Mellin transform by `Γ(s)` gives `s ζ(s + 1)`, whose removable singularity at `s = 0` has value
`1`; this normalized Mellin transform is entire.

## Main definitions

* `TauCeti.bernoulliKernel`: the function `t ↦ t / (exp t - 1)`, with value `1` at `0`.

## Main results

* `TauCeti.bernoulliKernel_of_ne_zero`, `TauCeti.bernoulliKernel_zero`: its values.
* `TauCeti.exp_sub_one_mul_bernoulliKernel`: `(exp t - 1) β(t) = t` for every real `t`.
* `TauCeti.bernoulliKernel_eq_bernoulliKernel_neg_sub`: the reflection identity.
* `TauCeti.one_sub_div_add_sq_sub_lt_bernoulliKernel`,
  `TauCeti.bernoulliKernel_lt_one_sub_div_add_sq_sub_add`: strict polynomial bounds for `t ≠ 0`.
* `TauCeti.analyticOnNhd_bernoulliKernel`: the kernel is real analytic on `ℝ`.
* `TauCeti.eq_bernoulliKernel_of_continuousAt`: it is the only extension of `t / (exp t - 1)`
  continuous at `0`.
* `TauCeti.iteratedDeriv_bernoulliKernel_zero`: `β⁽ⁿ⁾(0) = B_n`.
* `TauCeti.isBigO_iteratedDeriv_bernoulliKernel`: `β⁽ⁿ⁾(t) = O(exp (-c t))` as `t → ∞`, for every
  `c < 1`.
* `TauCeti.isSmoothExpDecay_bernoulliKernel`: the kernel satisfies the hypotheses of the
  normalized Mellin continuation.
* `TauCeti.mellin_bernoulliKernel`: `M(β, s) = Γ(s + 1) ζ(s + 1)` for `Re s > 0`.
* `TauCeti.bernoulliKernel_normalizedMellin`: `M(β, s) / Γ(s)` extends to an entire function
  equal to `s ζ(s + 1)` for `s ≠ 0` and to `1` at `s = 0`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory **4** (2025), 101–216, §2, Lemmas 2.6–2.7.
-/

public section

open Filter Asymptotics Polynomial
open scoped Topology

namespace TauCeti

/-- The Bernoulli kernel `t ↦ t / (exp t - 1)`, defined on all of `ℝ` as the inverse of the
divided difference `dslope exp 0` of the exponential at `0`, so that its value at `0` is `1`. -/
noncomputable def bernoulliKernel (t : ℝ) : ℝ :=
  (dslope Real.exp 0 t)⁻¹

theorem bernoulliKernel_def (t : ℝ) : bernoulliKernel t = (dslope Real.exp 0 t)⁻¹ := (rfl)

/-- The Bernoulli kernel has value `1` at its removable point. -/
@[simp]
theorem bernoulliKernel_zero : bernoulliKernel 0 = 1 := by
  simp [bernoulliKernel_def, dslope_same]

/-- Away from `0`, the Bernoulli kernel is `t / (exp t - 1)`. -/
theorem bernoulliKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    bernoulliKernel t = t / (Real.exp t - 1) := by
  rw [bernoulliKernel_def, dslope_of_ne _ ht, slope_def_field, Real.exp_zero, sub_zero, inv_div]

/-- The Bernoulli kernel as a piecewise expression. -/
theorem bernoulliKernel_eq_ite (t : ℝ) :
    bernoulliKernel t = if t = 0 then 1 else t / (Real.exp t - 1) := by
  split_ifs with ht
  · rw [ht, bernoulliKernel_zero]
  · exact bernoulliKernel_of_ne_zero ht

/-- The Bernoulli kernel is positive on all of `ℝ`. -/
theorem bernoulliKernel_pos (t : ℝ) : 0 < bernoulliKernel t :=
  inv_pos.2 (Real.dslope_exp_pos 0 t)

/-- The defining identity of the Bernoulli kernel, valid for every real `t`, including `0`. -/
@[simp]
theorem exp_sub_one_mul_bernoulliKernel (t : ℝ) : (Real.exp t - 1) * bernoulliKernel t = t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [bernoulliKernel_of_ne_zero ht, mul_div_cancel₀ _ (Real.exp_sub_one_ne_zero ht)]

/-- The Bernoulli kernel is real analytic on `ℝ`, including at its removable point `0`. -/
theorem analyticOnNhd_bernoulliKernel : AnalyticOnNhd ℝ bernoulliKernel Set.univ := fun t _ ↦
  ((analyticOnNhd_rexp (u := Set.univ)).dslope 0 t trivial).inv (Real.dslope_exp_pos 0 t).ne'

/-- The Bernoulli kernel is smooth, indeed real analytic (`n = ω`). -/
@[fun_prop]
theorem contDiff_bernoulliKernel {n : WithTop ℕ∞} : ContDiff ℝ n bernoulliKernel :=
  analyticOnNhd_bernoulliKernel.contDiff

/-- The Bernoulli kernel is continuous. -/
@[fun_prop]
theorem continuous_bernoulliKernel : Continuous bernoulliKernel :=
  (contDiff_bernoulliKernel (n := 0)).continuous

/-- The Bernoulli kernel is the only extension of `t ↦ t / (exp t - 1)` from `t ≠ 0` to `ℝ` that
is continuous at `0`. -/
theorem eq_bernoulliKernel_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (h : ∀ t, t ≠ 0 → g t = t / (Real.exp t - 1)) : g = bernoulliKernel := by
  have hne : ∀ t, t ≠ 0 → g t = bernoulliKernel t := fun t ht ↦
    (h t ht).trans (bernoulliKernel_of_ne_zero ht).symm
  funext t
  rcases eq_or_ne t 0 with rfl | ht
  · have h₁ : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h₁ ?_
    refine (continuous_bernoulliKernel.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hne t ht).symm
  · exact hne t ht

/-- The derivatives of the Bernoulli kernel at `0` are the Bernoulli numbers (with
`B₁ = -1/2`): `t / (exp t - 1)` is their exponential generating function. -/
@[simp]
theorem iteratedDeriv_bernoulliKernel_zero (n : ℕ) :
    iteratedDeriv n bernoulliKernel 0 = bernoulli n := by
  -- Differentiating `β(t) exp t = t + β(t)` `m + 1` times at `0` gives the recursion
  -- `∑_{i ≤ m} (m+1 choose i) β⁽ⁱ⁾(0) = [m = 0]` satisfied by the Bernoulli numbers.
  have hrec (m : ℕ) : ∑ i ∈ Finset.range (m + 1),
      ((m + 1).choose i : ℝ) * iteratedDeriv i bernoulliKernel 0 = if m + 1 = 1 then 1 else 0 := by
    have hfun : (fun t ↦ bernoulliKernel t * Real.exp t) = fun t ↦ t + bernoulliKernel t := by
      funext t
      linear_combination exp_sub_one_mul_bernoulliKernel t
    have h := congrArg (fun f ↦ iteratedDeriv (m + 1) f 0) hfun
    rw [iteratedDeriv_fun_mul contDiff_bernoulliKernel.contDiffAt Real.contDiff_exp.contDiffAt,
      iteratedDeriv_fun_add (f := fun t ↦ t) (g := bernoulliKernel) (by fun_prop)
        contDiff_bernoulliKernel.contDiffAt,
      iteratedDeriv_fun_id_zero, Finset.sum_range_succ] at h
    have hexp (k : ℕ) : iteratedDeriv k Real.exp 0 = 1 := by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    simp only [hexp, mul_one, Nat.choose_self, Nat.cast_one, one_mul] at h
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := hrec n
    have hB := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_bernoulli (n + 1))
    have hsum : ∑ i ∈ Finset.range n, ((n + 1).choose i : ℝ) * iteratedDeriv i bernoulliKernel 0 =
        ∑ i ∈ Finset.range n, ((n + 1).choose i : ℝ) * bernoulli i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi)]
    rw [Finset.sum_range_succ, hsum, Nat.choose_succ_self_right] at h
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hB
    apply mul_left_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0)
    push_cast at h hB
    split_ifs at h hB <;> push_cast at hB <;> linarith

/-! ### Reflection and polynomial bounds -/

/-- Reflection of the Bernoulli kernel: `β(t) = β(-t) - t` for every real `t`. -/
theorem bernoulliKernel_eq_bernoulliKernel_neg_sub (t : ℝ) :
    bernoulliKernel t = bernoulliKernel (-t) - t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 := exp_sub_one_mul_bernoulliKernel t
  have h2 := exp_sub_one_mul_bernoulliKernel (-t)
  have h3 : (Real.exp t - 1) * bernoulliKernel (-t) = t * Real.exp t := by
    rw [Real.exp_sub_one_eq_one_sub_exp_neg_mul t]
    linear_combination -Real.exp t * h2
  apply mul_left_cancel₀ (Real.exp_sub_one_ne_zero ht)
  rw [h1, mul_sub, h3]
  ring

-- auxExp2_(k+1) is the derivative of auxExp2_k, and likewise for auxExp3.
-- All functions except the last of each chain vanish at zero. On (0, ∞), auxExp2_5 is
-- negative and auxExp3_7 is positive; propagating these signs backwards gives both bounds.

private noncomputable def auxExp2_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720) - (1 + z / 2 + z ^ 2 / 12 - z ^ 4 / 720)

private noncomputable def auxExp2_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720) - (1 / 2 + z / 6
      - z ^ 3 / 180)

private noncomputable def auxExp2_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 720) - (1 / 6 - z ^ 2 / 60)

private noncomputable def auxExp2_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - z ^ 3 / 60 - z ^ 4 / 720) - (-z / 30)

private noncomputable def auxExp2_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 60 - z ^ 3 / 45 - z ^ 4 / 720) - (-1 / 30)

private noncomputable def auxExp2_5 (z : ℝ) : ℝ :=
  Real.exp z * (-z ^ 2 / 12 - z ^ 3 / 36 - z ^ 4 / 720) - (0)

private theorem hasDerivAt_auxExp2_0 (z : ℝ) :
    HasDerivAt auxExp2_0 (auxExp2_1 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_0 z := by unfold auxExp2_0; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_0 auxExp2_1
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_1 (z : ℝ) :
    HasDerivAt auxExp2_1 (auxExp2_2 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_1 z := by unfold auxExp2_1; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_1 auxExp2_2
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_2 (z : ℝ) :
    HasDerivAt auxExp2_2 (auxExp2_3 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_2 z := by unfold auxExp2_2; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_2 auxExp2_3
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_3 (z : ℝ) :
    HasDerivAt auxExp2_3 (auxExp2_4 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_3 z := by unfold auxExp2_3; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_3 auxExp2_4
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_4 (z : ℝ) :
    HasDerivAt auxExp2_4 (auxExp2_5 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_4 z := by unfold auxExp2_4; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_4 auxExp2_5
  simp (disch := fun_prop)
  ring

private noncomputable def auxExp3_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240) - (1 + z / 2 + z ^ 2 / 12
      - z ^ 4 / 720 + z ^ 6 / 30240)

private noncomputable def auxExp3_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720 + z ^ 5 / 5040
      + z ^ 6 / 30240) - (1 / 2 + z / 6 - z ^ 3 / 180 + z ^ 5 / 5040)

private noncomputable def auxExp3_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 2520 + z ^ 5 / 2520
      + z ^ 6 / 30240) - (1 / 6 - z ^ 2 / 60 + z ^ 4 / 1008)

private noncomputable def auxExp3_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - (4 * z ^ 3) / 315 + z ^ 4 / 630 + z ^ 5 / 1680
      + z ^ 6 / 30240) - (-z / 30 + z ^ 3 / 252)

private noncomputable def auxExp3_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 210 - (2 * z ^ 3) / 315 + (23 * z ^ 4) / 5040
      + z ^ 5 / 1260 + z ^ 6 / 30240) - (-1 / 30 + z ^ 2 / 84)

private noncomputable def auxExp3_5 (z : ℝ) : ℝ :=
  Real.exp z * (z / 42 - z ^ 2 / 42 + z ^ 3 / 84 + (43 * z ^ 4) / 5040 + z ^ 5 / 1008
      + z ^ 6 / 30240) - (z / 42)

private noncomputable def auxExp3_6 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 42 - z / 42 + z ^ 2 / 84 + (29 * z ^ 3) / 630 + (17 * z ^ 4) / 1260
      + z ^ 5 / 840 + z ^ 6 / 30240) - (1 / 42)

private noncomputable def auxExp3_7 (z : ℝ) : ℝ :=
  Real.exp z * ((3 * z ^ 2) / 20 + z ^ 3 / 10 + (7 * z ^ 4) / 360 + z ^ 5 / 720 + z ^ 6 / 30240)
      - (0)

private theorem hasDerivAt_auxExp3_0 (z : ℝ) :
    HasDerivAt auxExp3_0 (auxExp3_1 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_0 z := by unfold auxExp3_0; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_0 auxExp3_1
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_1 (z : ℝ) :
    HasDerivAt auxExp3_1 (auxExp3_2 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_1 z := by unfold auxExp3_1; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_1 auxExp3_2
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_2 (z : ℝ) :
    HasDerivAt auxExp3_2 (auxExp3_3 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_2 z := by unfold auxExp3_2; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_2 auxExp3_3
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_3 (z : ℝ) :
    HasDerivAt auxExp3_3 (auxExp3_4 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_3 z := by unfold auxExp3_3; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_3 auxExp3_4
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_4 (z : ℝ) :
    HasDerivAt auxExp3_4 (auxExp3_5 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_4 z := by unfold auxExp3_4; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_4 auxExp3_5
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_5 (z : ℝ) :
    HasDerivAt auxExp3_5 (auxExp3_6 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_5 z := by unfold auxExp3_5; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_5 auxExp3_6
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_6 (z : ℝ) :
    HasDerivAt auxExp3_6 (auxExp3_7 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_6 z := by unfold auxExp3_6; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_6 auxExp3_7
  simp (disch := fun_prop)
  ring

private theorem pos_of_zero_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : f 0 = 0) (hf' : ∀ y, 0 < y → 0 < f' y) : ∀ x, 0 < x → 0 < f x := by
  intro x hx
  have h := lt_of_hasDerivAt_pos hx (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => hf y) (fun y hy => hf' y hy.1)
  rwa [h0] at h

private theorem neg_of_zero_of_deriv_neg {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : f 0 = 0) (hf' : ∀ y, 0 < y → f' y < 0) : ∀ x, 0 < x → f x < 0 := by
  intro x hx
  have h := lt_of_hasDerivAt_neg hx (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => hf y) (fun y hy => hf' y hy.1)
  rwa [h0] at h

private theorem one_sub_div_add_sq_sub_lt_of_pos {z : ℝ} (hz : 0 < z) :
    1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 < z / (Real.exp z - 1) := by
  have h5 : ∀ t : ℝ, 0 < t → auxExp2_5 t < 0 := by
    intro t ht
    have hp : 0 < Real.exp t * (t ^ 4 / 720 + t ^ 3 / 36 + t ^ 2 / 12) := by positivity
    unfold auxExp2_5
    nlinarith
  have h4 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_4 (by norm_num [auxExp2_4]) h5
  have h3 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_3 (by norm_num [auxExp2_3]) h4
  have h2 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_2 (by norm_num [auxExp2_2]) h3
  have h1 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_1 (by norm_num [auxExp2_1]) h2
  have h0 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_0 (by norm_num [auxExp2_0]) h1
  have h := h0 z hz
  unfold auxExp2_0 at h
  rw [lt_div_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hz))]
  nlinarith

private theorem div_exp_sub_one_lt_of_pos {z : ℝ} (hz : 0 < z) :
    z / (Real.exp z - 1) < 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240 := by
  have k7 : ∀ t : ℝ, 0 < t → 0 < auxExp3_7 t := by
    intro t ht
    unfold auxExp3_7
    rw [sub_zero]
    positivity
  have k6 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_6 (by norm_num [auxExp3_6]) k7
  have k5 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_5 (by norm_num [auxExp3_5]) k6
  have k4 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_4 (by norm_num [auxExp3_4]) k5
  have k3 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_3 (by norm_num [auxExp3_3]) k4
  have k2 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_2 (by norm_num [auxExp3_2]) k3
  have k1 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_1 (by norm_num [auxExp3_1]) k2
  have k0 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_0 (by norm_num [auxExp3_0]) k1
  have k := k0 z hz
  unfold auxExp3_0 at k
  rw [div_lt_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hz))]
  nlinarith

/-- For every real `t ≠ 0`, the Bernoulli kernel satisfies
`1 - t / 2 + t ^ 2 / 12 - t ^ 4 / 720 < bernoulliKernel t`. -/
theorem one_sub_div_add_sq_sub_lt_bernoulliKernel {t : ℝ} (ht : t ≠ 0) :
    1 - t / 2 + t ^ 2 / 12 - t ^ 4 / 720 < bernoulliKernel t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h := one_sub_div_add_sq_sub_lt_of_pos (neg_pos.2 hneg)
    rw [bernoulliKernel_eq_bernoulliKernel_neg_sub t,
      bernoulliKernel_of_ne_zero (neg_ne_zero.2 ht)]
    nlinarith
  · rw [bernoulliKernel_of_ne_zero ht]
    exact one_sub_div_add_sq_sub_lt_of_pos hpos

/-- For every real `t ≠ 0`, the Bernoulli kernel satisfies
`bernoulliKernel t < 1 - t / 2 + t ^ 2 / 12 - t ^ 4 / 720 + t ^ 6 / 30240`. -/
theorem bernoulliKernel_lt_one_sub_div_add_sq_sub_add {t : ℝ} (ht : t ≠ 0) :
    bernoulliKernel t < 1 - t / 2 + t ^ 2 / 12 - t ^ 4 / 720 + t ^ 6 / 30240 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h := div_exp_sub_one_lt_of_pos (neg_pos.2 hneg)
    rw [bernoulliKernel_eq_bernoulliKernel_neg_sub t,
      bernoulliKernel_of_ne_zero (neg_ne_zero.2 ht)]
    nlinarith
  · rw [bernoulliKernel_of_ne_zero ht]
    exact div_exp_sub_one_lt_of_pos hpos

/-! ### Exponential decay of the derivatives -/

/-- The polynomial `D A = -(1 + X) (A + X A')`, chosen so that the derivative of `g A(g)` is
`g (D A)(g)` for `g = (exp t - 1)⁻¹`. -/
private noncomputable def derivPoly (A : ℝ[X]) : ℝ[X] :=
  -((1 + X) * (A + X * derivative A))

private theorem hasDerivAt_mul_eval_inv_exp_sub_one {t : ℝ} (ht : t ≠ 0) (A : ℝ[X]) :
    HasDerivAt (fun s ↦ (Real.exp s - 1)⁻¹ * A.eval (Real.exp s - 1)⁻¹)
      ((Real.exp t - 1)⁻¹ * (derivPoly A).eval (Real.exp t - 1)⁻¹) t := by
  have hg := Real.hasDerivAt_inv_exp_sub_one ht
  convert hg.fun_mul ((A.hasDerivAt _).comp t hg) using 1
  · simp only [Function.comp_def]
  · simp only [derivPoly, eval_neg, eval_mul, eval_add, eval_one, eval_X, Function.comp_apply]
    ring

/-- Away from `0`, the `n`-th derivative of the Bernoulli kernel has the form
`t g A(g) + g B(g)` for polynomials `A`, `B` and `g = (exp t - 1)⁻¹`. -/
private theorem exists_iteratedDeriv_bernoulliKernel_eq (n : ℕ) :
    ∃ A B : ℝ[X], ∀ t, 0 < t → iteratedDeriv n bernoulliKernel t =
      t * ((Real.exp t - 1)⁻¹ * A.eval (Real.exp t - 1)⁻¹) +
        (Real.exp t - 1)⁻¹ * B.eval (Real.exp t - 1)⁻¹ := by
  induction n with
  | zero =>
    refine ⟨1, 0, fun t ht ↦ ?_⟩
    simp [bernoulliKernel_of_ne_zero ht.ne', div_eq_mul_inv]
  | succ n ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨derivPoly A, A + derivPoly B, fun t ht ↦ ?_⟩
    have heq : iteratedDeriv n bernoulliKernel =ᶠ[𝓝 t] fun s ↦
        s * ((Real.exp s - 1)⁻¹ * A.eval (Real.exp s - 1)⁻¹) +
          (Real.exp s - 1)⁻¹ * B.eval (Real.exp s - 1)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using h s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    refine (((hasDerivAt_id t).mul (hasDerivAt_mul_eval_inv_exp_sub_one ht.ne' A)).add
      (hasDerivAt_mul_eval_inv_exp_sub_one ht.ne' B)).deriv.trans ?_
    simp only [id, eval_add]
    ring

/-- The functions `t g A(g) + g B(g)` decay like `exp (-c t)` for every `c < 1`. -/
private theorem isBigO_mul_eval_inv_exp_sub_one (A B : ℝ[X]) {c : ℝ} (hc : c < 1) :
    (fun t ↦ t * ((Real.exp t - 1)⁻¹ * A.eval (Real.exp t - 1)⁻¹) +
      (Real.exp t - 1)⁻¹ * B.eval (Real.exp t - 1)⁻¹) =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
  have hg : Tendsto (fun t ↦ (Real.exp t - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) Real.tendsto_exp_atTop)
  have hP (P : ℝ[X]) : (fun t ↦ (Real.exp t - 1)⁻¹ * P.eval (Real.exp t - 1)⁻¹) =O[atTop]
      fun t ↦ Real.exp (-t) := by
    have h1 : (fun t ↦ P.eval (Real.exp t - 1)⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) :=
      ((P.continuous.tendsto 0).comp hg).isBigO_one ℝ
    simpa using Real.isBigO_inv_exp_sub_one.mul h1
  -- `t exp (-t) = O(exp (-c t))` because `t = o(exp ((1 - c) t))`.
  have hlin : (fun t : ℝ ↦ t * Real.exp (-t)) =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 1 (sub_pos.2 hc)).isBigO.mul
      (isBigO_refl (fun t : ℝ ↦ Real.exp (-t)) atTop)
    refine h.congr (fun t ↦ by simp) fun t ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hexp : (fun t : ℝ ↦ Real.exp (-t)) =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    nlinarith
  exact (((isBigO_refl (fun t : ℝ ↦ t) atTop).mul (hP A)).trans hlin).add ((hP B).trans hexp)

/-- Every derivative of the Bernoulli kernel decays exponentially at `+∞`, with any rate
`c < 1`. The rate `1` itself is not attained, because of the polynomial factor `t`. -/
theorem isBigO_iteratedDeriv_bernoulliKernel (n : ℕ) {c : ℝ} (hc : c < 1) :
    iteratedDeriv n bernoulliKernel =O[atTop] fun t ↦ Real.exp (-(c * t)) := by
  obtain ⟨A, B, h⟩ := exists_iteratedDeriv_bernoulliKernel_eq n
  refine (isBigO_mul_eval_inv_exp_sub_one A B hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht using (h t ht).symm

/-- The Bernoulli kernel, as a complex function, is smooth with exponentially decaying derivatives
on `[0, ∞)`, so it has a normalized Mellin continuation. -/
theorem isSmoothExpDecay_bernoulliKernel : IsSmoothExpDecay fun t ↦ (bernoulliKernel t : ℂ) :=
  isSmoothExpDecay_ofReal_of_contDiff contDiff_bernoulliKernel fun n ↦ ⟨1 / 2, by norm_num,
    by simpa only [neg_mul] using isBigO_iteratedDeriv_bernoulliKernel n (c := 1 / 2) (by norm_num)⟩

/-! ### The Mellin transform -/

/-- The Mellin transform of the Bernoulli kernel is `Γ(s + 1) ζ(s + 1)` on `Re s > 0`. -/
theorem mellin_bernoulliKernel {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t ↦ (bernoulliKernel t : ℂ)) s = Complex.Gamma (s + 1) * riemannZeta (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  -- On `t > 0`, `β(t) = t ^ 1 • (exp t - 1)⁻¹`, so `M(β, s) = M((exp t - 1)⁻¹, s + 1)`, which is
  -- the Dirichlet series `Γ(s + 1) ∑_k (k + 1) ^ -(s + 1)` of the geometric expansion.
  have hcongr : mellin (fun t ↦ (bernoulliKernel t : ℂ)) s =
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • (((Real.exp t - 1)⁻¹ : ℝ) : ℂ)) s :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [bernoulliKernel_of_ne_zero (ne_of_gt ht), div_eq_mul_inv]
  -- The `p`-series `∑_k (k + 1) ^ -Re (s + 1)` converges since `Re (s + 1) > 1`.
  have hsum : Summable fun k : ℕ ↦ ‖(1 : ℂ)‖ / ((k : ℝ) + 1) ^ (s + 1).re := by
    have h1 : 1 < (s + 1).re := by simpa using hs
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 h1)).congr fun k ↦ ?_
    rw [norm_one, one_div, Nat.cast_succ]
  have h := hasSum_mellin (a := fun _ : ℕ ↦ (1 : ℂ)) (p := fun k : ℕ ↦ (k : ℝ) + 1)
    (F := fun t : ℝ ↦ (((Real.exp t - 1)⁻¹ : ℝ) : ℂ)) (fun k ↦ Or.inr (by positivity)) hs1
    (fun t ht ↦ by
      simpa only [Complex.ofRealCLM_apply, one_mul, neg_mul] using
        Complex.ofRealCLM.hasSum (Real.hasSum_exp_neg_nat_succ_mul ht))
    hsum
  rw [hcongr, mellin_cpow_smul, ← h.tsum_eq,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  push_cast
  ring

/-- The normalized Mellin transform `M(β, s) / Γ(s)` of the Bernoulli kernel extends to an
entire function, equal to `s ζ(s + 1)` for `s ≠ 0` and to `1` at the removable point `s = 0`
(the residue of `ζ` at `1`). The extension is `riemannZeta₁ (s + 1)`, where Mathlib's
`riemannZeta₁` is the entire completion of `(s - 1) ζ(s)`. -/
theorem bernoulliKernel_normalizedMellin :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 0 < s.re →
        F s = mellin (fun t ↦ (bernoulliKernel t : ℂ)) s / Complex.Gamma s) ∧
      (∀ s : ℂ, s ≠ 0 → F s = s * riemannZeta (s + 1)) ∧ F 0 = 1 := by
  have hF_ne (s : ℂ) (hs : s ≠ 0) : riemannZeta₁ (s + 1) = s * riemannZeta (s + 1) := by
    rw [riemannZeta_eq_inv_sub_mul (by simpa using hs), add_sub_cancel_right,
      mul_inv_cancel_left₀ hs]
  refine ⟨fun s ↦ riemannZeta₁ (s + 1),
    differentiable_riemannZeta₁.comp (differentiable_id.add_const 1), fun s hs ↦ ?_, hF_ne,
    by simp [riemannZeta₁_one]⟩
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  beta_reduce
  rw [hF_ne s hs0, mellin_bernoulliKernel hs, Complex.Gamma_add_one s hs0, mul_assoc,
    mul_div_assoc, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hs)]

end TauCeti
