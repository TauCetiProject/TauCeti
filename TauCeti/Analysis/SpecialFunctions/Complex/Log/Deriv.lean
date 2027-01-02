/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Topology.Algebra.Order.Group

/-!
# Derivatives of the complex logarithm

This file records the derivative of a logarithm with a scaled argument on its slit domain, the
holomorphy of the branch `log z₀ + log (t / z₀)` of the logarithm at `z₀ ≠ 0`, the
holomorphy of `f ∘ log` on a punctured set when `f` takes equal values at points with equal
exponentials, the first two derivatives of `u * log` on `Complex.slitPlane`, and the smoothness and
higher derivatives along the real parameter `t : ℝ` of the shifted principal complex logarithm
`t ↦ Complex.log ((t : ℂ) + z)` whenever `(u : ℂ) + z` lies in `Complex.slitPlane`.

## Main results

* `Complex.hasDerivAt_log_div_const`: the derivative of `w ↦ log (w / c)` is `z⁻¹` on the
  resulting slit domain.
* `Complex.contDiffAt_log_add_log_div`: the branch `t ↦ log z₀ + log (t / z₀)` of the logarithm
  is holomorphic at `z₀ ≠ 0`.
* `DifferentiableOn.comp_clog_of_exp_eq`: if `f` is holomorphic on `exp ⁻¹' s` and takes equal
  values at points with equal exponentials, then `f ∘ log` is holomorphic on `s` without `0`.
* `Complex.deriv_mul_log`, `Complex.deriv_deriv_mul_log`: at a point of `Complex.slitPlane`, the
  first two derivatives of `u * log` are `u' log + u / z` and `u'' log + 2 u' / z - u / z²`.
* `Complex.contDiffAt_log_ofReal_add`: arbitrary-order real smoothness of `t ↦ Complex.log (t + z)`
  at `u : ℝ` when `(u : ℂ) + z ∈ Complex.slitPlane`.
* `Complex.iteratedDeriv_log_ofReal_add`: for `k ≥ 1` and `(u : ℂ) + z ∈ Complex.slitPlane`,
  `iteratedDeriv k (fun t : ℝ ↦ Complex.log ((t : ℂ) + z)) u = (-1)^(k - 1) * (k - 1)! / (u + z)^k`.
* `HasDerivWithinAt.tendsto_clog_sub_clog`: for `f : ℝ → ℂ` with one-sided derivatives in the slit
  plane at `x`, the limit of `log (f (x + ε) - f x) - log (f x - f (x - ε))` as `ε → 0⁺`.
-/

public section

open Filter Topology
open scoped ContDiff Nat

namespace Complex

/-- The derivative of the logarithm of `z / c` is `z⁻¹` on the resulting slit domain. -/
theorem hasDerivAt_log_div_const (z : ℂ) {c : ℂ} (hz : z / c ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ log (w / c)) z⁻¹ z := by
  obtain ⟨hz0, hc⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hz)
  have h : HasDerivAt (fun w : ℂ ↦ w / c) (1 / c) z :=
    (hasDerivAt_id z).div_const c
  convert h.clog hz using 1
  field_simp [hc, hz0]

/-- The branch `t ↦ log z₀ + log (t / z₀)` of the logarithm is holomorphic, of every order, at
`z₀ ≠ 0`, even when `z₀` lies on the branch cut of the principal logarithm. It is a logarithm of
every `t ≠ 0` (`Complex.exp_log_add_log_div`). -/
theorem contDiffAt_log_add_log_div {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun t ↦ log z₀ + log (t / z₀)) z₀ :=
  contDiffAt_const.add <| (contDiffAt_log (by simp [hz₀])).comp z₀
    (contDiff_id.div_const z₀).contDiffAt

/-- **Descent along the exponential.** If `f` is holomorphic on `exp ⁻¹' s` and takes equal values
at points of this set with equal exponentials, then `z ↦ f (log z)` is holomorphic on `s` without
the origin, across the branch cut of the principal logarithm as well. -/
theorem _root_.DifferentiableOn.comp_clog_of_exp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {s : Set ℂ} (hf : DifferentiableOn ℂ f (exp ⁻¹' s))
    (h : ∀ ζ ζ', exp ζ ∈ s → exp ζ = exp ζ' → f ζ = f ζ') :
    DifferentiableOn ℂ (fun z ↦ f (Complex.log z)) (s \ {0}) := by
  rintro z₀ ⟨hz₀s, hz₀⟩
  -- near `z₀`, replace `log` by a branch that is holomorphic at `z₀`
  let L : ℂ → ℂ := fun z ↦ Complex.log z₀ + Complex.log (z / z₀)
  have hL : DifferentiableAt ℂ L z₀ :=
    (contDiffAt_log_add_log_div (n := 1) hz₀).differentiableAt one_ne_zero
  have hexp (z : ℂ) (hz : z ∈ s \ {0}) : exp (L z) = z := exp_log_add_log_div hz₀ hz.2
  have hmaps : Set.MapsTo L (s \ {0}) (exp ⁻¹' s) := fun z hz ↦ by
    rw [Set.mem_preimage, hexp z hz]
    exact hz.1
  have hcomp : DifferentiableWithinAt ℂ (f ∘ L) (s \ {0}) z₀ :=
    (hf (L z₀) (hmaps ⟨hz₀s, hz₀⟩)).comp z₀ hL.differentiableWithinAt hmaps
  have heq (z : ℂ) (hz : z ∈ s \ {0}) : f (Complex.log z) = (f ∘ L) z := by
    refine h _ _ ?_ (by rw [exp_log hz.2, hexp z hz])
    rw [exp_log hz.2]
    exact hz.1
  exact hcomp.congr heq (heq z₀ ⟨hz₀s, hz₀⟩)

/-- At a point `z` of the slit plane at which `u` is differentiable, the derivative of `u * log`
is `u' log + u / z`. -/
theorem deriv_mul_log {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z) (hz : z ∈ slitPlane) :
    deriv (fun y ↦ u y * log y) z = deriv u z * log z + u z * z⁻¹ :=
  (hu.hasDerivAt.mul (hasDerivAt_log hz)).deriv

/-- At a point `z` of the slit plane near which `u` is differentiable, and hence holomorphic, the
second derivative of `u * log` is `u'' log + 2 u' / z - u / z²`. -/
theorem deriv_deriv_mul_log {u : ℂ → ℂ} {z : ℂ} (hu : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ u y)
    (hz : z ∈ slitPlane) :
    deriv (deriv fun y ↦ u y * log y) z =
      deriv (deriv u) z * log z + 2 * deriv u z * z⁻¹ - u z * (z ^ 2)⁻¹ := by
  have hu' : DifferentiableAt ℂ (deriv u) z :=
    (analyticAt_iff_eventually_differentiableAt.2 hu).deriv.differentiableAt
  have hev : deriv (fun y ↦ u y * log y) =ᶠ[𝓝 z] fun y ↦ deriv u y * log y + u y * y⁻¹ :=
    (hu.and (isOpen_slitPlane.mem_nhds hz)).mono fun y hy ↦ deriv_mul_log hy.1 hy.2
  have hd := (hu'.hasDerivAt.fun_mul (hasDerivAt_log hz)).fun_add
    (hu.self_of_nhds.hasDerivAt.fun_mul (hasDerivAt_inv (slitPlane_ne_zero hz)))
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- For `(u : ℂ) + z ∈ Complex.slitPlane`, the shifted principal logarithm `t ↦ log (t + z)` is
smooth of arbitrary order at `u : ℝ`. -/
theorem contDiffAt_log_ofReal_add {u : ℝ} {z : ℂ} (h : (u : ℂ) + z ∈ slitPlane)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ log ((t : ℂ) + z)) u := by
  have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ (t : ℂ) + z) u :=
    ofRealCLM.contDiff.contDiffAt.add contDiffAt_const
  exact ((contDiffAt_log h).restrict_scalars ℝ).comp u hlin

/-- For `k ≥ 1` and `(u : ℂ) + z ∈ Complex.slitPlane`, the `k`-th derivative of `t ↦ log (t + z)`
at `u : ℝ` is `(-1) ^ (k - 1) * (k - 1)! / (u + z) ^ k`. -/
theorem iteratedDeriv_log_ofReal_add {k : ℕ} (hk : 1 ≤ k) {u : ℝ} {z : ℂ}
    (h : (u : ℂ) + z ∈ slitPlane) :
    iteratedDeriv k (fun t : ℝ ↦ log ((t : ℂ) + z)) u =
      (-1 : ℂ) ^ (k - 1) * ((k - 1)! : ℂ) / ((u : ℂ) + z) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hU : IsOpen {w : ℂ | w + z ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_id.add continuous_const)
  have hf : DifferentiableOn ℂ (fun w : ℂ ↦ log (w + z)) {w : ℂ | w + z ∈ slitPlane} :=
    fun w hw ↦ ((hasDerivAt_log hw).comp_add_const w z).differentiableAt.differentiableWithinAt
  simp only [hf.iteratedDeriv_comp_ofReal hU (m + 1) h, iteratedDeriv_comp_add_const,
    _root_.iteratedDeriv_succ_log h, Nat.add_sub_cancel]
  have hexp : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- If `f : ℝ → ℂ` has a left derivative `d₁` and a right derivative `d₂` at `x`, both in the slit
plane, then the logarithms of the increments of `f` over `[x, x + ε]` and `[x - ε, x]` differ by
`log d₂ - log d₁` in the limit `ε → 0⁺`. -/
theorem _root_.HasDerivWithinAt.tendsto_clog_sub_clog {f : ℝ → ℂ} {d₁ d₂ : ℂ} {x : ℝ}
    (h₁ : HasDerivWithinAt f d₁ (Set.Iio x) x) (h₂ : HasDerivWithinAt f d₂ (Set.Ioi x) x)
    (hd₁ : d₁ ∈ slitPlane) (hd₂ : d₂ ∈ slitPlane) :
    Tendsto (fun ε : ℝ ↦ log (f (x + ε) - f x) - log (f x - f (x - ε))) (𝓝[>] 0)
      (𝓝 (log d₂ - log d₁)) := by
  have hright : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (f (x + ε) - f x)) (𝓝[>] 0) (𝓝 d₂) := by
    simpa only [Function.comp_def, slope_def_module, add_sub_cancel_left] using
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 h₂).comp
        (TauCeti.tendsto_const_add_nhdsGT_zero x)
  have hleft : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (f x - f (x - ε))) (𝓝[>] 0) (𝓝 d₁) := by
    have hx : Tendsto (x - ·) (𝓝[>] 0) (𝓝[<] x) := by rw [Tendsto, map_subLeft_nhdsGT, sub_zero]
    simpa only [Function.comp_def, slope_def_module, sub_sub_cancel_left, inv_neg, neg_smul,
      ← smul_neg, neg_sub] using
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).1 h₁).comp hx
  have hlog {w : ℂ} {ε : ℝ} (hε : 0 < ε) (hw : ε⁻¹ • w ≠ 0) :
      log (ε⁻¹ • w) = log w - Real.log ε := by
    rw [real_smul, log_ofReal_mul (inv_pos.2 hε) (right_ne_zero_of_smul hw), Real.log_inv,
      ofReal_neg, neg_add_eq_sub]
  refine ((hright.clog hd₂).sub (hleft.clog hd₁)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hright.eventually_ne (slitPlane_ne_zero hd₂),
    hleft.eventually_ne (slitPlane_ne_zero hd₁)] with ε hε hne₂ hne₁
  rw [hlog hε hne₂, hlog hε hne₁, sub_sub_sub_cancel_right]

end Complex
