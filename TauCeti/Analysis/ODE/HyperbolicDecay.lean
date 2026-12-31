/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Exponential decay of trajectories converging to a hyperbolic zero

Let `ξ` be a path in a real inner product space with `ξ' = A ξ + o(ξ)` at `+∞`, for a continuous
linear map `A` with a Lyapunov form: a symmetric `S` with `c ‖v‖² ≤ ⟪S (A v), v⟫`, `c > 0`. In
finite dimension such an `A` is exactly a hyperbolic one. If `ξ` tends to `0`, then it does so
exponentially fast (`TauCeti.exists_isBigO_exp_atTop_of_hasLyapunovForm`). No spectral splitting,
and no bound on the solution other than its convergence, is needed. The same holds at `-∞`
(`TauCeti.exists_isBigO_exp_atBot_of_hasLyapunovForm`).

The case of interest is a solution of an equation `ξ' = g ξ` converging to a zero `0` of `g` at
which the derivative of `g` has a Lyapunov form
(`TauCeti.exists_isBigO_exp_atTop_of_hasFDerivAt_of_hasLyapunovForm` and its counterpart at `-∞`).

The proof uses the function `k = -⟪S ξ, ξ⟫`. It satisfies `k' ≤ -c ‖ξ‖²` eventually, so it decreases
to its limit `0` and is nonnegative, and then `k' ≤ -λ k` gives `k = O(e^{-λ s})`. Integrating
`k' ≤ -c ‖ξ‖²` bounds the integral of `‖ξ‖²` over `[s, s + 1]` by `k s / c`, and since
`‖ξ'‖ ≤ K ‖ξ‖` this bounds `‖ξ s‖²`.

## Main results

* `TauCeti.exists_isBigO_exp_atTop_of_hasLyapunovForm`,
  `TauCeti.exists_isBigO_exp_atBot_of_hasLyapunovForm`: exponential decay for `ξ' = A ξ + o(ξ)`.
* `TauCeti.exists_isBigO_exp_atTop_of_hasFDerivAt_of_hasLyapunovForm`,
  `TauCeti.exists_isBigO_exp_atBot_of_hasFDerivAt_of_hasLyapunovForm`: exponential decay of the
  solutions of an autonomous equation, together with their derivatives.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →L[ℝ] E} {ξ ξ' : ℝ → E}

/-- **A quadratic Lyapunov estimate bounds a decaying path.** Let `k ≥ 0` be differentiable with
`k' ≤ -c ‖ξ‖²` and let `‖ξ'‖ ≤ K ‖ξ‖` on `[s, s + 1]`. Then `‖ξ s‖² ≤ e^{2K} k s / c`. -/
private theorem norm_sq_le_of_hasDerivAt_le {c K s : ℝ} (hc : 0 < c) {k k' : ℝ → ℝ}
    (hξ : ∀ t ∈ Icc s (s + 1), HasDerivAt ξ (ξ' t) t)
    (hK : ∀ t ∈ Icc s (s + 1), ‖ξ' t‖ ≤ K * ‖ξ t‖)
    (hk : ∀ t ∈ Icc s (s + 1), HasDerivAt k (k' t) t)
    (hk' : ∀ t ∈ Icc s (s + 1), k' t ≤ -(c * ‖ξ t‖ ^ 2)) (hk0 : 0 ≤ k (s + 1)) :
    ‖ξ s‖ ^ 2 ≤ Real.exp (2 * K) / c * k s := by
  have hs : s ≤ s + 1 := by linarith
  have hcont : ContinuousOn (fun t ↦ ‖ξ t‖ ^ 2) (Icc s (s + 1)) := fun t ht ↦
    ((hξ t ht).continuousAt.norm.pow 2).continuousWithinAt
  have h : k (s + 1) - k s ≤ ∫ t in s..s + 1, -(c * ‖ξ t‖ ^ 2) :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs
      (fun t ht ↦ (hk t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hk t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (hcont.const_mul c).neg.integrableOn_Icc fun t ht ↦ hk' t (Ioo_subset_Icc_self ht)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc] at h
  have hI : ∫ t in Icc s (s + 1), ‖ξ t‖ ^ 2 ≤ k s / c := by
    rw [le_div_iff₀ hc]
    linarith
  calc ‖ξ s‖ ^ 2 ≤ Real.exp (2 * K) * ∫ t in Icc s (s + 1), ‖ξ t‖ ^ 2 :=
        norm_sq_le_exp_mul_setIntegral_norm_sq (fun t ht ↦ (hξ t ht).hasDerivWithinAt) hK
    _ ≤ Real.exp (2 * K) * (k s / c) := by gcongr
    _ = Real.exp (2 * K) / c * k s := by ring

/-- **The quadratic Lyapunov function of a path converging to a hyperbolic zero.** If
`ξ' = A ξ + o(ξ)` at `+∞`, where `A` has a Lyapunov form, and `ξ` tends to `0`, then eventually
minus the Lyapunov form at `ξ` is a function `k` with `0 ≤ k ≤ N ‖ξ‖²` and `k' ≤ -c ‖ξ‖²`. -/
private theorem exists_forall_hasDerivAt_le_neg_mul_norm_sq (hA : A.HasLyapunovForm)
    (hξ : ∀ᶠ s in atTop, HasDerivAt ξ (ξ' s) s)
    (hξ' : (fun s ↦ ξ' s - A (ξ s)) =o[atTop] ξ) (h0 : Tendsto ξ atTop (𝓝 0)) :
    ∃ c > 0, ∃ N > 0, ∃ T, ∃ k k' : ℝ → ℝ, ∀ s ∈ Ici T, HasDerivAt k (k' s) s ∧
      k' s ≤ -(c * ‖ξ s‖ ^ 2) ∧ 0 ≤ k s ∧ k s ≤ N * ‖ξ s‖ ^ 2 := by
  obtain ⟨S, hS, c, hc, hcS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.1 hA
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hξ.and ((S.isBigO_comp _ _).trans_isLittleO hξ' |>.bound
    (half_pos hc)))
  let k : ℝ → ℝ := fun s ↦ -⟪S (ξ s), ξ s⟫_ℝ
  let k' : ℝ → ℝ := fun s ↦ -(⟪S (ξ s), ξ' s⟫_ℝ + ⟪S (ξ' s), ξ s⟫_ℝ)
  have hk : ∀ s ∈ Ici T, HasDerivAt k (k' s) s := fun s hs ↦
    ((S.hasFDerivAt.comp_hasDerivAt s (hT s hs).1).inner ℝ (hT s hs).1).neg
  have hk' : ∀ s ∈ Ici T, k' s ≤ -(c * ‖ξ s‖ ^ 2) := fun s hs ↦ by
    have h1 : ⟪S (ξ s), ξ' s⟫_ℝ = ⟪S (ξ' s), ξ s⟫_ℝ := by
      rw [real_inner_comm]
      exact (hS (ξ' s) (ξ s)).symm
    have h2 : ⟪S (ξ' s), ξ s⟫_ℝ = ⟪S (A (ξ s)), ξ s⟫_ℝ + ⟪S (ξ' s - A (ξ s)), ξ s⟫_ℝ := by
      rw [← inner_add_left, ← map_add, add_sub_cancel]
    have h3 : |⟪S (ξ' s - A (ξ s)), ξ s⟫_ℝ| ≤ c / 2 * ‖ξ s‖ ^ 2 :=
      calc _ ≤ ‖S (ξ' s - A (ξ s))‖ * ‖ξ s‖ := abs_real_inner_le_norm _ _
        _ ≤ c / 2 * ‖ξ s‖ * ‖ξ s‖ := by gcongr; exact (hT s hs).2
        _ = _ := by ring
    simp only [k', h1]
    linarith [hcS (ξ s), (abs_le.1 h3).1]
  -- `k` decreases to `0`, so it is nonnegative.
  have hanti : AntitoneOn k (Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun s hs ↦ (hk s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hk s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ (hk s (interior_subset hs)).deriv ▸
      (hk' s (interior_subset hs)).trans (neg_nonpos.2 (by positivity))
  have hlim : Tendsto k atTop (𝓝 0) := by
    simpa [k, Function.comp_def] using (((S.continuous.tendsto 0).comp h0).inner (𝕜 := ℝ) h0).neg
  refine ⟨c, hc, ‖S‖ + 1, by positivity, T, k, k', fun s hs ↦ ⟨hk s hs, hk' s hs,
    le_of_tendsto hlim ((eventually_ge_atTop s).mono fun t ht ↦
      hanti hs (le_trans (mem_Ici.1 hs) ht) ht), ?_⟩⟩
  calc k s ≤ ‖S (ξ s)‖ * ‖ξ s‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖S‖ * ‖ξ s‖ * ‖ξ s‖ := by gcongr; exact S.le_opNorm _
    _ ≤ _ := by nlinarith [sq_nonneg ‖ξ s‖]

/-- **Exponential decay at a hyperbolic zero.** If `ξ' = A ξ + o(ξ)` at `+∞`, where `A` has a
Lyapunov form, and `ξ` tends to `0`, then `ξ = O(e^{-δ s})` for some `δ > 0`. -/
theorem exists_isBigO_exp_atTop_of_hasLyapunovForm (hA : A.HasLyapunovForm)
    (hξ : ∀ᶠ s in atTop, HasDerivAt ξ (ξ' s) s)
    (hξ' : (fun s ↦ ξ' s - A (ξ s)) =o[atTop] ξ) (h0 : Tendsto ξ atTop (𝓝 0)) :
    ∃ δ > 0, ξ =O[atTop] fun s ↦ Real.exp (-(δ * s)) := by
  obtain ⟨c, hc, N, hN, T, k, k', hk⟩ :=
    exists_forall_hasDerivAt_le_neg_mul_norm_sq hA hξ hξ' h0
  obtain ⟨C, -, hkC⟩ := exists_le_mul_exp_atTop_of_hasDerivAt_le_neg_mul (lam := c / N)
    (fun s hs ↦ (hk s hs).1) fun s hs ↦ (hk s hs).2.1.trans <| by
      rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hN]
      nlinarith [(hk s hs).2.2.2]
  obtain ⟨K, hK⟩ := (((A.isBigO_comp ξ atTop).add hξ'.isBigO).congr_left fun s ↦
    add_sub_cancel _ _).bound
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (hξ.and hK)
  refine ⟨c / N / 2, by positivity, IsBigO.of_norm_left (IsBigO.of_pow two_ne_zero
    (IsBigO.of_bound (Real.exp (2 * K) / c * C) ?_))⟩
  filter_upwards [hkC, eventually_ge_atTop T, eventually_ge_atTop T'] with s hsC hsT hsT'
  have hmem {t : ℝ} (ht : t ∈ Icc s (s + 1)) : t ∈ Ici T ∧ T' ≤ t :=
    ⟨hsT.trans ht.1, hsT'.trans ht.1⟩
  have h := norm_sq_le_of_hasDerivAt_le hc (fun t ht ↦ (hT' t (hmem ht).2).1)
    (fun t ht ↦ (hT' t (hmem ht).2).2) (fun t ht ↦ (hk t (hmem ht).1).1)
    (fun t ht ↦ (hk t (hmem ht).1).2.1)
    (hk _ (hmem (right_mem_Icc.2 (by linarith))).1).2.2.1
  have hexp : Real.exp (-(c / N / 2 * s)) ^ 2 = Real.exp (-(c / N * s)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [Pi.pow_apply, Pi.pow_apply, hexp, norm_pow, norm_norm, Real.norm_eq_abs, Real.abs_exp]
  calc ‖ξ s‖ ^ 2 ≤ Real.exp (2 * K) / c * k s := h
    _ ≤ Real.exp (2 * K) / c * (C * Real.exp (-(c / N * s))) := by gcongr
    _ = _ := by ring

/-- **Exponential decay at a hyperbolic zero, backwards in time.** If `ξ' = A ξ + o(ξ)` at `-∞`,
where `A` has a Lyapunov form, and `ξ` tends to `0`, then `ξ = O(e^{δ s})` for some `δ > 0`. -/
theorem exists_isBigO_exp_atBot_of_hasLyapunovForm (hA : A.HasLyapunovForm)
    (hξ : ∀ᶠ s in atBot, HasDerivAt ξ (ξ' s) s)
    (hξ' : (fun s ↦ ξ' s - A (ξ s)) =o[atBot] ξ) (h0 : Tendsto ξ atBot (𝓝 0)) :
    ∃ δ > 0, ξ =O[atBot] fun s ↦ Real.exp (δ * s) := by
  have hneg := tendsto_neg_atTop_atBot (G := ℝ)
  obtain ⟨δ, hδ, h⟩ := exists_isBigO_exp_atTop_of_hasLyapunovForm (ξ := fun s ↦ ξ (-s))
    (ξ' := fun s ↦ -ξ' (-s)) hA.neg
    ((hneg.eventually hξ).mono fun s hs ↦ by
      simpa [Function.comp_def] using hs.scomp s (hasDerivAt_neg s))
    ((hξ'.comp_tendsto hneg).neg_left.congr_left fun s ↦ by simp [neg_add_eq_sub])
    (h0.comp hneg)
  exact ⟨δ, hδ, (h.comp_tendsto tendsto_neg_atBot_atTop).congr (fun s ↦ by simp)
    fun s ↦ by simp⟩

variable {g : E → E}

/-- **Exponential decay of a solution of an autonomous equation.** If `ξ' = g ξ` near `+∞`, where
`g 0 = 0` and the derivative of `g` at `0` has a Lyapunov form, and if `ξ` tends to `0`, then `ξ`
and `g ∘ ξ`, which is the derivative of `ξ` near `+∞`, are `O(e^{-δ s})` for some `δ > 0`. -/
theorem exists_isBigO_exp_atTop_of_hasFDerivAt_of_hasLyapunovForm (hg : HasFDerivAt g A 0)
    (hg0 : g 0 = 0) (hA : A.HasLyapunovForm) (hξ : ∀ᶠ s in atTop, HasDerivAt ξ (g (ξ s)) s)
    (h0 : Tendsto ξ atTop (𝓝 0)) :
    ∃ δ > 0, (ξ =O[atTop] fun s ↦ Real.exp (-(δ * s))) ∧
      (fun s ↦ g (ξ s)) =O[atTop] fun s ↦ Real.exp (-(δ * s)) := by
  obtain ⟨δ, hδ, h⟩ := exists_isBigO_exp_atTop_of_hasLyapunovForm hA hξ
    (by simpa [Function.comp_def, hg0] using hg.isLittleO.comp_tendsto h0) h0
  exact ⟨δ, hδ, h, .trans (by simpa [Function.comp_def, hg0] using
    hg.isBigO_sub.comp_tendsto h0) h⟩

/-- **Exponential decay of a solution of an autonomous equation, backwards in time.** If
`ξ' = g ξ` near `-∞`, where `g 0 = 0` and the derivative of `g` at `0` has a Lyapunov form, and if
`ξ` tends to `0` at `-∞`, then `ξ` and `g ∘ ξ`, which is the derivative of `ξ` near `-∞`, are
`O(e^{δ s})` for some `δ > 0`. -/
theorem exists_isBigO_exp_atBot_of_hasFDerivAt_of_hasLyapunovForm (hg : HasFDerivAt g A 0)
    (hg0 : g 0 = 0) (hA : A.HasLyapunovForm) (hξ : ∀ᶠ s in atBot, HasDerivAt ξ (g (ξ s)) s)
    (h0 : Tendsto ξ atBot (𝓝 0)) :
    ∃ δ > 0, (ξ =O[atBot] fun s ↦ Real.exp (δ * s)) ∧
      (fun s ↦ g (ξ s)) =O[atBot] fun s ↦ Real.exp (δ * s) := by
  obtain ⟨δ, hδ, h⟩ := exists_isBigO_exp_atBot_of_hasLyapunovForm hA hξ
    (by simpa [Function.comp_def, hg0] using hg.isLittleO.comp_tendsto h0) h0
  exact ⟨δ, hδ, h, .trans (by simpa [Function.comp_def, hg0] using
    hg.isBigO_sub.comp_tendsto h0) h⟩

end TauCeti
