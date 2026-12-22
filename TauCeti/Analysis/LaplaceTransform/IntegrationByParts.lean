/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.MeanValue.Exp
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.LaplaceTransform.Remainder
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Laplace integrals by integration by parts

Let `q : ℝ → E`, with values in a real Banach space, be `C^∞` within `[0, ∞)` at `0` (for
instance `C^∞` on `[0, ε)` for some `ε > 0`), and let `t ↦ e^{-σt} q(t)` be integrable on
`(0, ∞)` for some real `σ`. Then

`∫₀^∞ e^{-xt} q(t) dt ∼ ∑ x^{-k-1} q^{(k)}(0)`   as `x → +∞`

(DLMF 2.3.1–2.3.2), with one-sided derivatives at `0`. The remainder after `N` terms is the
Laplace integral of the Taylor remainder of `q`, which is `O(t^N)` at `0+`, so it is `O(x^{-N-1})`
by Watson's remainder bound `TauCeti.isBigO_integral_exp_neg_mul_smul`; the Taylor terms
integrate to `∫₀^∞ e^{-xt} t^k / k! dt = x^{-k-1}`.

If `q` is `C^n` on `[0, ∞)` and `‖q^{(n)}(t)‖ ≤ M e^{σt}` for `t > 0`, then `n` integrations by
parts give, for complex `s` with `Re s > max(0, σ)`, the error bound

`‖∫₀^∞ e^{-st} q(t) dt - ∑_{k<n} q^{(k)}(0) s^{-k-1}‖ ≤ M / (|s|ⁿ (Re s - σ))`

(DLMF 2.3.3, where `s = x` is real). DLMF takes `M = |q^{(n)}(0)|`, `q^{(n)}(0) ≠ 0`, and for
`σ` the number `σ_n = sup_{t>0} t⁻¹ log |q^{(n)}(t) / q^{(n)}(0)|`, the least `σ` for which the
hypothesis holds with that `M`; it also assumes `q` to be `C^∞`.

## Main results

* `TauCeti.integral_cexp_neg_mul_smul_eq_sum_add`: `n` integrations by parts in a Laplace
  integral, `L[q](s) = ∑_{k<n} s^{-k-1} q^{(k)}(0) + s^{-n} L[q^{(n)}](s)`, when the Laplace
  integrands `t ↦ e^{-st} q^{(k)}(t)`, `k ≤ n`, are integrable on `(0, ∞)` at `s ≠ 0` and
  `q^{(k)}` for `k < n` is right continuous at `0` and differentiable on `(0, ∞)`.
* `Asymptotics.hasAsymptoticExpansion_laplace_of_contDiffWithinAt`: the expansion (DLMF 2.3.2).
* `Asymptotics.norm_integral_cexp_neg_mul_smul_sub_sum_le`: the error bound (DLMF 2.3.3).

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/AsymptoticApproximations/Integrals/Parts.lean`
(`laplace_hasAsymptoticExpansion_of_contDiffOn`, `laplace_error_bound`), with the Laplace
integral identities of `DLMF/AlgebraicAnalytic/Transforms/Laplace.lean`
(`laplaceTransform_iteratedDeriv`). Here the integrations by parts use `TauCeti.hasLaplace_deriv`.

## References

* DLMF §2.3(i), <https://dlmf.nist.gov/2.3.i>.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Complex
open scoped Topology ContDiff Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Repeated integration by parts in a Laplace integral.** Let `s ≠ 0`, write `q^{(k)}` for the
`k`th derivative of `q` within `[0, ∞)`, and for every `k < n` let `q^{(k)}` be right continuous
at `0` and have derivative `q^{(k+1)}(t)` at every `t > 0`. Let the Laplace integrands
`t ↦ e^{-st} q^{(k)}(t)` be integrable on `(0, ∞)` for every `k ≤ n`. Then
`∫₀^∞ e^{-st} q(t) dt = ∑_{k<n} s^{-k-1} q^{(k)}(0) + s^{-n} ∫₀^∞ e^{-st} q^{(n)}(t) dt`.
The `n`th derivative may have an integrable singularity at `0`. The continuity and
differentiability hypotheses `hcont` and `hderiv` hold when `q` is `C^n` on `[0, ∞)`; the
integrability hypothesis `hint` does not follow from that, and
`Asymptotics.norm_integral_cexp_neg_mul_smul_sub_sum_le` derives it from an exponential bound on
the `n`th derivative. -/
theorem integral_cexp_neg_mul_smul_eq_sum_add {q : ℝ → E} {s : ℂ} {n : ℕ} (hs : s ≠ 0)
    (hcont : ∀ k < n, ContinuousWithinAt (iteratedDerivWithin k q (Ici 0)) (Ici 0) 0)
    (hderiv : ∀ k < n, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDerivWithin k q (Ici 0)) (iteratedDerivWithin (k + 1) q (Ici 0) t) t)
    (hint : ∀ k ≤ n, Integrable (fun t : ℝ => cexp (-s * t) • iteratedDerivWithin k q (Ici 0) t)
      (volume.restrict (Ioi 0))) :
    ∫ t in Ioi (0 : ℝ), cexp (-s * t) • q t =
      ∑ k ∈ range n, (s ^ (k + 1))⁻¹ • iteratedDerivWithin k q (Ici 0) 0 +
        (s ^ n)⁻¹ • ∫ t in Ioi (0 : ℝ), cexp (-s * t) • iteratedDerivWithin n q (Ici 0) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun k hk => hcont k (by omega)) (fun k hk => hderiv k (by omega))
      fun k hk => hint k (by omega)]
    -- one integration by parts: `L[q^{(n+1)}](s) = s L[q^{(n)}](s) - q^{(n)}(0)`
    have hL := hasLaplace_deriv (hcont n n.lt_succ_self) (hderiv n n.lt_succ_self)
      (hint n (by omega)).hasLaplace (hint (n + 1) le_rfl)
    have hs' : (s ^ (n + 1))⁻¹ * s = (s ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, inv_mul_cancel_right₀ hs]
    rw [hL.integral_eq, smul_sub, smul_smul, hs', sum_range_succ]
    abel

end TauCeti

namespace Asymptotics

open TauCeti

/-- **Laplace integrals by integration by parts** (DLMF 2.3.1–2.3.2). Let `q : ℝ → E`, with
values in a real Banach space, be `C^∞` within `[0, ∞)` at `0`, and let `t ↦ e^{-σt} q(t)` be
integrable on `(0, ∞)` for some real `σ`. Then `∫₀^∞ e^{-xt} q(t) dt ∼ ∑ x^{-k-1} q^{(k)}(0)` as
`x → +∞`, where `q^{(k)}(0)` is the `k`th derivative of `q` at `0` within `[0, ∞)`, in the sense
of `HasAsymptoticExpansion`: for every `N` the remainder after `N` terms is `O(x^{-N-1})`. The
hypothesis holds when `q` is `C^∞` on `[0, ε)` for some `ε > 0`. -/
theorem hasAsymptoticExpansion_laplace_of_contDiffWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ → E} {σ : ℝ}
    (hq : ContDiffWithinAt ℝ ∞ q (Ici 0) 0)
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0)) :
    HasAsymptoticExpansion atTop (fun k (x : ℝ) => (x ^ (k + 1))⁻¹)
      (fun k => iteratedDerivWithin k q (Ici 0) 0)
      fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • q t := by
  set d : ℕ → E := fun k => iteratedDerivWithin k q (Ici 0) 0
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ici 0] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  -- Taylor's theorem: the remainder `G` after `N` terms of the Taylor series is `O(t^N)` at `0+`
  set G : ℝ → E := fun t => q t - ∑ k ∈ range N, ((k ! : ℝ)⁻¹ * t ^ k) • d k
  have hT : G =O[𝓝[>] 0] fun t => t ^ (((N + 1 : ℕ) : ℝ) - 1) := by
    have hpow : (fun t : ℝ => t ^ (((N + 1 : ℕ) : ℝ) - 1)) = fun t => t ^ N := by
      ext t
      rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    rw [hpow]
    rcases N with _ | N
    · simpa [G] using (hq.continuousWithinAt.tendsto.mono_left hle).isBigO_one ℝ
    refine ((taylor_isBigO (convex_Ici 0) (n := N)
      (hq.of_le (mod_cast le_top))).mono hle).congr (fun t => ?_) fun t => by simp
    simp [taylor_within_apply, G, d]
  -- the remainder of the expansion is the Laplace integral of `G` (Watson's remainder bound)
  refine (isBigO_integral_exp_neg_mul_smul hT).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop σ, eventually_gt_atTop 0] with x hxσ hx
    have hI : IntegrableOn (fun t => Real.exp (-x * t) • q t) (Ioi 0) :=
      integrable_exp_neg_mul_smul_of_le hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => le_of_lt ht) hxσ
    -- the Laplace integral of the `k`th Taylor term is `x^{-k-1} q^{(k)}(0)`
    have hpoly (k : ℕ) : (fun t : ℝ => Real.exp (-x * t) • ((k ! : ℝ)⁻¹ * t ^ k) • d k) =
        fun t => ((k ! : ℝ)⁻¹ * (t ^ k * Real.exp (-(x * t)))) • d k := by
      ext t
      rw [smul_smul, neg_mul]
      congr 1
      ring
    have hk (k : ℕ) :
        IntegrableOn (fun t : ℝ => Real.exp (-x * t) • ((k ! : ℝ)⁻¹ * t ^ k) • d k) (Ioi 0) := by
      rw [hpoly]
      exact ((integrableOn_pow_mul_exp_neg_mul_Ioi k hx).const_mul _).smul_const (d k)
    have hk' (k : ℕ) :
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) • ((k ! : ℝ)⁻¹ * t ^ k) • d k =
          (x ^ (k + 1))⁻¹ • d k := by
      have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      rw [hpoly, integral_smul_const, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi k hx,
        inv_mul_eq_div, div_div_cancel_left₀ hk0]
    simp only [G, smul_sub, Finset.smul_sum]
    rw [integral_sub hI (integrable_finsetSum _ fun k _ => hk k),
      integral_finsetSum _ fun k _ => hk k]
    simp only [hk']
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, Real.rpow_natCast]

/-- **The error bound of integration by parts** (DLMF 2.3.3). Let `q` be `C^n` on `[0, ∞)` with
`‖q^{(n)}(t)‖ ≤ M e^{σt}` for `t > 0` (derivatives within `[0, ∞)`). Then for `Re s > 0` and
`Re s > σ` the remainder after `n` terms of the expansion of
`Asymptotics.hasAsymptoticExpansion_laplace_of_contDiffWithinAt` is bounded by
`‖∫₀^∞ e^{-st} q(t) dt - ∑_{k<n} s^{-k-1} q^{(k)}(0)‖ ≤ M / (|s|ⁿ (Re s - σ))`. DLMF's form is the
case of real `s = x`, with `M = ‖q^{(n)}(0)‖` and `σ` the least admissible rate `σ_n`. -/
theorem norm_integral_cexp_neg_mul_smul_sub_sum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {q : ℝ → E} {n : ℕ} {σ M : ℝ} {s : ℂ}
    (hq : ContDiffOn ℝ n q (Ici 0))
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖iteratedDerivWithin n q (Ici 0) t‖ ≤ M * Real.exp (σ * t))
    (hs : 0 < s.re) (hσs : σ < s.re) :
    ‖(∫ t in Ioi (0 : ℝ), cexp (-s * t) • q t) -
        ∑ k ∈ range n, (s ^ (k + 1))⁻¹ • iteratedDerivWithin k q (Ici 0) 0‖ ≤
      M / (‖s‖ ^ n * (s.re - σ)) := by
  -- by continuity of `q^{(n)}` on `[0, ∞)`, the bound also holds at `t = 0`
  have hb₀ : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin n q (Ici 0) t‖ ≤ M * Real.exp (σ * t) := by
    intro t ht
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
    · exact ContinuousWithinAt.closure_le (by simp)
        (((hq.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)) 0
          self_mem_Ici).mono Ioi_subset_Ici_self).norm
        (by fun_prop : Continuous fun t : ℝ => M * Real.exp (σ * t)).continuousWithinAt hb
    · exact hb t ht
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hb₀ 0 self_mem_Ici)
  -- a common rate `α` with `max σ 0 < α < Re s` for the lower derivatives
  obtain ⟨α, hσα, hα, hαs⟩ : ∃ α, σ ≤ α ∧ 0 < α ∧ α < s.re :=
    ⟨(max σ 0 + s.re) / 2, by linarith [le_max_left σ 0, le_max_right σ 0], by positivity,
      by linarith [max_lt hσs hs]⟩
  have hb' : ∀ t ∈ Ici (0 : ℝ), ‖iteratedDerivWithin n q (Ici 0) t‖ ≤
      M * Real.exp (α * (t - 0)) := fun t (ht : 0 ≤ t) => (hb₀ t ht).trans (by
        rw [sub_zero]
        gcongr)
  have hint (k : ℕ) (hk : k ≤ n) : Integrable
      (fun t : ℝ => cexp (-s * t) • iteratedDerivWithin k q (Ici 0) t)
      (volume.restrict (Ioi 0)) := by
    obtain ⟨C, hC⟩ := hq.exists_norm_iteratedDerivWithin_le_mul_exp hα hb' hk
    exact integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
      (((hq.continuousOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Ici 0)).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
        simpa using hC t ht.le) hαs
  have hL := norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp (c := 0)
    (ae_restrict_of_forall_mem measurableSet_Ioi hb) hσs
  rw [mul_zero, Real.exp_zero, mul_one] at hL
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  have hcont (k : ℕ) (hk : k < n) :
      ContinuousWithinAt (iteratedDerivWithin k q (Ici 0)) (Ici 0) 0 :=
    (hq.continuousOn_iteratedDerivWithin (mod_cast hk.le) (uniqueDiffOn_Ici 0)) 0 self_mem_Ici
  have hderiv (k : ℕ) (hk : k < n) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (iteratedDerivWithin k q (Ici 0)) (iteratedDerivWithin (k + 1) q (Ici 0) t) t :=
    hq.hasDerivAt_iteratedDerivWithin (mod_cast hk) (Ici_mem_nhds ht)
  rw [integral_cexp_neg_mul_smul_eq_sum_add hs₀ hcont hderiv hint, add_sub_cancel_left, norm_smul,
    norm_inv, norm_pow]
  calc (‖s‖ ^ n)⁻¹ * ‖∫ t in Ioi (0 : ℝ), cexp (-s * t) • iteratedDerivWithin n q (Ici 0) t‖
      ≤ (‖s‖ ^ n)⁻¹ * (M / (s.re - σ)) := by gcongr
    _ = M / (‖s‖ ^ n * (s.re - σ)) := by
        rw [inv_mul_eq_div, div_div, mul_comm (s.re - σ)]

end Asymptotics
