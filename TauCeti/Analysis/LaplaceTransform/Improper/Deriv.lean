/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Calculus.Deriv.Endpoint
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Improper.Primitive
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The improper Laplace transform of a derivative

Let `g 0, …, g n : ℝ → E` be functions on `(0, ∞)` with values in a complex Banach space such that
each `g k` with `k < n` is a primitive of `g (k + 1)`:

`g k t = g k u + ∫_u^t g (k + 1)` for `0 < u ≤ t`.

So `g k` is the `k`-th derivative of `g 0` in a generalized sense, which asks for no
differentiability at any point. Suppose that the Laplace integral of the last function `g n`
converges at a point `s` with `Re s > 0`, possibly only as an improper integral. Then the limits
`c k = g k (0+)` exist for `k < n`, the improper Laplace integrals of all the `g k` converge at `s`,
and

`𝓛(g n)(s) = sⁿ 𝓛(g 0)(s) - ∑_{k < n} s^(n - 1 - k) c k`.

The hypothesis is on the highest derivative only: neither convergence of the other transforms nor a
growth bound is assumed. The initial values are the right limits `c k`, and the values `g k 0` play
no role.

The condition `Re s > 0` cannot be dropped. For `g 1 t = sin t / t` and its primitive, the sine
integral `g 0 = Si`, the Laplace integral of `g 1` converges at `0`, to `π / 2`, while that of `g 0`
diverges there, because `Si t → π / 2`.

For absolutely convergent transforms the rule for one derivative is
`TauCeti.hasLaplace_deriv_of_primitive`, which assumes that both transforms converge.

## Main results

* `TauCeti.HasImproperLaplace.of_eq_add_intervalIntegral`: one step, in the integrated form
  `𝓛f(s) = s⁻¹ (f(0+) + 𝓛g(s))` for a primitive `f` of `g`.
* `TauCeti.improperLaplace_eq_smul_sub_of_tendsto`: one step, in the form
  `𝓛g(s) = s 𝓛f(s) - f(0+)`.
* `TauCeti.ImproperLaplaceConvergent.of_forall_eq_add_intervalIntegral`: if `Re s > 0`, convergence
  at `s` for `g n` gives convergence at `s` for every `g k`, `k ≤ n`.
* `TauCeti.improperLaplace_eq_pow_smul_sub_sum_of_tendsto`: the formula, for given limits `c k`.
* `TauCeti.improperLaplace_eq_pow_smul_sub_sum`: the limits exist, and the formula holds at a point
  of convergence and everywhere to its right in `Re s > 0`.
* `TauCeti.improperLaplace_eq_pow_smul_sub_sum_of_hasDerivAt`: the same for classical derivatives.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorems 9.1–9.3, pp. 40–42.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The Laplace transform of a primitive with a given initial value.** Let `f` be a primitive of
`g` on `(0, ∞)` with `f t → c` as `t → 0+`. If the improper Laplace integral of `g` converges at `s`
to `G` and `Re s > 0`, then that of `f` converges at `s` to `s⁻¹ (c + G)`. -/
theorem HasImproperLaplace.of_eq_add_intervalIntegral {f g : ℝ → E} {s : ℂ} {c G : E}
    (hg : HasImproperLaplace g s G) (hs : 0 < s.re)
    (hfg : ∀ u t : ℝ, 0 < u → u ≤ t → f t = f u + ∫ x in u..t, g x)
    (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) : HasImproperLaplace f s (s⁻¹ • (c + G)) := by
  rw [smul_add]
  refine ((hasLaplace_const c hs).hasImproperLaplace.add (hg.primitive hs)).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hlim := tendsto_nhdsGT_of_eq_add_intervalIntegral ht (fun u hu ↦ hfg u t hu.1 hu.2)
    (hg.locallyIntegrableOn.integrableOn_Ioc_of_Ici t)
  rw [tendsto_nhds_unique hc hlim, Pi.add_apply, sub_add_cancel]

/-- **The differentiation rule for one derivative.** Let `f` be a primitive of `g` on `(0, ∞)` with
`f t → c` as `t → 0+`. If the improper Laplace integral of `g` converges at `s` and `Re s > 0`, then
`𝓛g(s) = s 𝓛f(s) - c`. -/
theorem improperLaplace_eq_smul_sub_of_tendsto {f g : ℝ → E} {s : ℂ} {c : E}
    (hfg : ∀ u t : ℝ, 0 < u → u ≤ t → f t = f u + ∫ x in u..t, g x)
    (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) (hs : 0 < s.re) (hg : ImproperLaplaceConvergent g s) :
    improperLaplace g s = s • improperLaplace f s - c := by
  rw [(hg.hasImproperLaplace.of_eq_add_intervalIntegral hs hfg hc).improperLaplace_eq,
    smul_inv_smul₀ (Complex.ne_zero_of_re_pos hs), add_sub_cancel_left]

variable {n : ℕ} {g : ℕ → ℝ → E} {s s₀ : ℂ}

/-- Let each `g k` with `k < n` be a primitive of `g (k + 1)` on `(0, ∞)`. If the improper Laplace
integral of `g n` converges at `s` and `Re s > 0`, then that of every `g k` with `k ≤ n` converges
at `s`. -/
theorem ImproperLaplaceConvergent.of_forall_eq_add_intervalIntegral
    (hn : ImproperLaplaceConvergent (g n) s) (hs : 0 < s.re)
    (hg : ∀ k < n, ∀ u t : ℝ, 0 < u → u ≤ t → g k t = g k u + ∫ x in u..t, g (k + 1) x)
    {k : ℕ} (hk : k ≤ n) : ImproperLaplaceConvergent (g k) s := by
  induction hk using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k hk ih =>
    have h := ih.hasImproperLaplace
    exact (h.of_eq_add_intervalIntegral hs (hg k hk) <|
      tendsto_nhdsGT_of_eq_add_intervalIntegral one_pos (fun u hu ↦ hg k hk u 1 hu.1 hu.2)
        (h.locallyIntegrableOn.integrableOn_Ioc_of_Ici 1)).improperLaplaceConvergent

/-- **The differentiation rule, for given initial values.** Let each `g k` with `k < n` be a
primitive of `g (k + 1)` on `(0, ∞)` with `g k t → c k` as `t → 0+`. If the improper Laplace
integral of `g n` converges at `s` and `Re s > 0`, then
`𝓛(g n)(s) = sⁿ 𝓛(g 0)(s) - ∑_{k < n} s^(n - 1 - k) c k`. -/
theorem improperLaplace_eq_pow_smul_sub_sum_of_tendsto {c : ℕ → E}
    (hg : ∀ k < n, ∀ u t : ℝ, 0 < u → u ≤ t → g k t = g k u + ∫ x in u..t, g (k + 1) x)
    (hc : ∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) (hs : 0 < s.re)
    (hn : ImproperLaplaceConvergent (g n) s) :
    improperLaplace (g n) s =
      s ^ n • improperLaplace (g 0) s - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := improperLaplace_eq_smul_sub_of_tendsto (hg n n.lt_succ_self)
      (hc n n.lt_succ_self) hs hn
    have hprev := ih (fun k hk ↦ hg k (hk.trans n.lt_succ_self))
      (fun k hk ↦ hc k (hk.trans n.lt_succ_self))
      (hn.of_forall_eq_add_intervalIntegral hs hg n.le_succ)
    have hsum : ∑ k ∈ Finset.range n, s ^ (n + 1 - 1 - k) • c k =
        s • ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : n + 1 - 1 - k = n - 1 - k + 1 := by grind
      rw [hk', pow_succ', mul_smul]
    rw [hstep, hprev, Finset.sum_range_succ, hsum, pow_succ', mul_smul, smul_sub, sub_sub]
    simp

/-- **The differentiation rule for the improper Laplace transform.** Let each `g k` with `k < n` be
a primitive of `g (k + 1)` on `(0, ∞)`, and let the improper Laplace integral of `g n` converge at
`s₀`. Then `g k` has a limit `c k` at `0+` for every `k < n`. At `s = s₀` and for `Re s > Re s₀`,
if `Re s > 0`, the improper Laplace integral of `g 0` converges at `s` and
`𝓛(g n)(s) = sⁿ 𝓛(g 0)(s) - ∑_{k < n} s^(n - 1 - k) c k`. -/
theorem improperLaplace_eq_pow_smul_sub_sum
    (hg : ∀ k < n, ∀ u t : ℝ, 0 < u → u ≤ t → g k t = g k u + ∫ x in u..t, g (k + 1) x)
    (hn : ImproperLaplaceConvergent (g n) s₀) :
    ∃ c : ℕ → E, (∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) ∧
      ∀ s : ℂ, 0 < s.re → (s = s₀ ∨ s₀.re < s.re) →
        ImproperLaplaceConvergent (g 0) s ∧
          improperLaplace (g n) s =
            s ^ n • improperLaplace (g 0) s - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
  -- all the transforms converge at a real point to the right of both `s₀` and `0`
  obtain ⟨x, hx⟩ := exists_gt (max s₀.re 0)
  have hx₀ : s₀.re < (x : ℂ).re := by simpa using (le_max_left _ _).trans_lt hx
  have hx0 : 0 < (x : ℂ).re := by simpa using (le_max_right _ _).trans_lt hx
  have hc (k : ℕ) (hk : k < n) := tendsto_nhdsGT_of_eq_add_intervalIntegral one_pos
    (fun u hu ↦ hg k hk u 1 hu.1 hu.2) (((hn.of_re_lt hx₀).of_forall_eq_add_intervalIntegral hx0 hg
      hk).hasImproperLaplace.locallyIntegrableOn.integrableOn_Ioc_of_Ici 1)
  refine ⟨_, hc, fun s hs hs₀ ↦ ?_⟩
  have hns : ImproperLaplaceConvergent (g n) s := hs₀.elim (· ▸ hn) hn.of_re_lt
  exact ⟨hns.of_forall_eq_add_intervalIntegral hs hg n.zero_le,
    improperLaplace_eq_pow_smul_sub_sum_of_tendsto hg hc hs hns⟩

/-- **The differentiation rule for classical derivatives.** Let `g k` have derivative `g (k + 1) t`
at every `t > 0`, for `k < n`, and let the improper Laplace integral of `g n` converge at `s₀`. Then
`g k` has a limit `c k` at `0+` for every `k < n`. At `s = s₀` and for `Re s > Re s₀`, if
`Re s > 0`, the improper Laplace integral of `g 0` converges at `s` and
`𝓛(g n)(s) = sⁿ 𝓛(g 0)(s) - ∑_{k < n} s^(n - 1 - k) c k`. -/
theorem improperLaplace_eq_pow_smul_sub_sum_of_hasDerivAt
    (hg : ∀ k < n, ∀ t : ℝ, 0 < t → HasDerivAt (g k) (g (k + 1) t) t)
    (hn : ImproperLaplaceConvergent (g n) s₀) :
    ∃ c : ℕ → E, (∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) ∧
      ∀ s : ℂ, 0 < s.re → (s = s₀ ∨ s₀.re < s.re) →
        ImproperLaplaceConvergent (g 0) s ∧
          improperLaplace (g n) s =
            s ^ n • improperLaplace (g 0) s - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
  refine improperLaplace_eq_pow_smul_sub_sum (fun k hk u t hu hut ↦ ?_) hn
  have hpos {x : ℝ} (hx : x ∈ uIcc u t) : 0 < x := by
    rw [uIcc_of_le hut] at hx
    exact hu.trans_le hx.1
  -- `g (k + 1)` is continuous on `(0, ∞)` for `k + 1 < n`, and locally integrable for `k + 1 = n`
  have hint : IntervalIntegrable (g (k + 1)) volume u t := by
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk' | hk'
    · exact ContinuousOn.intervalIntegrable fun x hx ↦
        (hg (k + 1) hk' x (hpos hx)).continuousAt.continuousWithinAt
    · rw [← Nat.succ_eq_add_one, hk']
      exact hn.hasImproperLaplace.locallyIntegrableOn.intervalIntegrable fun x hx ↦ (hpos hx).le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hg k hk x (hpos hx)) hint,
    add_sub_cancel]

end TauCeti
