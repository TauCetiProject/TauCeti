/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ladder sums

Two sequences of curves `aₖ`, `bₖ` satisfy a ladder relation if `aₖ' = rₖ aₖ₋₁ - rₖ₊₁ aₖ₊₁`, and the
same for `bₖ`, with `r₀ = 0`. Then for a continuous bilinear map `B` the derivative of
`∑_{k < n} B(aₖ, bₖ)` telescopes to `-rₙ (B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁))`. The Hermite functions, their
translates and their primitives satisfy such a relation.

## Main results

* `ContinuousLinearMap.hasDerivAt_sum_apply_of_ladder`: the derivative of the ladder sum.
* `ContinuousLinearMap.sum_apply_eq_smul_integral_Ioi_of_ladder`: if the ladder sum tends to `0` at
  `∞` and `B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁)` is integrable on `(s, ∞)`, then the value of the sum at `s` is
  `rₙ` times the integral of this function over `(s, ∞)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ContinuousLinearMap

/-- The derivative of a ladder sum telescopes. -/
theorem hasDerivAt_sum_apply_of_ladder {𝕜 V W F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (B : V →L[𝕜] W →L[𝕜] F) {a : ℕ → 𝕜 → V}
    {b : ℕ → 𝕜 → W} {r : ℕ → 𝕜} (hr : r 0 = 0) {n : ℕ} {t : 𝕜}
    (ha : ∀ k < n, HasDerivAt (a k) (r k • a (k - 1) t - r (k + 1) • a (k + 1) t) t)
    (hb : ∀ k < n, HasDerivAt (b k) (r k • b (k - 1) t - r (k + 1) • b (k + 1) t) t) :
    HasDerivAt (fun t ↦ ∑ k ∈ Finset.range n, B (a k t) (b k t))
      (-(r n • (B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)))) t := by
  induction n with
  | zero => simpa [hr] using hasDerivAt_const t (0 : F)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    refine ((ih (fun k hk ↦ ha k (hk.trans n.lt_succ_self)) fun k hk ↦ hb k
      (hk.trans n.lt_succ_self)).fun_add ((B.hasFDerivAt.comp_hasDerivAt t
        (ha n n.lt_succ_self)).clm_apply (hb n n.lt_succ_self))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, map_sub, map_smul, Function.comp_apply, sub_apply, smul_apply,
      smul_add]
    abel

/-- **Ladder sums.** Let two sequences of curves satisfy the ladder relation
`aₖ' = rₖ aₖ₋₁ - rₖ₊₁ aₖ₊₁` on `[s, ∞)` for `k < n`, with `r₀ = 0`. If `∑_{k < n} B(aₖ, bₖ)` tends
to `0` at `∞` and `B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁)` is integrable on `(s, ∞)`, then the value of the sum
at `s` is `rₙ ∫ₛ^∞ (B(aₙ₋₁, bₙ) + B(aₙ, bₙ₋₁))`. -/
theorem sum_apply_eq_smul_integral_Ioi_of_ladder {V W F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (B : V →L[ℝ] W →L[ℝ] F) {a : ℕ → ℝ → V} {b : ℕ → ℝ → W}
    {r : ℕ → ℝ} (hr : r 0 = 0) {n : ℕ} {s : ℝ}
    (ha : ∀ k < n, ∀ t ∈ Ici s,
      HasDerivAt (a k) (r k • a (k - 1) t - r (k + 1) • a (k + 1) t) t)
    (hb : ∀ k < n, ∀ t ∈ Ici s,
      HasDerivAt (b k) (r k • b (k - 1) t - r (k + 1) • b (k + 1) t) t)
    (hi : IntegrableOn (fun t ↦ B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)) (Ioi s))
    (h0 : Tendsto (fun t ↦ ∑ k ∈ Finset.range n, B (a k t) (b k t)) atTop (𝓝 0)) :
    ∑ k ∈ Finset.range n, B (a k s) (b k s) =
      r n • ∫ t in Ioi s, (B (a (n - 1) t) (b n t) + B (a n t) (b (n - 1) t)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ B.hasDerivAt_sum_apply_of_ladder hr
    (fun k hk ↦ ha k hk t ht) fun k hk ↦ hb k hk t ht) (hi.smul (r n)).neg h0
  rw [integral_neg, integral_smul, zero_sub, neg_inj] at h
  exact h.symm

end ContinuousLinearMap
