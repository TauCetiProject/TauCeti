/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The logarithm of the infinite q-Pochhammer product by factors

For complex `w` and `q` with `‖q‖ < 1` the series `∑ₙ Log (1 - w qⁿ)` of principal logarithms
converges absolutely. If no factor vanishes, its exponential is the infinite product
`(w; q)_∞ = ∏ₙ (1 - w qⁿ)`. So the series is a logarithm of `(w; q)_∞`. In general it is not the
principal one, and it depends on the individual factors: this is the branch in which asymptotic
expansions of `(w; q)_∞` are stated.

## Main definitions

* `TauCeti.logQPochhammerInf w q`: the sum `∑ₙ Log (1 - w qⁿ)`.

## Main results

* `TauCeti.hasSum_logQPochhammerInf`: for `‖q‖ < 1` it is the sum of a convergent series.
* `TauCeti.exp_logQPochhammerInf`: its exponential is `(w; q)_∞`.
* `TauCeti.logQPochhammerInf_eq_zero_of_one_le_norm`: the value `0` for `1 ≤ ‖q‖`.
* `TauCeti.logQPochhammerInf_eq_add`: splitting off the first factor.
* `TauCeti.logQPochhammerInf_eq_sum_range`: sorting the factors by exponent modulo `d`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Lemma 2.1.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

/-- The sum `∑ₙ Log (1 - w qⁿ)` of the principal logarithms of the factors of the infinite
q-Pochhammer product `(w; q)_∞`. It converges for `‖q‖ < 1`. -/
noncomputable def logQPochhammerInf (w q : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - w * q ^ n)

theorem logQPochhammerInf_def (w q : ℂ) :
    logQPochhammerInf w q = ∑' n : ℕ, Complex.log (1 - w * q ^ n) :=
  (rfl)

@[simp]
theorem logQPochhammerInf_zero_left (q : ℂ) : logQPochhammerInf 0 q = 0 := by
  simp [logQPochhammerInf_def]

@[simp]
theorem logQPochhammerInf_zero_right (w : ℂ) : logQPochhammerInf w 0 = Complex.log (1 - w) := by
  rw [logQPochhammerInf_def, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp

variable {q : ℂ}

/-- For `‖q‖ < 1` the logarithms of the factors of `(w; q)_∞` are summable. -/
theorem summable_log_one_sub_mul_pow (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun n : ℕ ↦ Complex.log (1 - w * q ^ n) := by
  simpa [sub_eq_add_neg] using
    Complex.summable_log_one_add_of_summable ((summable_geometric_of_norm_lt_one hq).mul_left (-w))

/-- For `‖q‖ < 1` the logarithms of the factors of `(w; q)_∞` have sum `logQPochhammerInf w q`. -/
theorem hasSum_logQPochhammerInf (hq : ‖q‖ < 1) (w : ℂ) :
    HasSum (fun n : ℕ ↦ Complex.log (1 - w * q ^ n)) (logQPochhammerInf w q) :=
  (summable_log_one_sub_mul_pow hq w).hasSum

/-- If no factor vanishes, the exponential of `logQPochhammerInf w q` is `(w; q)_∞`. -/
theorem exp_logQPochhammerInf (hq : ‖q‖ < 1) {w : ℂ} (hw : ∀ n : ℕ, w * q ^ n ≠ 1) :
    Complex.exp (logQPochhammerInf w q) = ∏' n : ℕ, (1 - w * q ^ n) :=
  Complex.cexp_tsum_eq_tprod (fun n ↦ sub_ne_zero.2 (hw n).symm) (summable_log_one_sub_mul_pow hq w)

/-- Splitting off the first factor: the logarithm of `(w; q)_∞ = (1 - w) (w q; q)_∞`. -/
theorem logQPochhammerInf_eq_add (hq : ‖q‖ < 1) (w : ℂ) :
    logQPochhammerInf w q = Complex.log (1 - w) + logQPochhammerInf (w * q) q := by
  have h := hasSum_logQPochhammerInf hq (w * q)
  simp only [mul_assoc, ← pow_succ'] at h
  simpa using (hasSum_logQPochhammerInf hq w).unique h.zero_add

/-- For `1 ≤ ‖q‖` the value of `logQPochhammerInf w q` is `0`: the logarithms of the factors are
not summable, unless they all vanish. -/
theorem logQPochhammerInf_eq_zero_of_one_le_norm (hq : 1 ≤ ‖q‖) (w : ℂ) :
    logQPochhammerInf w q = 0 := by
  rw [logQPochhammerInf_def]
  by_cases hs : Summable fun n : ℕ ↦ Complex.log (1 - w * q ^ n)
  swap
  · exact tsum_eq_zero_of_not_summable hs
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hlim := hs.tendsto_atTop_zero
  by_cases hfreq : ∃ᶠ n in atTop, 1 - w * q ^ n = 0
  · -- Two vanishing factors make `q` a root of unity, so the logarithms are periodic.
    obtain ⟨a, ha⟩ := hfreq.exists
    obtain ⟨b, hb, hab⟩ := (hfreq.and_eventually (eventually_gt_atTop a)).exists
    have hper : q ^ (b - a) = 1 := by
      have ha' : w * q ^ a ≠ 0 := by rw [← sub_eq_zero.1 ha]; exact one_ne_zero
      refine mul_left_cancel₀ ha' ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le, ← sub_eq_zero.1 hb, mul_one,
        sub_eq_zero.1 ha]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    refine tendsto_nhds_unique ?_ (hlim.comp (tendsto_atTop_mono
      (fun k ↦ (Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hab)).trans (Nat.le_add_left _ n))
      tendsto_id))
    simp [Function.comp_def, pow_add, pow_mul', hper]
  · have h1 := (Complex.continuous_exp.tendsto 0).comp hlim
    rw [Complex.exp_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ w * q ^ n) atTop (𝓝 0) := by
      have h3 := tendsto_const_nhds (x := (1 : ℂ)).sub (h1.congr' ((not_frequently.1 hfreq).mono
        fun n hn ↦ Complex.exp_log hn))
      simpa using h3
    refine absurd (ge_of_tendsto' h2.norm fun n ↦ ?_ : ‖w‖ ≤ ‖(0 : ℂ)‖) (by simpa using hw)
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg w) (one_le_pow₀ hq)

/-- For `d ≠ 0`, sorting the factors by exponent modulo `d`: the logarithm of
`(w; q)_∞ = ∏_{r < d} (w q^r; q^d)_∞`. For `1 ≤ ‖q‖` both sides are `0`. -/
theorem logQPochhammerInf_eq_sum_range (w q : ℂ) {d : ℕ} (hd : d ≠ 0) :
    logQPochhammerInf w q = ∑ r ∈ range d, logQPochhammerInf (w * q ^ r) (q ^ d) := by
  rcases le_or_gt 1 ‖q‖ with hq | hq
  · have hqd : 1 ≤ ‖q ^ d‖ := by simpa using one_le_pow₀ hq
    simp only [logQPochhammerInf_eq_zero_of_one_le_norm hq,
      logQPochhammerInf_eq_zero_of_one_le_norm hqd, sum_const_zero]
  have : NeZero d := ⟨hd⟩
  refine ((hasSum_logQPochhammerInf hq w).sum_fin_mul_add_nat d).unique ?_
  rw [sum_range]
  refine (hasSum_sum fun (r : Fin d) _ ↦
    hasSum_logQPochhammerInf (norm_pow_lt_one hq hd) (w * q ^ (r : ℕ))).congr_fun fun n ↦ ?_
  exact sum_congr rfl fun r _ ↦ by ring_nf

end TauCeti
