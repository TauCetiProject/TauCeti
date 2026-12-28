/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differentiating an expansion in complex powers

An asymptotic expansion may not be differentiated termwise in general. But if a function `g` and
its derivative `g'` both have expansions in complex powers of `v` as `v → 0+`,

`g(v) ∼ ∑ c_s v^{β_s}`,   `g'(v) ∼ ∑ d_s v^{β_s - 1}`,

with `Re β_s` strictly increasing, then the second expansion is the termwise derivative of the
first: `d_s = β_s c_s` (`Asymptotics.HasAsymptoticExpansion.coeff_eq_smul_of_hasDerivAt`; compare
DLMF §2.1(ii)). The functions take values in a complex normed space.

The analytic input is `Asymptotics.eq_zero_of_tendsto_smul_deriv`: if `k(v)` converges and
`v k'(v) → e` as `v → 0+`, then `e = 0`, since otherwise `k(2v) - k(v)` would tend to `e log 2`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1(ii),
  <https://dlmf.nist.gov/2.1#ii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §8.
-/

public section

open Filter Finset Set
open scoped Topology

namespace Asymptotics

/-- If `k(v)` converges and `v k'(v) → e` as `v → 0+`, then `e = 0`. -/
theorem eq_zero_of_tendsto_smul_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k k' : ℝ → E} {L e : E} (hd : ∀ᶠ v in 𝓝[>] (0 : ℝ), HasDerivAt k (k' v) v)
    (hk : Tendsto k (𝓝[>] 0) (𝓝 L)) (hk' : Tendsto (fun v => v • k' v) (𝓝[>] 0) (𝓝 e)) :
    e = 0 := by
  have hdbl : Tendsto (fun v : ℝ => 2 * v) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_pos two_pos hv
  -- `k(2v) - k(v) - (log 2) e` tends to `-(log 2) e`, because `k` converges.
  have h₁ : Tendsto (fun v => k (2 * v) - k v - Real.log 2 • e) (𝓝[>] 0)
      (𝓝 (L - L - Real.log 2 • e)) := ((hk.comp hdbl).sub hk).sub tendsto_const_nhds
  -- It also tends to `0`: `k(t) - (log t) e` has a derivative of norm at most `ε / v` on `[v, 2v]`.
  have h₂ : Tendsto (fun v => k (2 * v) - k v - Real.log 2 • e) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hd.and (hk'.eventually (Metric.closedBall_mem_nhds e (half_pos hε))))
    have hδ0 : (0 : ℝ) < δ := hδ
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ0)] with v hv
    have hv0 : 0 < v := hv.1
    have hmem : ∀ t ∈ Icc v (2 * v), 0 < t ∧ HasDerivAt k (k' t) t ∧ ‖t • k' t - e‖ ≤ ε / 2 := by
      intro t ht
      have ht0 : 0 < t := hv0.trans_le ht.1
      have htδ : t < δ := by linarith [ht.2, hv.2]
      obtain ⟨h1, h2⟩ := hs ⟨ht0, htδ⟩
      exact ⟨ht0, h1, by simpa only [Metric.mem_closedBall, dist_eq_norm] using h2⟩
    have hder : ∀ t ∈ Icc v (2 * v), HasDerivWithinAt (fun t => k t - Real.log t • e)
        (k' t - t⁻¹ • e) (Icc v (2 * v)) t := fun t ht =>
      ((hmem t ht).2.1.sub ((Real.hasDerivAt_log (hmem t ht).1.ne').smul_const e)).hasDerivWithinAt
    have hbd : ∀ t ∈ Icc v (2 * v), ‖k' t - t⁻¹ • e‖ ≤ v⁻¹ * (ε / 2) := by
      intro t ht
      obtain ⟨ht0, -, h3⟩ := hmem t ht
      have hrw : k' t - t⁻¹ • e = t⁻¹ • (t • k' t - e) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rw [hrw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
      exact mul_le_mul (inv_anti₀ hv0 ht.1) h3 (norm_nonneg _) (inv_nonneg.2 hv0.le)
    have hmv := (convex_Icc v (2 * v)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    have hlen : v⁻¹ * (ε / 2) * ‖2 * v - v‖ = ε / 2 := by
      rw [show 2 * v - v = v by ring, Real.norm_of_nonneg hv0.le]
      field_simp
    have hval : k (2 * v) - Real.log (2 * v) • e - (k v - Real.log v • e) =
        k (2 * v) - k v - Real.log 2 • e := by
      rw [Real.log_mul two_ne_zero hv0.ne', add_smul]
      abel
    beta_reduce at hmv
    rw [hlen, hval] at hmv
    rw [dist_zero_right]
    linarith
  have h := tendsto_nhds_unique h₁ h₂
  rw [sub_self, zero_sub, neg_eq_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (Real.log_pos one_lt_two).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `f(v) = O(v^w)` as `v → 0+` and `Re z + Re w > 0`, then `v^z f(v) → 0`. -/
private theorem tendsto_cpow_smul_of_isBigO {f : ℝ → E} {z w : ℂ}
    (hf : f =O[𝓝[>] 0] fun v : ℝ => (v : ℂ) ^ w) (h : 0 < z.re + w.re) :
    Tendsto (fun v : ℝ => (v : ℂ) ^ z • f v) (𝓝[>] 0) (𝓝 0) := by
  have h1 : (fun v : ℝ => (v : ℂ) ^ z • f v) =O[𝓝[>] 0] fun v => v ^ (z.re + w.re) := by
    obtain ⟨C, hC⟩ := hf.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with v hv hv0
    replace hv0 : 0 < v := hv0
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0] at hv
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
      Real.norm_of_nonneg (Real.rpow_nonneg hv0.le _), Real.rpow_add hv0]
    calc v ^ z.re * ‖f v‖ ≤ v ^ z.re * (C * v ^ w.re) :=
          mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hv0.le _)
      _ = C * (v ^ z.re * v ^ w.re) := by ring
  refine h1.trans_tendsto ?_
  have h2 : Tendsto (fun v : ℝ => v ^ (z.re + w.re)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (z.re + w.re))) :=
    (Real.continuousAt_rpow_const 0 _ (Or.inr h.le)).tendsto
  rw [Real.zero_rpow h.ne'] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- The derivative of `v^{-b} r(v)`, multiplied by `v`, if `r′(v) = r' + v^{b-1} e`. -/
private theorem smul_deriv_cpow_neg_smul {v : ℝ} (hv : 0 < v) (b : ℂ) (r r' e : E) :
    v • ((v : ℂ) ^ (-b) • (r' + (v : ℂ) ^ (b - 1) • e) + (-b * (v : ℂ) ^ (-b - 1)) • r) =
      (v : ℂ) ^ (1 - b) • r' + e + (-b) • ((v : ℂ) ^ (-b) • r) := by
  have hvne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  have h1 : (v : ℂ) * (v : ℂ) ^ (-b) = (v : ℂ) ^ (1 - b) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hvne, Complex.cpow_one]
  have h2 : (v : ℂ) * ((v : ℂ) ^ (-b) * (v : ℂ) ^ (b - 1)) = 1 := by
    rw [← Complex.cpow_add _ _ hvne, show -b + (b - 1) = -1 by ring, Complex.cpow_neg_one,
      mul_inv_cancel₀ hvne]
  have h3 : (v : ℂ) * (-b * (v : ℂ) ^ (-b - 1)) = -b * (v : ℂ) ^ (-b) := by
    rw [Complex.cpow_sub _ _ hvne, Complex.cpow_one]
    field_simp
  have e1 : (v : ℂ) • ((v : ℂ) ^ (-b) • r') = (v : ℂ) ^ (1 - b) • r' := by
    rw [smul_smul, h1]
  have e2 : (v : ℂ) • ((v : ℂ) ^ (-b) • ((v : ℂ) ^ (b - 1) • e)) = e := by
    rw [smul_smul ((v : ℂ) ^ (-b)) ((v : ℂ) ^ (b - 1)) e,
      smul_smul (v : ℂ) ((v : ℂ) ^ (-b) * (v : ℂ) ^ (b - 1)) e, h2, one_smul]
  have e3 : (v : ℂ) • ((-b * (v : ℂ) ^ (-b - 1)) • r) = (-b) • ((v : ℂ) ^ (-b) • r) := by
    rw [smul_smul (v : ℂ) (-b * (v : ℂ) ^ (-b - 1)) r, h3, mul_smul]
  -- The scalar action of `ℝ` on `E` is the restriction of that of `ℂ`.
  rw [← Complex.coe_smul v, smul_add, smul_add, smul_add, e1, e2, e3]

/-- **Termwise differentiation of an expansion in powers.** If, as `v → 0+`, `g(v) ∼ ∑ v^{β_s} c_s`
and its derivative satisfies `g'(v) ∼ ∑ v^{β_s - 1} d_s`, with `Re β_s` strictly increasing, then
`d_s = β_s c_s` for every `s`. -/
theorem HasAsymptoticExpansion.coeff_eq_smul_of_hasDerivAt {g g' : ℝ → E} {β : ℕ → ℂ}
    {c d : ℕ → E} (hβ : StrictMono fun s => (β s).re)
    (hd : ∀ᶠ v in 𝓝[>] (0 : ℝ), HasDerivAt g (g' v) v)
    (hg : HasAsymptoticExpansion (𝓝[>] 0) (fun s (v : ℝ) => (v : ℂ) ^ β s) c g)
    (hg' : HasAsymptoticExpansion (𝓝[>] 0) (fun s (v : ℝ) => (v : ℂ) ^ (β s - 1)) d g') (s : ℕ) :
    d s = β s • c s := by
  induction s using Nat.strong_induction_on with
  | _ N ih =>
  have hlt : (β N).re < (β (N + 1)).re := hβ (Nat.lt_succ_self N)
  -- `r` and `r'` are the remainders after `N + 1` terms; `k = v^{-β_N} r` tends to `0`.
  set r : ℝ → E := fun v => g v - ∑ s ∈ range (N + 1), (v : ℂ) ^ β s • c s
  set r' : ℝ → E := fun v => g' v - ∑ s ∈ range (N + 1), (v : ℂ) ^ (β s - 1) • d s with hr'
  have hk : Tendsto (fun v : ℝ => (v : ℂ) ^ (-β N) • r v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_cpow_smul_of_isBigO (hg.isBigO (N + 1)) (by rw [Complex.neg_re]; linarith)
  have hk' : Tendsto (fun v : ℝ => (v : ℂ) ^ (1 - β N) • r' v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_cpow_smul_of_isBigO (hg'.isBigO (N + 1)) (by
      rw [Complex.sub_re, Complex.sub_re, Complex.one_re]; linarith)
  -- Up to the `N`-th term, the derivative of `r` is `r'` by the induction hypothesis.
  have hrd : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      HasDerivAt r (r' v + (v : ℂ) ^ (β N - 1) • (d N - β N • c N)) v := by
    filter_upwards [hd, self_mem_nhdsWithin] with v hv hv0
    have hsum : HasDerivAt (fun v : ℝ => ∑ s ∈ range (N + 1), (v : ℂ) ^ β s • c s)
        (∑ s ∈ range (N + 1), (β s * (v : ℂ) ^ (β s - 1)) • c s) v :=
      HasDerivAt.fun_sum fun s _ =>
        (Complex.hasDerivAt_ofReal_cpow_const_of_ne_zero (mem_Ioi.1 hv0).ne' (β s)).smul_const (c s)
    refine (hv.sub hsum).congr_deriv ?_
    have hterm : ∑ s ∈ range N, (v : ℂ) ^ (β s - 1) • d s =
        ∑ s ∈ range N, (β s * (v : ℂ) ^ (β s - 1)) • c s :=
      sum_congr rfl fun s hs => by rw [ih s (Finset.mem_range.1 hs), smul_smul, mul_comm]
    simp only [hr', sum_range_succ, hterm, smul_sub, smul_smul]
    rw [mul_comm (β N)]
    abel
  refine sub_eq_zero.1 (eq_zero_of_tendsto_smul_deriv
    (k := fun v : ℝ => (v : ℂ) ^ (-β N) • r v)
    (k' := fun v : ℝ => (v : ℂ) ^ (-β N) • (r' v + (v : ℂ) ^ (β N - 1) • (d N - β N • c N)) +
      (-β N * (v : ℂ) ^ (-β N - 1)) • r v) ?_ hk ?_)
  · filter_upwards [hrd, self_mem_nhdsWithin] with v hv hv0
    exact (Complex.hasDerivAt_ofReal_cpow_const_of_ne_zero (mem_Ioi.1 hv0).ne' (-β N)).smul hv
  · have hlim : Tendsto (fun v : ℝ => (v : ℂ) ^ (1 - β N) • r' v + (d N - β N • c N) +
        (-β N) • ((v : ℂ) ^ (-β N) • r v)) (𝓝[>] 0)
        (𝓝 (0 + (d N - β N • c N) + (-β N) • (0 : E))) :=
      (hk'.add tendsto_const_nhds).add (hk.const_smul (-β N))
    rw [zero_add, smul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv0
    exact (smul_deriv_cpow_neg_smul hv0 (β N) (r v) (r' v) (d N - β N • c N)).symm

end Asymptotics
