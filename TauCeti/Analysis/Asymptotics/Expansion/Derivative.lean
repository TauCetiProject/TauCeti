/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero

/-!
# Differentiating an expansion in complex powers

An asymptotic expansion may not be differentiated termwise in general. But if a function `g` and
its derivative `g'` both have expansions in complex powers of `v` as `v → 0+`,

`g(v) ∼ ∑ c_s v^{β_s}`,   `g'(v) ∼ ∑ d_s v^{β_s - 1}`,

with `Re β_s` strictly increasing, then the second expansion is the termwise derivative of the
first: `d_s = β_s c_s` (`Asymptotics.HasAsymptoticExpansion.coeff_eq_smul_of_hasDerivAt`; compare
DLMF §2.1(ii)). The functions take values in a complex normed space.

The analytic input is `TauCeti.eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero`: if
`k(v)` is bounded and `v k'(v) → e` as `v → 0+`, then `e = 0`, since otherwise `k` would grow like
`e log v`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1(ii),
  <https://dlmf.nist.gov/2.1#ii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §8.
-/

public section

open Filter Finset Set
open scoped Topology

namespace Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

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
  refine sub_eq_zero.1 (TauCeti.eq_zero_of_isBoundedUnder_of_tendsto_smul_deriv_nhdsGT_zero
    (f := fun v : ℝ => (v : ℂ) ^ (-β N) • r v)
    (f' := fun v : ℝ => (v : ℂ) ^ (-β N) • (r' v + (v : ℂ) ^ (β N - 1) • (d N - β N • c N)) +
      (-β N * (v : ℂ) ^ (-β N - 1)) • r v) ?_ ?_ hk.norm.isBoundedUnder_le)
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
