/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.Polynomial.RootMeasure
import Mathlib.Data.Multiset.Fintype
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.LogKernel
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Zeros

/-!
# Zeros of polynomials of asymptotically minimal norm on `[-1, 1]`

A monic real polynomial of degree `n ≠ 0` has supremum norm at least `2 ^ (1 - n)` on `[-1, 1]`, so
the `n`-th root of the norm is asymptotically at least `1 / 2`. If all zeros of the polynomials
`p i` are real and lie in `[-1, 1]`, and the roots of the norms have upper limit at most `1 / 2`,
then the zeros are asymptotically distributed by the arcsine law `π⁻¹ • measureT`.

The convergence comes with an explicit bound for the Chebyshev moments of the root-counting
measure, a consequence of `Polynomial.Chebyshev.abs_sum_eval_T_real_le`.

## Main results

* `Polynomial.Splits.abs_integral_eval_T_rootMeasure_le`: if `p` has all its zeros in `[-1, 1]` and
  `|p| ≤ M |a|` there, with `a` the leading coefficient and `n` the degree, then the average of
  `T ℝ k` over the zeros is at most `k (log M / n + log 2)` in absolute value, for `k ≠ 0`.
* `Polynomial.tendsto_integral_rootMeasure_of_limsup_le`: the zeros of monic polynomials of
  asymptotically minimal norm are distributed by the arcsine law.

## References

* S. V. Borodachov, D. P. Hardin, E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorem 4.6.2. The proof here is different: it uses Chebyshev moments instead of weak
  cluster points and the uniqueness of the equilibrium measure.
-/

public section

open MeasureTheory Filter Topology Set Polynomial.Chebyshev

namespace Polynomial

/-- **Chebyshev moments of the zeros.** Let `p` be a real polynomial of degree `n` with leading
coefficient `a` whose zeros are all real and lie in `[-1, 1]`. If `|p| ≤ M |a|` on `[-1, 1]`, then
for every `k ≠ 0` the average of `T ℝ k` over the zeros of `p` is at most `k (log M / n + log 2)`
in absolute value. For `n = 0` the average is `0`, and so is the quotient `log M / n`. -/
theorem Splits.abs_integral_eval_T_rootMeasure_le {p : ℝ[X]} (hp : p.Splits)
    (hroots : ∀ x ∈ p.roots, x ∈ Icc (-1 : ℝ) 1) {M : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M * |p.leadingCoeff|) {k : ℕ} (hk : k ≠ 0) :
    |∫ x, (T ℝ k).eval x ∂p.rootMeasure| ≤ k * (Real.log M / p.natDegree + Real.log 2) := by
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · have : p.rootMeasure = 0 := by
      rw [rootMeasure_eq_zero_iff, ← Multiset.card_eq_zero, ← hp.natDegree_eq_card_roots, hn]
    simp only [this, integral_zero_measure, abs_zero, hn, Nat.cast_zero, div_zero, zero_add]
    positivity
  have hlc : 0 < |p.leadingCoeff| :=
    abs_pos.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hn))
  have hn' : (0 : ℝ) < p.natDegree := Nat.cast_pos.2 hn
  have hprod (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : ∏ z : p.roots, |(z : ℝ) - y| ≤ M := by
    refine le_of_mul_le_mul_right ((le_of_eq ?_).trans (hM y hy)) hlc
    simp only [abs_sub_comm _ y]
    rw [hp.eval_eq_prod_roots, abs_mul, mul_comm, ← Finset.abs_prod, Finset.prod_eq_multiset_prod,
      Multiset.map_univ p.roots (y - ·)]
  have h := abs_sum_eval_T_real_le (fun z : p.roots ↦ hroots z Multiset.coe_mem) hprod hk
  rw [Finset.sum_eq_multiset_sum, Multiset.map_univ p.roots fun x ↦ (T ℝ k).eval x,
    Multiset.card_coe, ← hp.natDegree_eq_card_roots] at h
  rw [integral_rootMeasure, ← hp.natDegree_eq_card_roots, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  refine h.trans_eq ?_
  field_simp

/-- Let `p` be a monic real polynomial whose zeros are all real and lie in `[-1, 1]`. If the root of
order `natDegree p` of its supremum norm on `[-1, 1]` is below `exp ε / 2`, then for every `k ≠ 0`
the average of `T ℝ k` over the zeros of `p` is at most `k ε` in absolute value. -/
private lemma abs_integral_eval_T_rootMeasure_le_of_iSup_lt {p : ℝ[X]} (hmon : p.Monic)
    (hp : p.Splits) (hroots : ∀ x ∈ p.roots, x ∈ Icc (-1 : ℝ) 1) {ε : ℝ}
    (h : (⨆ x : Icc (-1 : ℝ) 1, |p.eval (x : ℝ)|) ^ (1 / (p.natDegree : ℝ)) < Real.exp ε / 2)
    {k : ℕ} (hk : k ≠ 0) :
    |∫ x, (T ℝ k).eval x ∂p.rootMeasure| ≤ k * ε := by
  rcases eq_or_ne p.natDegree 0 with hn | hn
  · -- A constant polynomial has no zeros, and the hypothesis says `2 < exp ε`.
    rw [hn, Nat.cast_zero, div_zero, Real.rpow_zero, lt_div_iff₀ two_pos, one_mul] at h
    have hε : 0 < ε := Real.exp_lt_exp.1 (by rw [Real.exp_zero]; linarith)
    rw [eq_C_of_natDegree_eq_zero hn, rootMeasure_C, integral_zero_measure, abs_zero]
    positivity
  set S := ⨆ x : Icc (-1 : ℝ) 1, |p.eval (x : ℝ)|
  have hS : 0 ≤ S := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hbdd : BddAbove (range fun x : Icc (-1 : ℝ) 1 ↦ |p.eval (x : ℝ)|) :=
    (isCompact_range (by fun_prop)).bddAbove
  have hM (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      |p.eval x| ≤ (Real.exp ε / 2) ^ p.natDegree * |p.leadingCoeff| := by
    rw [hmon.leadingCoeff, abs_one, mul_one]
    calc |p.eval x| ≤ S := le_ciSup hbdd ⟨x, hx⟩
      _ = (S ^ (1 / (p.natDegree : ℝ))) ^ p.natDegree := by
        rw [one_div, Real.rpow_inv_natCast_pow hS hn]
      _ ≤ (Real.exp ε / 2) ^ p.natDegree := pow_le_pow_left₀ (by positivity) h.le _
  refine (hp.abs_integral_eval_T_rootMeasure_le hroots hM hk).trans_eq ?_
  rw [Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn),
    Real.log_div (Real.exp_ne_zero ε) two_ne_zero, Real.log_exp, sub_add_cancel]

/-- **Zeros of polynomials of asymptotically minimal norm.** Let `p i` be real polynomials which,
eventually along `l`, are monic with all zeros real and in `[-1, 1]`. If the upper limit along `l`
of `(sup_{[-1, 1]} |p i|) ^ (1 / natDegree (p i))` is at most `1 / 2`, then for every `f` continuous
on `[-1, 1]` the average of `f` over the zeros of `p i` tends to its integral against the arcsine
law `π⁻¹ • measureT`. The hypothesis on the norms excludes constant polynomials eventually. -/
theorem tendsto_integral_rootMeasure_of_limsup_le {ι : Type*} {l : Filter ι} {p : ι → ℝ[X]}
    (hmon : ∀ᶠ i in l, (p i).Monic) (hsplits : ∀ᶠ i in l, (p i).Splits)
    (hroots : ∀ᶠ i in l, ∀ x ∈ (p i).roots, x ∈ Icc (-1 : ℝ) 1)
    (hnorm : limsup (fun i ↦ ENNReal.ofReal
        ((⨆ x : Icc (-1 : ℝ) 1, |(p i).eval (x : ℝ)|) ^ (1 / ((p i).natDegree : ℝ)))) l ≤
      ENNReal.ofReal (1 / 2))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(p i).rootMeasure) l (𝓝 (Real.pi⁻¹ * ∫ x, f x ∂measureT)) := by
  have hlt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, (⨆ x : Icc (-1 : ℝ) 1, |(p i).eval (x : ℝ)|) ^
      (1 / ((p i).natDegree : ℝ)) < Real.exp ε / 2 := by
    have h2 : (1 / 2 : ℝ) < Real.exp ε / 2 := by linarith [Real.add_one_lt_exp hε.ne']
    refine (eventually_lt_of_limsup_lt (hnorm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h2))).mono fun i hi ↦ ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hi
  have hdeg : ∀ᶠ i in l, (p i).natDegree ≠ 0 := by
    filter_upwards [hlt (Real.log_pos one_lt_two)] with i hi h0
    rw [Real.exp_log two_pos, h0, Nat.cast_zero, div_zero, Real.rpow_zero, div_self two_ne_zero]
      at hi
    exact lt_irrefl _ hi
  -- Weyl's criterion needs probability measures on `[-1, 1]` for every index, so the polynomials
  -- without zeros, or with a zero outside `[-1, 1]`, are replaced by `X`.
  classical
  set q : ι → ℝ[X] := fun i ↦
    if (p i).roots ≠ 0 ∧ ∀ x ∈ (p i).roots, x ∈ Icc (-1 : ℝ) 1 then p i else X
  have hqp : ∀ᶠ i in l, q i = p i := by
    filter_upwards [hdeg, hsplits, hroots] with i hi hs hr
    refine ite_eq_left ⟨fun h0 ↦ hi ?_, hr⟩
    rw [hs.natDegree_eq_card_roots, h0, Multiset.card_zero]
  have hq (i : ι) : (q i).roots ≠ 0 ∧ ∀ x ∈ (q i).roots, x ∈ Icc (-1 : ℝ) 1 := by
    simp only [q]
    split_ifs with h
    · exact h
    · simp
  have (i : ι) : IsProbabilityMeasure (q i).rootMeasure :=
    isProbabilityMeasure_rootMeasure (hq i).1
  have hcompl (i : ι) : (q i).rootMeasure (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    simp only [rootMeasure_apply, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Multiset.card_eq_zero,
      Multiset.filter_eq_nil]
    exact .inl fun x hx h ↦ h ((hq i).2 x hx)
  refine ((tendsto_integral_measureT_iff hcompl).2 (fun k hk ↦ ?_) f hf).congr'
    (hqp.mono fun i hi ↦ by rw [hi])
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlt (ε := ε / (2 * k)) (by positivity), hqp, hmon, hsplits, hroots] with
    i hi hqi hm hs hr
  rw [hqi, dist_zero_right, Real.norm_eq_abs]
  refine (abs_integral_eval_T_rootMeasure_le_of_iSup_lt hm hs hr hi hk).trans_lt ?_
  field_simp
  linarith

end Polynomial
