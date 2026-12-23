/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Approximation.Muntz.L2Distance
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.PolynomialDensity
import TauCeti.MeasureTheory.Function.Lp.SpanClosure

/-!
# The full Müntz theorem in `L²[0, 1]`

Let `λₖ > -1/2` be distinct real exponents. The powers `x ^ λₖ` span a dense subspace of
`L²[0, 1]` exactly when `∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1)` diverges. The exponents may
accumulate anywhere in `[-1/2, ∞]`; for exponents bounded away from `-1/2` the condition is the
classical `∑ₖ 1 / (2λₖ + 1) = ∞`. If the series converges, the closed span contains no power
`x ^ q`, `q > -1/2`, other than the `x ^ λₖ` themselves.

The squared distance from `x ^ q` to the span of the `x ^ λₖ`, `k ∈ s`, is
`(2q + 1)⁻¹ ∏_{k ∈ s} ((q - λₖ) / (q + λₖ + 1)) ^ 2` (`TauCeti.iInf_integral_sq_rpow_sub_sum`).
With `a = 2λₖ + 1` and `b = 2q + 1` the factor is `1 - 4ab / (a + b) ^ 2`, and `4ab / (a + b) ^ 2`
is comparable with `a / (a ^ 2 + 1)`. So the products tend to `0` exactly when the series diverges
or `q` is one of the `λₖ`.

## Main results

* `TauCeti.forall_exists_eLpNorm_rpow_sub_lt_iff`: a power `x ^ q`, `q > -1/2`, is in the closed
  span of the `x ^ λₖ` if and only if `q` is one of the `λₖ` or the series diverges.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable`: the full Müntz theorem in `L²[0, 1]`.

## References

* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, Theorem 4.2.2, p. 171, proof pp. 173–174.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1, p. 345.
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ} {q : ℝ}

/-- For `a, b > 0` the terms `4ab / (a + b) ^ 2` and `a / (a ^ 2 + 1)` are summable together. -/
private theorem summable_mul_div_add_sq_iff {a : ι → ℝ} (ha : ∀ k, 0 < a k) {b : ℝ} (hb : 0 < b) :
    Summable (fun k ↦ 4 * a k * b / (a k + b) ^ 2) ↔ Summable fun k ↦ a k / (a k ^ 2 + 1) := by
  refine ⟨fun h ↦ .of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (h.mul_left ((1 + b ^ 2) / (2 * b))),
    fun h ↦ .of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (h.mul_left (4 * b * (1 + (b ^ 2)⁻¹)))⟩
  · have := ha k
    positivity
  · have := ha k
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_pos this hb).le (sq_nonneg (a k - b)),
      mul_nonneg (mul_pos this hb).le (sq_nonneg (a k * b)), mul_pos this hb]
  · have := ha k
    positivity
  · have := ha k
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : a k ^ 2 + 1 ≤ (1 + (b ^ 2)⁻¹) * (a k + b) ^ 2 := by
      have h2 : (b ^ 2)⁻¹ * b ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      have h3 : 0 < (b ^ 2)⁻¹ := by positivity
      nlinarith [mul_pos this hb, mul_nonneg h3.le (sq_nonneg (a k)),
        mul_nonneg h3.le (mul_pos this hb).le, sq_nonneg b]
    calc 4 * a k * b * (a k ^ 2 + 1) ≤ 4 * a k * b * ((1 + (b ^ 2)⁻¹) * (a k + b) ^ 2) := by gcongr
      _ = _ := by ring

/-- Approximation of `x ^ q` in `L²[0, 1]` by combinations of the `x ^ λₖ`, `k ∈ s`, within `ε`,
in terms of the squared distance. -/
private theorem exists_eLpNorm_rpow_sub_lt_iff_prod (hq : -1 / 2 < q) (hlam : ∀ k, -1 / 2 < lam k)
    (hinj : Function.Injective lam) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    (∃ c : ι → ℝ, eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2
        (volume.restrict (Ioo 0 1)) < ENNReal.ofReal ε) ↔
      (2 * q + 1)⁻¹ * ∏ k ∈ s, ((q - lam k) / (q + lam k + 1)) ^ 2 < ε ^ 2 := by
  classical
  -- The `L²` seminorm of the error is the square root of an integral over `[0, 1]`.
  have hnorm (c : ι → ℝ) : eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2
        (volume.restrict (Ioo 0 1)) < ENNReal.ofReal ε ↔
      ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k : s, c k * x ^ lam k) ^ 2 < ε ^ 2 := by
    have hF : MemLp (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Ioo 0 1)) :=
      (memLp_two_rpow_Ioo hq).sub
        (memLp_finsetSum _ fun k _ ↦ (memLp_two_rpow_Ioo (hlam k)).const_mul (c k))
    have hs (x : ℝ) := s.sum_coe_sort fun k ↦ c k * x ^ lam k
    simp_rw [hs]
    rw [← L2.norm_sq_eq_intervalIntegral_sq_of_ae_eq zero_le_one hF.coeFn_toLp,
      sq_lt_sq₀ (norm_nonneg _) hε.le,
      ← Lp.eNorm_toLp hF, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε]
  rw [← s.prod_coe_sort, ← iInf_integral_sq_rpow_sub_sum hq (fun k : s ↦ hlam k)
    (hinj.comp Subtype.val_injective)]
  simp_rw [hnorm]
  refine ⟨fun ⟨c, hc⟩ ↦ (ciInf_le ⟨0, ?_⟩ fun k : s ↦ c k).trans_lt hc, fun h ↦ ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  · obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
    exact ⟨fun k ↦ if hk : k ∈ s then c ⟨k, hk⟩ else 0, by simpa using hc⟩

/-- **Powers in the closed span of powers.** For `q > -1/2` and distinct exponents `λₖ > -1/2`,
the power `x ^ q` is an `L²[0, 1]` limit of finite combinations of the `x ^ λₖ` if and only if `q`
is one of the `λₖ` or `∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞`. -/
theorem forall_exists_eLpNorm_rpow_sub_lt_iff (hq : -1 / 2 < q) (hlam : ∀ k, -1 / 2 < lam k)
    (hinj : Function.Injective lam) :
    (∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε) ↔
      q ∈ range lam ∨ ¬Summable fun k ↦ (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1) := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hb : 0 < 2 * q + 1 := by linarith
  have ha k : 0 < 2 * lam k + 1 := by linarith [hlam k]
  set u : ι → ℝ := fun k ↦ 4 * (2 * lam k + 1) * (2 * q + 1) / (2 * lam k + 1 + (2 * q + 1)) ^ 2
  have hu k : ((q - lam k) / (q + lam k + 1)) ^ 2 = 1 - u k := by
    have : q + lam k + 1 ≠ 0 := by linarith [hlam k]
    have h2 : 2 * lam k + 1 + (2 * q + 1) = 2 * (q + lam k + 1) := by ring
    simp only [u, h2]
    field_simp
    ring
  have hu0 k : 0 ≤ u k := by
    have := ha k
    positivity
  have hu1 k : u k ≤ 1 := by linarith [hu k, sq_nonneg ((q - lam k) / (q + lam k + 1))]
  have hu1_iff : (∃ k, u k = 1) ↔ q ∈ range lam := exists_congr fun k ↦ by
    have : q + lam k + 1 ≠ 0 := by linarith [hlam k]
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← hu k, sq_eq_zero_iff, div_eq_zero_iff,
      or_iff_left this, sub_eq_zero, eq_comm]
  rw [← summable_mul_div_add_sq_iff ha hb, ← hu1_iff, ← hasProd_one_sub_zero_iff hu0 hu1]
  have hanti : Antitone fun s : Finset ι ↦ ∏ k ∈ s, (1 - u k) := fun s t hst ↦
    prod_le_prod_of_subset_of_le_one₀ hst (fun k _ ↦ sub_nonneg.2 (hu1 k))
      fun k _ _ ↦ sub_le_self _ (hu0 k)
  have hprod (s : Finset ι) : 0 ≤ ∏ k ∈ s, (1 - u k) := prod_nonneg fun k _ ↦ sub_nonneg.2 (hu1 k)
  have key {ε : ℝ} (hε : 0 < ε) (s : Finset ι) :=
    exists_eLpNorm_rpow_sub_lt_iff_prod hq hlam hinj s hε
  simp_rw [hu] at key
  refine ⟨fun h ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine tendsto_atTop_isGLB hanti ⟨forall_mem_range.2 hprod, fun B hB ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨s, hs⟩ := h (√((2 * q + 1)⁻¹ * η)) (by positivity)
    rw [key (by positivity), Real.sq_sqrt (by positivity)] at hs
    rw [zero_add]
    exact (hB (mem_range_self s)).trans (lt_of_mul_lt_mul_left hs (by positivity)).le
  · obtain ⟨s, hs⟩ := (h.eventually_lt_const (u := (2 * q + 1) * ε ^ 2) (by positivity)).exists
    exact ⟨s, (key hε s).2 (by rwa [inv_mul_lt_iff₀ hb])⟩

/-- **The full Müntz theorem in `L²[0, 1]`.** For distinct exponents `λₖ > -1/2`, every function in
`L²[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ` if and only if
`∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞`. -/
theorem forall_exists_eLpNorm_sub_lt_iff_not_summable (hinj : Function.Injective lam)
    (hlam : ∀ k, -1 / 2 < lam k) :
    (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
        ∃ s : Finset ι, ∃ c : ι → ℝ,
          eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Icc 0 1)) <
            ENNReal.ofReal ε) ↔
      ¬Summable fun k ↦ (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1) := by
  have hmem {r : ℝ} (hr : -1 / 2 < r) := memLp_two_rpow_Ioo hr
  rw [restrict_Ioo_eq_restrict_Icc] at hmem
  refine ⟨fun h hsum ↦ ?_, fun hsum ↦ ?_⟩
  · -- There are countably many `λₖ`, so some `q ∈ (0, 1)` is not among them.
    have hι : Countable ι := by
      rw [← countable_univ_iff]
      refine hsum.countable_support.mono fun k _ ↦ ?_
      have : 0 < 2 * lam k + 1 := by linarith [hlam k]
      exact (by positivity : (0 : ℝ) < (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1)).ne'
    obtain ⟨q, hqr, hq⟩ := (Set.Countable.dense_compl ℝ (countable_range lam)).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.2 (zero_lt_one (α := ℝ)))
    have hq' : -1 / 2 < q := by linarith [hq.1]
    exact ((forall_exists_eLpNorm_rpow_sub_lt_iff hq' hlam hinj).1
      (h _ (hmem hq'))).elim hqr fun h ↦ h hsum
  · -- The closed span contains every natural power, hence every polynomial.
    have hv k := hmem (hlam k)
    simp_rw [← smul_eq_mul]
    rw [← Lp.topologicalClosure_span_range_toLp_eq_top_iff hv]
    set V := (Submodule.span ℝ (range fun k ↦ (hv k).toLp _)).topologicalClosure
    have hpow (n : ℕ) : MemLp (fun x : ℝ ↦ x ^ n) 2 (volume.restrict (Icc 0 1)) := by
      simpa only [Real.rpow_natCast] using
        hmem (r := n) (by linarith [n.cast_nonneg (α := ℝ)])
    have hpowV (n : ℕ) : (hpow n).toLp _ ∈ V := by
      refine ((hpow n).toLp_mem_topologicalClosure_span_range_iff (𝕜 := ℝ) hv).2 ?_
      simpa only [Real.rpow_natCast, smul_eq_mul] using
        (forall_exists_eLpNorm_rpow_sub_lt_iff (q := n)
          (by linarith [n.cast_nonneg (α := ℝ)]) hlam hinj).2 (.inr hsum)
    refine top_le_iff.1 <| ((Lp.topologicalClosure_span_range_toLp_eq_top_iff hpow).2
      fun f hf ε hε ↦ ?_).ge.trans <| Submodule.topologicalClosure_minimal _
        (Submodule.span_le.2 <| range_subset_iff.2 hpowV) (Submodule.isClosed_topologicalClosure _)
    obtain ⟨P, hP⟩ := hf.exists_polynomial_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.2 hε).ne'
    exact ⟨P.support, P.coeff, by simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def,
      smul_eq_mul] using hP⟩

end TauCeti
