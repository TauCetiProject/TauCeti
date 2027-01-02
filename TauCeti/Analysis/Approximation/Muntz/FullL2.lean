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
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Rpow.Sum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.PolynomialDense
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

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

For the necessity in `Lᵖ[0, 1]`, `1 ≤ p`, we may assume that the exponents are distinct. Integrating
an `Lᵖ` approximation of `t ^ q`, where `0 < q < 1` is not one of the `λₖ`, by `∑ cₖ t ^ λₖ` over
`[0, x]` approximates `x ^ (q + 1)` uniformly on `[0, 1]` by combinations of the powers
`x ^ (λₖ + 1)` (`TauCeti.abs_rpow_sub_sum_le_of_eLpNorm_le`). The `L²` result for these exponents
gives `∑ₖ (2λₖ + 3) / ((2λₖ + 3) ^ 2 + 1) = ∞`, so `∑ₖ 1 / λₖ` is not summable.

## Main results

* `TauCeti.forall_exists_eLpNorm_rpow_sub_lt_iff`: a power `x ^ q`, `q > -1/2`, is in the closed
  span of the `x ^ λₖ` if and only if `q` is one of the `λₖ` or the series diverges.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable`: the full Müntz theorem in `L²[0, 1]`.
* `TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt`: for `1 ≤ p` and exponents
  `λₖ > -1`, if every power `x ^ q`, `0 < q < 1`, is a limit in `Lᵖ[0, 1]` of finite combinations
  of the `x ^ λₖ`, then `∑ₖ 1 / λₖ` is not summable.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, Theorem 4.2.2, p. 171, proof pp. 173–174.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1, p. 345, and p. 347.
-/

public section

open MeasureTheory Set Finset Filter Topology Function
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ} {q : ℝ}

/-- **Powers in the closed span of powers.** For `q > -1/2` and distinct exponents `λₖ > -1/2`,
the power `x ^ q` is an `L²[0, 1]` limit of finite combinations of the `x ^ λₖ` if and only if `q`
is one of the `λₖ` or `∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞`. -/
theorem forall_exists_eLpNorm_rpow_sub_lt_iff (hq : -1 / 2 < q) (hlam : ∀ k, -1 / 2 < lam k)
    (hinj : Function.Injective lam) :
    (∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε) ↔
      q ∈ range lam ∨ ¬Summable fun k ↦ (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1) := by
  have hb : 0 < 2 * q + 1 := by linarith
  have ha k : 0 < 2 * lam k + 1 := by linarith [hlam k]
  set u : ι → ℝ := fun k ↦ 4 * (2 * q + 1) * ((2 * lam k + 1) / (2 * lam k + 1 + (2 * q + 1)) ^ 2)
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
    rw [eq_comm (a := u k), ← sub_eq_zero, ← hu k]
    simp [this, sub_eq_zero, eq_comm (a := q)]
  rw [← summable_div_add_sq_iff (fun k ↦ (ha k).le) hb,
    ← summable_mul_left_iff (a := 4 * (2 * q + 1)) (by positivity), ← hu1_iff,
    ← hasProd_one_sub_zero_iff hu0 hu1]
  have hanti : Antitone fun s : Finset ι ↦ ∏ k ∈ s, (1 - u k) :=
    prod_anti_set_of_le_one₀ (fun k ↦ sub_nonneg.2 (hu1 k)) fun k ↦ sub_le_self _ (hu0 k)
  have hprod (s : Finset ι) : 0 ≤ ∏ k ∈ s, (1 - u k) := prod_nonneg fun k _ ↦ sub_nonneg.2 (hu1 k)
  have key {ε : ℝ} (hε : 0 < ε) (s : Finset ι) :=
    exists_eLpNorm_rpow_sub_lt_iff_prod (s := s) hq (fun k _ ↦ hlam k) hinj.injOn hε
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
  have hmem {r : ℝ} (hr : -1 / 2 < r) := memLp_two_rpow_restrict_Ioo hr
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
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
        ← Lp.forall_exists_eLpNorm_sub_lt_iff_mem_closure_span (hpow n) hv]
      simpa only [Real.rpow_natCast, smul_eq_mul] using
        (forall_exists_eLpNorm_rpow_sub_lt_iff (q := n)
          (by linarith [n.cast_nonneg (α := ℝ)]) hlam hinj).2 (.inr hsum)
    refine top_le_iff.1 <| (topologicalClosure_span_range_toLp_pow_eq_top (a := 0) (b := 1)
      (ae_restrict_mem measurableSet_Icc) ENNReal.ofNat_ne_top hpow).ge.trans <|
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 <| range_subset_iff.2 hpowV)
        (Submodule.isClosed_topologicalClosure _)

/-- **The integration step.** If `t ^ q`, `q > -1`, is a limit in `Lᵖ[0, 1]`, `1 ≤ p`, of finite
combinations of powers `t ^ λₖ` with `λₖ > -1`, then `x ^ (q + 1)` is a uniform limit on `[0, 1]`,
hence a limit in `L²[0, 1]`, of finite combinations of the powers `x ^ (λₖ + 1)`. -/
private theorem exists_eLpNorm_rpow_add_one_sub_lt {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlam : ∀ k, -1 < lam k) (hq : -1 < q)
    (h : ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun t ↦ t ^ q - ∑ k ∈ s, c k * t ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ x ^ (q + 1) - ∑ k ∈ s, c k * x ^ (lam k + 1)) 2
        (volume.restrict (Icc 0 1)) < ENNReal.ofReal ε := by
  have hq1 : 0 < q + 1 := by linarith
  obtain ⟨s, c, hsc⟩ := h (ε / (2 * (q + 1))) (by positivity)
  refine ⟨s, fun k ↦ (q + 1) * c k / (lam k + 1), (eLpNorm_le_ofReal_of_ae_norm_le
    (C := (q + 1) * (ε / (2 * (q + 1)))) (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2
      (.of_forall fun x hx ↦ ?_)) 2).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by field_simp; linarith))⟩
  -- Pointwise, the error is `q + 1` times the integral over `[0, x]` of the `Lᵖ` error.
  rw [Real.norm_eq_abs]
  exact abs_rpow_sub_sum_le_of_eLpNorm_le (lam := fun k ↦ lam k + 1) hp hq1
    (fun k _ ↦ by linarith [hlam k]) c (by positivity)
    (by simpa only [add_sub_cancel_right] using hsc.le) hx

/-- **Necessity for distinct exponents.** The case of distinct exponents of
`not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt`. -/
private theorem not_summable_one_div_of_injective {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hinj : Injective lam) (hlam : ∀ k, -1 < lam k)
    (h : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε) :
    ¬Summable fun k ↦ 1 / lam k := by
  intro hsum
  -- Outside a finite set `E` of indices, `λₖ > 1`: `1 / λₖ → 0` and at most one `λₖ` is `0`.
  set E : Set ι := {k | ¬|1 / lam k| < 1} ∪ lam ⁻¹' {0}
  have hE : E.Finite :=
    (eventually_cofinite.mp (hsum.tendsto_cofinite_zero.eventually
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)))).union
      (subsingleton_singleton.preimage hinj).finite
  have hgt k (hk : k ∉ E) : 1 < lam k := by
    simp only [E, mem_union, mem_ofPred_eq, not_lt, Set.mem_preimage, mem_singleton_iff, not_or,
      not_le] at hk
    rw [abs_div, abs_one, div_lt_one (abs_pos.2 hk.2)] at hk
    rcases lt_abs.1 hk.1 with h | h
    · exact h
    · linarith [hlam k]
  -- Some `q ∈ (0, 1)` is not among the `λₖ`.
  obtain ⟨q, hq, hqE⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff (hE.image lam)).nonempty
  have hqlam k : lam k ≠ q := by
    rintro rfl
    by_cases hk : k ∈ E
    · exact hqE (mem_image_of_mem lam hk)
    · linarith [hgt k hk, hq.2]
  -- The `Lᵖ` approximations of `t ^ q` by the `t ^ λₖ` integrate to `L²` approximations of
  -- `x ^ (q + 1)` by the `x ^ (λₖ + 1)`, so the full Müntz theorem in `L²` applies to the
  -- exponents `λₖ + 1`.
  rcases (forall_exists_eLpNorm_rpow_sub_lt_iff (lam := fun k ↦ lam k + 1) (q := q + 1)
      (by linarith [hq.1]) (fun k ↦ by linarith [hlam k])
      fun a b hab ↦ hinj (by simpa using hab)).1
      (fun ε hε ↦ exists_eLpNorm_rpow_add_one_sub_lt hp hlam (by linarith [hq.1]) (h q hq) hε) with
    ⟨k, hk⟩ | hns
  · exact hqlam k (by simpa using hk)
  · refine hns (hsum.of_norm_bounded_eventually (eventually_cofinite.2 (hE.subset fun k hk ↦ ?_)))
    by_contra hkE
    have h1 := hgt k hkE
    refine hk ?_
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Necessity of the Müntz condition in `Lᵖ[0, 1]` for powers.** For `1 ≤ p` and exponents
`λₖ > -1`, if every power `x ^ q`, `0 < q < 1`, is a limit in `Lᵖ[0, 1]` of finite combinations of
the powers `x ^ λₖ`, then `∑ₖ 1 / λₖ` is not summable; a zero exponent contributes `1 / 0 = 0` to
the series. The exponents need not be distinct. -/
theorem not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlam : ∀ k, -1 < lam k)
    (h : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε) :
    ¬Summable fun k ↦ 1 / lam k := by
  classical
  intro hsum
  -- Pass to the distinct exponents, indexed by `range lam`.
  refine not_summable_one_div_of_injective (lam := ((↑) : range lam → ℝ)) hp
    Subtype.val_injective (Subtype.forall.2 (forall_mem_range.2 hlam)) (fun q hq ε hε ↦ ?_) ?_
  · obtain ⟨s, c, hsc⟩ := h q hq ε hε
    -- Collect the coefficients of equal exponents.
    refine ⟨s.image (rangeFactorization lam),
      fun r ↦ ∑ k ∈ s with rangeFactorization lam k = r, c k, ?_⟩
    convert hsc using 4 with x
    rw [← Finset.sum_fiberwise_of_maps_to (g := rangeFactorization lam)
      fun k hk ↦ Finset.mem_image_of_mem _ hk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← (Finset.mem_filter.1 hk).2, subtypeVal_rangeFactorization]
  · simpa only [comp_def, apply_rangeSplitting] using
      hsum.comp_injective (rangeSplitting_injective lam)

end TauCeti
