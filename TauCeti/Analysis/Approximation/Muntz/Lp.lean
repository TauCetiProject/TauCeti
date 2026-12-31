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
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Approximation.Muntz.FullL2
import TauCeti.Analysis.Approximation.Muntz.Szasz
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Rpow.Sum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.PolynomialDense
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Müntz theorem in `Lᵖ[0, 1]`

Let `1 ≤ p < ∞` and let `λₖ` be distinct exponents, each equal to `0` or at least some `δ > 0`.
Every function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ` exactly when
`∑ₖ 1 / λₖ = ∞`, where a zero exponent contributes `1 / 0 = 0`.

Sufficiency comes from the Müntz–Szász theorem in `C[0, 1]` (`TauCeti.dense_span_one_rpow_iff`),
applied to the positive exponents. If `c + ∑ cₖ x ^ λₖ` is uniformly within `ε` of a continuous
function vanishing at `0`, evaluation at `0` gives `|c| < ε`, so the combination of the powers
alone is within `2ε`. Uniform approximation on `[0, 1]` is approximation in `Lᵖ[0, 1]`, so every
monomial `x ^ m`, `m ≥ 1`, lies in the closed span of the powers. So does the constant `1`, which
continuous functions vanishing at `0` approximate in `Lᵖ[0, 1]` because `p < ∞`. The polynomials
are dense in `Lᵖ[0, 1]` (`TauCeti.topologicalClosure_span_range_toLp_pow_eq_top`).

For the necessity, the `L¹` norm on `[0, 1]` is at most the `Lᵖ` norm. Approximating `t ^ q`,
`0 < q < 1`, by `∑ cₖ t ^ λₖ` and integrating over `[0, x]` approximates `x ^ (q + 1)` uniformly on
`[0, 1]` by combinations of the powers `x ^ (λₖ + 1)`. The full Müntz theorem in `L²[0, 1]`
(`TauCeti.forall_exists_eLpNorm_rpow_sub_lt_iff`) for these exponents then gives
`∑ₖ (2λₖ + 3) / ((2λₖ + 3) ^ 2 + 1) = ∞`, which forces `∑ₖ 1 / λₖ = ∞`. The necessity needs
neither the bound `δ` nor `p < ∞`.

## Main results

* `TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_sub_lt`: for `1 ≤ p` and distinct
  exponents `λₖ > -1`, if the powers `x ^ λₖ` span a dense subspace of `Lᵖ[0, 1]`, then
  `∑ₖ 1 / λₖ = ∞`.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div`: the Müntz theorem in
  `Lᵖ[0, 1]`, for exponents indexed by any type.

## References

* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, Theorem 4.2.4, p. 172.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1 and the remark after it,
  p. 345, and the proof of the `Lᵖ` case, p. 347.
-/

public section

open MeasureTheory Set Finset Function Submodule Filter
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ}

/-- **Uniform approximation on `[0, 1]` is approximation in `Lᵖ[0, 1]`.** A function bounded by
`C` on `[0, 1]` has `Lᵖ[0, 1]` norm at most `C`. -/
private theorem eLpNorm_le_ofReal_of_forall_norm_le {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 1))) {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ C) :
    eLpNorm f p (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal C := by
  refine (eLpNorm_le_of_ae_bound hf
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall h))).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- **Dropping the constant.** If the span of `1` and powers `x ^ λₖ` with `λₖ ≠ 0` is dense in
`C[0, 1]`, then a continuous function `G` with `G 0 = 0` is a limit in `Lᵖ[0, 1]` of finite
combinations of the powers `x ^ λₖ` alone. -/
private theorem exists_eLpNorm_sub_sum_lt {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k) (hlam : ∀ k, lam k ≠ 0)
    (hd : Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ))) (p : ℝ≥0∞)
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ G x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε := by
  let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ G x, hG.comp continuous_subtypeVal⟩
  obtain ⟨v, hv, hgv⟩ := hd.exists_dist_lt g (half_pos hε)
  obtain ⟨a, w, hw, rfl⟩ := mem_span_insert.1 hv
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  -- Pointwise, `G` is within `ε / 2` of `a + ∑ cₖ x ^ λₖ`.
  have hpt (x : Icc (0 : ℝ) 1) :
      |G x - (a + ∑ k ∈ c.support, c k * (x : ℝ) ^ lam k)| < ε / 2 := by
    have := (ContinuousMap.dist_apply_le_dist x).trans_lt hgv
    simpa [g, Finsupp.sum, hf, Real.dist_eq] using this
  -- At `0` every power vanishes, so `|a| < ε / 2`.
  have ha : |a| < ε / 2 := by
    have h0 := hpt ⟨0, left_mem_Icc.2 zero_le_one⟩
    rwa [Finset.sum_eq_zero fun k _ ↦ by rw [Real.zero_rpow (hlam k), mul_zero], hG0, add_zero,
      zero_sub, abs_neg] at h0
  refine ⟨c.support, c, (eLpNorm_le_ofReal_of_forall_norm_le (C := ε / 2 + |a|)
    (hG.measurable.sub (by fun_prop)).aestronglyMeasurable fun x hx ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))⟩
  have := hpt ⟨x, hx⟩
  calc ‖G x - ∑ k ∈ c.support, c k * x ^ lam k‖
      = |G x - ∑ k ∈ c.support, c k * x ^ lam k| := Real.norm_eq_abs _
    _ = |(G x - (a + ∑ k ∈ c.support, c k * x ^ lam k)) + a| := by ring_nf
    _ ≤ |G x - (a + ∑ k ∈ c.support, c k * x ^ lam k)| + |a| := abs_add_le _ _
    _ ≤ ε / 2 + |a| := by gcongr

/-- For `p < ∞`, the constant `1` is a limit in `Lᵖ[0, 1]` of continuous functions vanishing at
`0`, such as `min 1 (x / η)` for small `η > 0`. -/
private theorem exists_eLpNorm_one_sub_lt {p : ℝ≥0∞} (hp : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → ℝ, Continuous G ∧ G 0 = 0 ∧
      eLpNorm (fun x ↦ 1 - G x) p (volume.restrict (Icc 0 1)) < ENNReal.ofReal ε := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨fun _ ↦ 0, continuous_const, rfl, by
      rw [eLpNorm_exponent_zero (by fun_prop)]
      exact ENNReal.ofReal_pos.2 hε⟩
  have ht : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set η := (ε / 2) ^ p.toReal
  have hη : 0 < η := by positivity
  refine ⟨fun x ↦ min 1 (x / η), by fun_prop, by simp, ?_⟩
  calc eLpNorm (fun x ↦ 1 - min 1 (x / η)) p (volume.restrict (Icc 0 1))
      ≤ eLpNorm ((Iio η).indicator fun _ ↦ (1 : ℝ)) p (volume.restrict (Icc 0 1)) := by
        refine eLpNorm_mono_ae (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2
          (.of_forall fun x hx ↦ ?_))
        have hx0 : 0 ≤ x / η := div_nonneg hx.1 hη.le
        by_cases hxη : x < η
        · rw [indicator_of_mem hxη, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
            abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
          linarith [le_min zero_le_one hx0]
        · rw [min_eq_left ((one_le_div hη).2 (not_lt.1 hxη)), sub_self, norm_zero]
          exact norm_nonneg _
    _ ≤ ‖(1 : ℝ)‖ₑ * volume.restrict (Icc 0 1) (Iio η) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le _ _ measurableSet_Iio.nullMeasurableSet
    _ ≤ ENNReal.ofReal η ^ (1 / p.toReal) := by
        rw [eNorm_one, one_mul]
        gcongr
        rw [Measure.restrict_apply measurableSet_Iio]
        refine (measure_mono (t := Ico 0 η)
          fun x (hx : x ∈ Iio η ∩ Icc 0 1) ↦ ⟨hx.2.1, hx.1⟩).trans_eq ?_
        rw [Real.volume_Ico, sub_zero]
    _ = ENNReal.ofReal (ε / 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hη.le (by positivity), one_div,
          Real.rpow_rpow_inv (by positivity) ht.ne']
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)

/-- **The constant term.** If the span of `1` and powers `x ^ λₖ` with `λₖ ≠ 0` is dense in
`C[0, 1]`, then for `1 ≤ p < ∞` the constant `1` is a limit in `Lᵖ[0, 1]` of finite combinations of
the powers `x ^ λₖ` alone. -/
private theorem exists_eLpNorm_one_sub_sum_lt {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k) (hlam : ∀ k, lam k ≠ 0)
    (hd : Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ))) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ 1 - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε := by
  obtain ⟨G, hG, hG0, hlt⟩ := exists_eLpNorm_one_sub_lt hp' (half_pos hε)
  obtain ⟨s, c, hsc⟩ := exists_eLpNorm_sub_sum_lt hf hlam hd p hG hG0 (half_pos hε)
  refine ⟨s, c, ?_⟩
  calc eLpNorm (fun x ↦ 1 - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1))
      = eLpNorm ((fun x ↦ 1 - G x) + fun x ↦ G x - ∑ k ∈ s, c k * x ^ lam k) p
          (volume.restrict (Icc 0 1)) := by
        congr 1
        ext x
        simp
    _ ≤ _ := eLpNorm_add_le hp
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hlt hsc
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Sufficiency in the `Lᵖ` Müntz theorem.** For `1 ≤ p < ∞` and distinct exponents, each `0`
or at least `δ > 0`, with `∑ₖ 1 / λₖ = ∞`, every function in `Lᵖ[0, 1]` is a limit of finite
combinations of the powers `x ^ λₖ`. -/
private theorem forall_exists_eLpNorm_sub_lt_of_not_summable {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hinj : Injective lam) {δ : ℝ} (hδ : 0 < δ) (hlam : ∀ k, lam k = 0 ∨ δ ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / lam k) :
    ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
      ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hnn k : 0 ≤ lam k := (hlam k).elim (·.ge) hδ.le.trans
  have hmemr {r : ℝ} (hr : 0 ≤ r) : MemLp (fun x : ℝ ↦ x ^ r) p (volume.restrict (Icc 0 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (memLp_rpow_restrict_Ioo_iff zero_lt_one hp').2
      (neg_one_lt_zero.trans_le (mul_nonneg hr ENNReal.toReal_nonneg))
  have hmem k := hmemr (hnn k)
  -- The positive exponents satisfy the hypotheses of the Müntz–Szász theorem.
  have hdP := (dense_span_one_rpow_iff (lam := fun k : {k // lam k ≠ 0} ↦ lam k)
    (hinj.comp Subtype.val_injective) hδ fun k ↦ (hlam k).resolve_left k.property).2
      fun h ↦ hs <| (Subtype.val_injective.summable_iff fun k hk ↦ by
        rw [show lam k = 0 from by_contra fun h ↦ hk ⟨⟨k, h⟩, rfl⟩, div_zero]).1 h
  -- The closed span `V` of their powers in `Lᵖ[0, 1]` contains every monomial.
  set V := (span ℝ (range fun k : {k // lam k ≠ 0} ↦ (hmem k).toLp _)).topologicalClosure
  have hV {G : ℝ → ℝ} (hG : MemLp G p (volume.restrict (Icc 0 1)))
      (h : ∀ ε > (0 : ℝ), ∃ s : Finset {k // lam k ≠ 0}, ∃ c : {k // lam k ≠ 0} → ℝ,
        eLpNorm (fun x ↦ G x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε) :
      hG.toLp G ∈ V := by
    rw [← SetLike.mem_coe, topologicalClosure_coe,
      ← Lp.forall_exists_eLpNorm_sub_lt_iff_mem_closure_span hG
        fun k : {k // lam k ≠ 0} ↦ hmem k]
    simpa only [smul_eq_mul] using h
  have hpow (n : ℕ) : MemLp (fun x : ℝ ↦ x ^ n) p (volume.restrict (Icc 0 1)) := by
    simpa only [Real.rpow_natCast] using hmemr n.cast_nonneg
  have hpowV (n : ℕ) : (hpow n).toLp _ ∈ V := by
    refine hV _ fun ε hε ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [pow_zero] using
        exists_eLpNorm_one_sub_sum_lt (fun _ _ ↦ rfl) (fun k ↦ k.property) hdP hp hp' hε
    · exact exists_eLpNorm_sub_sum_lt (fun _ _ ↦ rfl) (fun k ↦ k.property) hdP p
        (continuous_pow n) (zero_pow hn.ne') hε
  have hVtop : V = ⊤ := top_le_iff.1 <|
    (topologicalClosure_span_range_toLp_pow_eq_top (a := 0) (b := 1)
      (ae_restrict_mem measurableSet_Icc) hp' hpow).ge.trans <|
    topologicalClosure_minimal _ (span_le.2 <| range_subset_iff.2 hpowV)
      (isClosed_topologicalClosure _)
  -- The closed span of all the powers contains `V`.
  have := (Lp.topologicalClosure_span_range_toLp_eq_top_iff (𝕜 := ℝ) hmem).1 <| top_le_iff.1 <|
    hVtop.ge.trans <| topologicalClosure_mono <| span_mono <|
      range_subset_iff.2 fun k ↦ ⟨k.val, rfl⟩
  simpa only [smul_eq_mul] using this

/-- **The integration step.** If `t ^ q`, `q > -1`, is a limit in `Lᵖ[0, 1]`, `1 ≤ p`, of finite
combinations of powers `t ^ λₖ` with `λₖ > -1`, then `x ^ (q + 1)` is a uniform limit on `[0, 1]`,
hence a limit in `L²[0, 1]`, of finite combinations of the powers `x ^ (λₖ + 1)`. -/
private theorem exists_eLpNorm_rpow_add_one_sub_lt {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlam : ∀ k, -1 < lam k) {q : ℝ} (hq : -1 < q)
    (h : ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun t ↦ t ^ q - ∑ k ∈ s, c k * t ^ lam k) p (volume.restrict (Icc 0 1)) <
        ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ x ^ (q + 1) - ∑ k ∈ s, c k * x ^ (lam k + 1)) 2
        (volume.restrict (Icc 0 1)) < ENNReal.ofReal ε := by
  have hq1 : 0 < q + 1 := by linarith
  obtain ⟨s, c, hsc⟩ := h (ε / (2 * (q + 1))) (by positivity)
  have hB := (eLpNorm_le_eLpNorm_of_exponent_le hp).trans hsc.le
  refine ⟨s, fun k ↦ (q + 1) * c k / (lam k + 1), (eLpNorm_le_ofReal_of_forall_norm_le
    (C := ε / 2) (by fun_prop) fun x hx ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))⟩
  -- Pointwise, the error is `q + 1` times the integral over `[0, x]` of the `Lᵖ` error.
  have hint := mul_integral_rpow_sub_sum (lam := fun k ↦ lam k + 1) (q := q + 1) hq1 s
    (fun k _ ↦ by linarith [hlam k]) c x
  simp only [add_sub_cancel_right] at hint
  rw [Real.norm_eq_abs, ← hint, abs_mul, abs_of_pos hq1]
  have hre : ‖∫ t in (0 : ℝ)..x, (t ^ q - ∑ k ∈ s, c k * t ^ lam k)‖ ≤ ε / (2 * (q + 1)) := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le (by positivity) ?_
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)) le_rfl)).trans hB
  calc (q + 1) * |∫ t in (0 : ℝ)..x, (t ^ q - ∑ k ∈ s, c k * t ^ lam k)|
      ≤ (q + 1) * (ε / (2 * (q + 1))) := by
        gcongr
        exact (Real.norm_eq_abs _).symm.trans_le hre
    _ = ε / 2 := by field_simp

/-- **Necessity in the `Lᵖ` Müntz theorem.** For `1 ≤ p` and distinct exponents `λₖ > -1`, if
every function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ`, then
`∑ₖ 1 / λₖ = ∞`; a zero exponent contributes `1 / 0 = 0` to the series. -/
theorem not_summable_one_div_of_forall_exists_eLpNorm_sub_lt {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hinj : Injective lam) (hlam : ∀ k, -1 < lam k)
    (h : ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
      ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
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
  obtain ⟨q, ⟨hq0, hq1⟩, hqE⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff (hE.image lam)).nonempty
  have hq k : lam k ≠ q := by
    rintro rfl
    by_cases hk : k ∈ E
    · exact hqE (mem_image_of_mem lam hk)
    · linarith [hgt k hk]
  -- `t ^ q` is bounded by `1` on `[0, 1]`, so it has `Lᵖ` approximations by the `t ^ λₖ`, which
  -- integrate to approximations of `x ^ (q + 1)` by the `x ^ (λₖ + 1)`.
  have hmem : MemLp (fun t : ℝ ↦ t ^ q) p (volume.restrict (Icc 0 1)) :=
    .of_bound (by fun_prop : Measurable fun t : ℝ ↦ t ^ q).aestronglyMeasurable 1
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1 q)]
        exact Real.rpow_le_one ht.1 ht.2 hq0.le))
  have hL2 (ε : ℝ) (hε : 0 < ε) :=
    exists_eLpNorm_rpow_add_one_sub_lt hp hlam (by linarith) (h _ hmem) hε
  -- So the full Müntz theorem in `L²` applies to the exponents `λₖ + 1`.
  rcases (forall_exists_eLpNorm_rpow_sub_lt_iff (lam := fun k ↦ lam k + 1) (q := q + 1)
      (by linarith) (fun k ↦ by linarith [hlam k])
      fun a b hab ↦ hinj (by simpa using hab)).1 hL2 with ⟨k, hk⟩ | hns
  · exact hq k (by simpa using hk)
  · refine hns (hsum.of_norm_bounded_eventually (eventually_cofinite.2 (hE.subset fun k hk ↦ ?_)))
    by_contra hkE
    have h1 := hgt k hkE
    refine hk ?_
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **The Müntz theorem in `Lᵖ[0, 1]`.** For `1 ≤ p < ∞` and distinct exponents `λₖ`, each `0` or
at least some `δ > 0`, every function in `Lᵖ[0, 1]` is a limit of finite combinations of the
powers `x ^ λₖ` exactly when `∑ₖ 1 / λₖ = ∞`; a zero exponent contributes `1 / 0 = 0` to the
series. -/
theorem forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hinj : Injective lam) {δ : ℝ} (hδ : 0 < δ)
    (hlam : ∀ k, lam k = 0 ∨ δ ≤ lam k) :
    (∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
        ∃ s : Finset ι, ∃ c : ι → ℝ,
          eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
            ENNReal.ofReal ε) ↔
      ¬Summable fun k ↦ 1 / lam k :=
  ⟨not_summable_one_div_of_forall_exists_eLpNorm_sub_lt hp hinj fun k ↦ by
      rcases hlam k with h | h <;> linarith,
    forall_exists_eLpNorm_sub_lt_of_not_summable hp hp' hinj hδ hlam⟩

end TauCeti
