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
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Approximation.Muntz.FullL2
import TauCeti.Analysis.Approximation.Muntz.Szasz
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.SpecialFunctions.Integrals.Rpow.Sum
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Müntz theorem in `Lᵖ[0, 1]`

Let `1 ≤ p < ∞` and let `λₖ` be distinct exponents, each equal to `0` or at least some `δ > 0`.
Every function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ` exactly when
`∑ₖ 1 / λₖ = ∞`, where a zero exponent contributes `1 / 0 = 0`.

Sufficiency comes from the Müntz–Szász theorem in `C[0, 1]` (`TauCeti.dense_span_one_rpow_iff`),
applied to the positive exponents. If `c + ∑ cₖ x ^ λₖ` is uniformly within `ε` of a continuous
function vanishing at `0`, evaluation at `0` gives `|c| < ε`, so the combination of the powers
alone is within `2ε`. Uniform approximation on `[0, 1]` is approximation in `Lᵖ[0, 1]`. Since
`p < ∞`, test functions on `(0, 1)`, which are continuous and vanish at `0`, are dense in
`Lᵖ[0, 1]` (`TestFunction.exists_seq_tendsto_eLpNorm_sub`).

For the necessity, approximating `t ^ q`, `0 < q < 1`, by `∑ cₖ t ^ λₖ` in `Lᵖ[0, 1]` and
integrating over `[0, x]` approximates `x ^ (q + 1)` uniformly on `[0, 1]` by combinations of the
powers `x ^ (λₖ + 1)` (`TauCeti.abs_rpow_sub_sum_le_of_eLpNorm_le`). The full Müntz theorem in
`L²[0, 1]`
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
  refine ⟨c.support, c, (eLpNorm_le_ofReal_of_ae_norm_le (C := ε / 2 + |a|)
    (hG.measurable.sub (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx ↦ ?_)) p).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))⟩
  have := hpt ⟨x, hx⟩
  calc ‖G x - ∑ k ∈ c.support, c k * x ^ lam k‖
      = |G x - ∑ k ∈ c.support, c k * x ^ lam k| := Real.norm_eq_abs _
    _ = |(G x - (a + ∑ k ∈ c.support, c k * x ^ lam k)) + a| := by ring_nf
    _ ≤ |G x - (a + ∑ k ∈ c.support, c k * x ^ lam k)| + |a| := abs_add_le _ _
    _ ≤ ε / 2 + |a| := by gcongr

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
  intro f hf ε hε
  have : Fact (1 ≤ p) := ⟨hp⟩
  -- The positive exponents satisfy the hypotheses of the Müntz–Szász theorem.
  have hdP := (dense_span_one_rpow_iff (lam := fun k : {k // lam k ≠ 0} ↦ lam k)
    (hinj.comp Subtype.val_injective) hδ fun k ↦ (hlam k).resolve_left k.property).2
      fun h ↦ hs <| (Subtype.val_injective.summable_iff fun k hk ↦ by
        rw [show lam k = 0 from by_contra fun h ↦ hk ⟨⟨k, h⟩, rfl⟩, div_zero]).1 h
  -- A test function `φ` on `(0, 1)` is within `ε / 2` of `f` in `Lᵖ[0, 1]`; it vanishes at `0`.
  rw [← restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨φ, hφ⟩ := TestFunction.exists_seq_tendsto_eLpNorm_sub (n := ⊤)
    (Ω := ⟨Ioo 0 1, isOpen_Ioo⟩) (μ := volume) hp' hf
  obtain ⟨N, hN⟩ := (hφ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  rw [eLpNorm_sub_comm] at hN
  change eLpNorm _ p (volume.restrict (Ioo 0 1)) < _ at hN
  rw [restrict_Ioo_eq_restrict_Icc] at hN
  have hφ0 : φ N 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl _ ((φ N).tsupport_subset h).1
  -- The powers `x ^ λₖ`, `λₖ ≠ 0`, are within `ε / 2` of `φ`.
  obtain ⟨s, c, hsc⟩ := exists_eLpNorm_sub_sum_lt (fun _ _ ↦ rfl) (fun k ↦ k.property) hdP p
    (φ N).continuous hφ0 (half_pos hε)
  refine ⟨s.map (Embedding.subtype _), fun k ↦ if h : lam k = 0 then 0 else c ⟨k, h⟩, ?_⟩
  calc eLpNorm (fun x ↦ f x - ∑ k ∈ s.map (Embedding.subtype _),
        (if h : lam k = 0 then 0 else c ⟨k, h⟩) * x ^ lam k) p (volume.restrict (Icc 0 1))
      = eLpNorm ((f - ⇑(φ N)) + fun x ↦ φ N x - ∑ k ∈ s, c k * x ^ lam k) p
          (volume.restrict (Icc 0 1)) := by
        congr 1
        ext x
        simp only [Finset.sum_map, Embedding.coe_subtype, Pi.add_apply, Pi.sub_apply,
          sub_add_sub_cancel]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.property]
    _ ≤ _ := eLpNorm_add_le hp
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hN hsc
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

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
  refine ⟨s, fun k ↦ (q + 1) * c k / (lam k + 1), (eLpNorm_le_ofReal_of_ae_norm_le
    (C := (q + 1) * (ε / (2 * (q + 1)))) (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2
      (.of_forall fun x hx ↦ ?_)) 2).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by field_simp; linarith))⟩
  -- Pointwise, the error is `q + 1` times the integral over `[0, x]` of the `Lᵖ` error.
  rw [Real.norm_eq_abs]
  exact abs_rpow_sub_sum_le_of_eLpNorm_le (lam := fun k ↦ lam k + 1) hp hq1
    (fun k _ ↦ by linarith [hlam k]) c (by positivity)
    (by simpa only [add_sub_cancel_right] using hsc.le) hx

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
