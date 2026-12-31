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
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Müntz theorem in `Lᵖ[0, 1]`

Let `1 ≤ p < ∞` and let `λₖ` be distinct exponents, each equal to `0` or at least some `δ > 0`.
Every function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ` exactly when
`∑ₖ 1 / λₖ = ∞`, where a zero exponent contributes `1 / 0 = 0`.

Sufficiency comes from the Müntz–Szász theorem in `C[0, 1]` (`TauCeti.dense_span_one_rpow_iff`),
applied to the positive exponents. If `c + ∑ cₖ x ^ λₖ` is uniformly within `ε` of a continuous
function vanishing at `0`, evaluation at `0` gives `|c| < ε`, so the combination of the powers
alone is within `2ε`. Uniform approximation on `[0, 1]` is approximation in `Lᵖ[0, 1]`
(`TauCeti.exists_eLpNorm_sub_sum_lt_of_dense_span_one_rpow`). Since `p < ∞`, test functions on
`(0, 1)`, which are continuous and vanish at `0`, are dense in `Lᵖ[0, 1]`
(`TestFunction.exists_seq_tendsto_eLpNorm_sub`).

For the necessity, the powers `t ^ q`, `0 < q < 1`, are continuous, hence in `Lᵖ[0, 1]`, so they
are limits of finite combinations of the `t ^ λₖ`; by
`TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt`, a consequence of the full
Müntz theorem in `L²[0, 1]`, `∑ₖ 1 / λₖ` is not summable. The necessity needs neither distinct
exponents, nor the bound `δ`, nor `p < ∞`.

## Main results

* `TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_sub_lt`: for `1 ≤ p` and
  exponents `λₖ > -1`, if the powers `x ^ λₖ` span a dense subspace of `Lᵖ[0, 1]`, then
  `∑ₖ 1 / λₖ` is not summable.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div`: the Müntz theorem in
  `Lᵖ[0, 1]`, for exponents indexed by any type.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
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
  rw [eLpNorm_sub_comm, TopologicalSpace.Opens.coe_mk, restrict_Ioo_eq_restrict_Icc] at hN
  have hφ0 : φ N 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl _ ((φ N).tsupport_subset h).1
  -- The powers `x ^ λₖ`, `λₖ ≠ 0`, are within `ε / 2` of `φ`.
  obtain ⟨s, c, hsc⟩ := exists_eLpNorm_sub_sum_lt_of_dense_span_one_rpow (fun _ _ ↦ rfl) hdP p
    (φ N).continuous.continuousOn hφ0 (half_pos hε)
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

/-- **Necessity in the `Lᵖ` Müntz theorem.** For `1 ≤ p` and exponents `λₖ > -1`, if every
function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ`, then
`∑ₖ 1 / λₖ` is not summable; a zero exponent contributes `1 / 0 = 0` to the series. The exponents
need not be distinct. For nonnegative exponents the conclusion says `∑ₖ 1 / λₖ = ∞`. -/
theorem not_summable_one_div_of_forall_exists_eLpNorm_sub_lt {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlam : ∀ k, -1 < lam k)
    (h : ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
      ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε) :
    ¬Summable fun k ↦ 1 / lam k :=
  not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt hp hlam fun _ hq ↦
    h _ ((Real.continuous_rpow_const hq.1.le).memLp_restrict_of_isBounded
      (Metric.isBounded_Icc 0 1) p)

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
  ⟨not_summable_one_div_of_forall_exists_eLpNorm_sub_lt hp fun k ↦ by
      rcases hlam k with h | h <;> linarith,
    forall_exists_eLpNorm_sub_lt_of_not_summable hp hp' hinj hδ hlam⟩

end TauCeti
