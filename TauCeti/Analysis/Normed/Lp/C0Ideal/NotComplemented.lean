/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Lp.C0Ideal
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Measure.AddContent.Phillips

/-!
# `c₀` is not complemented in `ℓ^∞`

There is no bounded linear projection `P` of `ℓ^∞` onto its closed subspace `c₀`. For such a `P` the
finitely additive measures `μ n s = (P 1_s) n` on `ℕ` are bounded by `‖P‖`, and
`μ n s → 0` for every `s` since `P 1_s ∈ c₀`. By Phillips' lemma `∑ k, |μ n {k}| → 0`, but
`μ n {n} = 1` since `P` fixes the unit vectors.

## Main statement

* `lp.not_exists_projection_c0Ideal`: `c₀` is not complemented in `ℓ^∞`.

## References

* R. S. Phillips, *On linear transformations*, Trans. Amer. Math. Soc. 48 (1940).
-/

public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace lp

/-- The indicator function of `s`, as a bounded sequence. -/
private noncomputable def ind (s : Set ℕ) : lp (fun _ : ℕ => ℂ) ∞ :=
  ⟨s.indicator 1, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact (norm_indicator_le_norm_self _ k).trans (by simp)⟩⟩

private theorem ind_apply (s : Set ℕ) (k : ℕ) : ind s k = s.indicator 1 k := (rfl)

private theorem norm_ind_le (s : Set ℕ) : ‖ind s‖ ≤ 1 :=
  norm_le_of_forall_le zero_le_one fun k => by
    rw [ind_apply]
    exact (norm_indicator_le_norm_self _ k).trans (by simp)

/-- The finitely additive measure `s ↦ φ 1_s` of a functional `φ` on `ℓ^∞`. -/
private noncomputable def content (φ : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] ℂ) :
    AddContent ℂ (univ : Set (Set ℕ)) where
  toFun s := φ (ind s)
  empty' := by
    rw [show ind ∅ = 0 from lp.ext (by ext k; simp [ind_apply]), map_zero]
  sUnion' I _ hI _ := by
    rw [← map_sum]
    congr 1
    refine lp.ext (funext fun k => ?_)
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [ind_apply]
    rw [sUnion_eq_biUnion]
    exact Finset.indicator_biUnion_apply I id hI k

private theorem norm_content_le {φ : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] ℂ} {M : ℝ} (hφ : ‖φ‖ ≤ M)
    (s : Set ℕ) : ‖content φ s‖ ≤ M :=
  (φ.le_of_opNorm_le_of_le hφ (norm_ind_le s)).trans_eq (mul_one M)

/-- **Phillips' theorem**: `c₀` is not complemented in `ℓ^∞`, that is, there is no bounded linear
projection of `ℓ^∞` onto `c₀`. -/
theorem not_exists_projection_c0Ideal :
    ¬ ∃ P : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞,
      (∀ a, P a ∈ c0Ideal fun _ : ℕ => ℂ) ∧ ∀ a ∈ c0Ideal fun _ : ℕ => ℂ, P a = a := by
  rintro ⟨P, hP, hPid⟩
  let φ (n : ℕ) : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] ℂ := evalCLM ℂ (fun _ : ℕ => ℂ) ∞ n ∘L P
  have hφ (n : ℕ) : ‖φ n‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun a => (norm_apply_le_norm ENNReal.top_ne_zero (P a) n).trans (P.le_opNorm a)
  have hlim := TauCeti.tendsto_tsum_norm_addContent_singleton (fun n => content (φ n))
    (fun n => norm_content_le (hφ n)) fun s => by
      have := mem_c0Ideal.mp (hP (ind s))
      rw [Nat.cofinite_eq_atTop] at this
      exact tendsto_zero_iff_norm_tendsto_zero.mpr this
  refine absurd (ge_of_tendsto' hlim fun n => ?_) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have hmem : ind {n} ∈ c0Ideal fun _ : ℕ => ℂ := by
    refine mem_c0Ideal.mpr (tendsto_const_nhds.congr' ?_)
    filter_upwards [(finite_singleton n).compl_mem_cofinite] with k hk
    simp [ind_apply, show k ≠ n from hk]
  have h1 : ‖content (φ n) {n}‖ = 1 := by
    change ‖P (ind {n}) n‖ = 1
    rw [hPid _ hmem]
    simp [ind_apply]
  rw [← h1]
  exact (TauCeti.summable_norm_addContent_singleton _ (norm_content_le (hφ n))).le_tsum n
    fun _ _ => norm_nonneg _

end lp
