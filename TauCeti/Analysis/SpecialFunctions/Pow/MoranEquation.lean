/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The equation `∑ i, r i ^ s = 1`

For a finite family `r` of numbers in `[0, 1)`, this file studies the real solutions `s` of
*Moran's equation* `∑ i, r i ^ s = 1`. When the `r i` are the ratios of finitely many similarities,
its solution is the similarity dimension of the system, which is the Hausdorff dimension of the
attractor under the open set condition (theorem of Moran and Hutchinson).

* `NNReal.strictAnti_sum_rpow`: for a nonempty family of numbers in `(0, 1)`, the function
  `s ↦ ∑ i, r i ^ s` is strictly decreasing.
* `NNReal.existsUnique_sum_rpow_eq_one`: for such a family the equation has exactly one real
  solution. The function is continuous, takes the value `Fintype.card ι ≥ 1` at `s = 0` and tends
  to `0` at `+∞`.
* `NNReal.nonneg_of_sum_rpow_eq_one`: every solution is nonnegative, since for `s < 0` each
  positive term exceeds `1`; and `NNReal.eq_zero_iff_card_eq_one_of_sum_rpow_eq_one`: a solution
  is `0` exactly when the family has one member.
* `NNReal.sum_rpow_eq_one_iff_of_forall_eq`: when all `N` numbers equal `c ∈ (0, 1)`, the solution
  is `log N / log (1 / c)`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 5.1(2) and (3).
-/

public section

open Filter Finset Topology

namespace NNReal

variable {ι : Type*} [Fintype ι] {r : ι → ℝ≥0} {s : ℝ}

/-- For a nonempty finite family of numbers in `(0, 1)`, the sum `∑ i, r i ^ s` is strictly
decreasing in the exponent `s`. -/
theorem strictAnti_sum_rpow [Nonempty ι] (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    StrictAnti fun s : ℝ ↦ ∑ i, r i ^ s := fun _ _ hst ↦
  sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ rpow_lt_rpow_of_exponent_gt (hr₀ i) (hr₁ i) hst

/-- For a nonempty finite family of numbers in `(0, 1)`, there is exactly one real `s` with
`∑ i, r i ^ s = 1` (Hutchinson 1981, 5.1(2) and (3)). -/
theorem existsUnique_sum_rpow_eq_one [Nonempty ι] (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    ∃! s : ℝ, ∑ i, r i ^ s = 1 := by
  set f : ℝ → ℝ≥0 := fun s ↦ ∑ i, r i ^ s
  have hf : Continuous f := continuous_finsetSum _ fun i _ ↦
    continuous_iff_continuousAt.2 fun _ ↦
      (continuousAt_rpow (Or.inl (hr₀ i).ne')).comp (continuousAt_const.prodMk continuousAt_id)
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h (i : ι) : Tendsto (fun s : ℝ ↦ r i ^ s) atTop (𝓝 0) := by
      rw [← tendsto_coe, coe_zero]
      simp_rw [coe_rpow]
      exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith [(r i).coe_nonneg]) (mod_cast hr₁ i)
    simpa using tendsto_finsetSum univ fun i _ ↦ h i
  obtain ⟨T, hT, hT₀⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 0)).exists
  have h₀ : 1 ≤ f 0 := by
    simp only [f, rpow_zero, sum_const, card_univ, nsmul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hT₀ hf.continuousOn ⟨hT.le, h₀⟩
  exact ⟨s, hs, fun t ht ↦ (strictAnti_sum_rpow hr₀ hr₁).injective (ht.trans hs.symm)⟩

/-- A real solution `s` of `∑ i, r i ^ s = 1` for numbers `r i < 1` is nonnegative. No positivity
of the `r i` is needed. -/
theorem nonneg_of_sum_rpow_eq_one (hr₁ : ∀ i, r i < 1) (h : ∑ i, r i ^ s = 1) : 0 ≤ s := by
  by_contra! hs
  by_cases hr : ∃ i, r i ≠ 0
  · obtain ⟨i, hi⟩ := hr
    have h₁ : 1 < r i ^ s := one_lt_rpow_of_pos_of_lt_one_of_neg (pos_iff_ne_zero.2 hi) (hr₁ i) hs
    have h₂ : r i ^ s ≤ ∑ j, r j ^ s :=
      single_le_sum (f := fun j ↦ r j ^ s) (fun _ _ ↦ zero_le) (mem_univ i)
    exact (h₁.trans_le (h₂.trans_eq h)).false
  · simp only [not_exists, not_not] at hr
    simp [hr, zero_rpow hs.ne] at h

/-- A real solution `s` of `∑ i, r i ^ s = 1` for numbers `r i < 1` is `0` exactly when the family
has one member. -/
theorem eq_zero_iff_card_eq_one_of_sum_rpow_eq_one (hr₁ : ∀ i, r i < 1)
    (h : ∑ i, r i ^ s = 1) : s = 0 ↔ Fintype.card ι = 1 := by
  refine ⟨fun hs ↦ by simpa [hs] using h, fun hι ↦ ?_⟩
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hι
  have : Unique ι := ⟨⟨i⟩, hi⟩
  rw [Fintype.sum_unique] at h
  by_contra hs
  rcases eq_zero_or_pos (r default) with h₀ | h₀
  · simp [h₀, zero_rpow hs] at h
  · rcases lt_or_gt_of_ne hs with hs | hs
    · exact (one_lt_rpow_of_pos_of_lt_one_of_neg h₀ (hr₁ _) hs).ne' h
    · exact (rpow_lt_one (hr₁ _) hs).ne h

/-- When all `N` members of a nonempty finite family equal `c ∈ (0, 1)`, the solution of
`∑ i, r i ^ s = 1` is `s = log N / log (1 / c)`. -/
theorem sum_rpow_eq_one_iff_of_forall_eq [Nonempty ι] {c : ℝ≥0} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hr : ∀ i, r i = c) :
    ∑ i, r i ^ s = 1 ↔ s = Real.log (Fintype.card ι) / Real.log (c : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have hc' : (c : ℝ) ≠ 1 := mod_cast hc₁.ne
  -- The equation reads `N * c ^ s = 1`, that is `c ^ s = N⁻¹`, that is `s = logb c N⁻¹`.
  have key : (c : ℝ) ^ s = (Fintype.card ι : ℝ)⁻¹ ↔ s = Real.logb c (Fintype.card ι)⁻¹ := by
    rw [eq_comm (a := s), Real.logb_eq_iff_rpow_eq (coe_pos.2 hc₀) hc' (inv_pos.2 hN)]
  suffices (Fintype.card ι : ℝ) * (c : ℝ) ^ s = 1 ↔
      s = Real.log (Fintype.card ι) / Real.log (c : ℝ)⁻¹ by
    simpa [hr, ← NNReal.coe_inj] using this
  rw [← eq_inv_mul_iff_mul_eq₀ hN.ne', mul_one, key]
  simp [Real.logb, neg_div, div_neg]

end NNReal
