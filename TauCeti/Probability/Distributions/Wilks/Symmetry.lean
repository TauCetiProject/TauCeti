/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wilks.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Symmetry of Wilks' lambda law

For positive dimension `p` and positive hypothesis degrees of freedom `q`,
`TauCeti.Probability.wilksMeasure_symm` gives `Λ(p, ν, q) = Λ(q, ν + q - p, p)` for every
natural number `ν` of error degrees of freedom. When `ν < p`, both measures vanish.
For `q = 1`, `TauCeti.Probability.wilksMeasure_one_right` gives the resulting single beta law.

For `ν = d + p` and `k : ℕ`, write `P(m)` for the product of `Γ(i/2 + k) / Γ(i/2)` over
`d < i ≤ d + m`. The Mellin transform `TauCeti.Probability.integral_rpow_wilksMeasure`
gives the moment of order `k` as `P(q) P(p) / P(q + p)`, symmetric in `p` and `q`.
These moments determine the laws on `[0, 1]` by
`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`.

## References

* V. Witkovský, *Exact distribution of selected multivariate test criteria by numerical
  inversion of their characteristic functions*, arXiv:1801.02248, §3, for the Gamma factors.
* The case `ν = p` is also formalized in google-deepmind/formal-papers (commit `91adefe64`),
  `PaperLib/Probability/RandomMatrix/StiefelBetaOverlap.lean`,
  `ProbabilityTheory.map_prod_pi_betaMeasure_comm`.
-/

open MeasureTheory Real Finset

namespace TauCeti.Probability

/-- The Gamma ratio at index `i` for a Wilks moment of order `k`. -/
private noncomputable def wilksGammaRatio (k i : ℕ) : ℝ :=
  Gamma ((i : ℝ) / 2 + k) / Gamma ((i : ℝ) / 2)

/-- The product of `m` consecutive Gamma ratios starting at index `d + 1`. -/
private noncomputable def wilksGammaProd (d k m : ℕ) : ℝ :=
  ∏ i ∈ range m, wilksGammaRatio k (d + i + 1)

/-- For `1 ≤ q`, the moment of order `k` of `Λ(p, d + p, q)` is a symmetric quotient of
three products of consecutive Gamma ratios, each starting at the same index `d + 1`. -/
private theorem integral_pow_wilksMeasure_add_eq_prod_div {q : ℕ} (hq : 1 ≤ q) (d p k : ℕ) :
    ∫ x, x ^ k ∂wilksMeasure p (d + p) q =
      wilksGammaProd d k q * wilksGammaProd d k p / wilksGammaProd d k (q + p) := by
  -- Cancel the first q factors to leave two blocks of length p.
  unfold wilksGammaProd
  have hpos : 0 < ∏ i ∈ range q, wilksGammaRatio k (d + i + 1) := by
    unfold wilksGammaRatio
    exact prod_pos fun i _ ↦
      div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))
  rw [prod_range_add, mul_div_mul_left _ _ hpos.ne']
  have hs : -(((↑(d + p) : ℝ) - p + 1) / 2) < k := by
    rw [Nat.cast_add, add_sub_cancel_right]
    exact (neg_lt_zero.mpr (by positivity)).trans_le (Nat.cast_nonneg k)
  simp_rw [← Real.rpow_natCast]
  rw [integral_rpow_wilksMeasure hq hs]
  -- Reverse both blocks to match the decreasing first shapes in the Mellin transform.
  simp only [← Nat.add_assoc]
  rw [← prod_range_add_sub_eq (wilksGammaRatio k) d p,
    ← prod_range_add_sub_eq (wilksGammaRatio k) (d + q) p,
    ← prod_div_distrib, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [wilksGammaRatio, div_div_div_eq, Nat.cast_sub (by omega : i.val ≤ d + p),
    Nat.cast_sub (by omega : i.val ≤ d + q + p), Nat.cast_add]
  have hshift : ((d : ℝ) + q + p - i.val) / 2 = ((d : ℝ) + p - i.val) / 2 + q / 2 := by
    ring
  rw [hshift]

/-- For positive `p` and `q`, the laws `Λ(p, d + p, q)` and `Λ(q, d + q, p)` have the
same moment of every natural order `k`. -/
private theorem integral_pow_wilksMeasure_add_symm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (d k : ℕ) :
    ∫ x, x ^ k ∂wilksMeasure p (d + p) q = ∫ x, x ^ k ∂wilksMeasure q (d + q) p := by
  rw [integral_pow_wilksMeasure_add_eq_prod_div hq, integral_pow_wilksMeasure_add_eq_prod_div hp]
  rw [Nat.add_comm p q, mul_comm]

/-- Exchanging positive dimension `p` and positive hypothesis degrees of freedom `q`
preserves Wilks' law when the error degrees of freedom change from `ν` to `ν + q - p`.
If `ν < p`, both measures are zero, even when the natural subtraction truncates. -/
public theorem wilksMeasure_symm {p ν q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    wilksMeasure p ν q = wilksMeasure q (ν + q - p) p := by
  rcases lt_or_ge ν p with h | h
  · rw [wilksMeasure_of_lt h, wilksMeasure_of_lt (by omega : ν + q - p < q)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_right_comm d p q, Nat.add_sub_cancel]
  have := isProbabilityMeasure_wilksMeasure (Nat.le_add_left p d) hq
  have := isProbabilityMeasure_wilksMeasure (Nat.le_add_left q d) hp
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support
    (K := Set.Icc 0 1) isCompact_Icc ?_ ?_ (integral_pow_wilksMeasure_add_symm hp hq d)
  all_goals
    exact mem_ae_iff.mp <| Filter.eventually_mem_set.mp <|
      (ae_mem_Ioc_wilksMeasure _ _ _).mono fun _ hx ↦ Set.mem_Icc_of_Ioc hx

/-- With one hypothesis degree of freedom and positive dimension `p`, Wilks' law is a single beta
law: `Λ(p, ν, 1) = Beta((ν + 1 - p) / 2, p / 2)`. When `ν < p`, both sides are the zero
measure. -/
@[simp]
public theorem wilksMeasure_one_right {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    wilksMeasure p ν 1 =
      ProbabilityTheory.betaMeasure (((ν + 1 - p : ℕ) : ℝ) / 2) ((p : ℝ) / 2) := by
  rw [wilksMeasure_symm hp le_rfl, wilksMeasure_one_left]

end TauCeti.Probability
