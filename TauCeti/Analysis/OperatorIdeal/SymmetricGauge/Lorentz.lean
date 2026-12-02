/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Lp
import TauCeti.Algebra.Order.BigOperators.Antitone

/-!
# Weighted symmetric gauges and the Lorentz gauges

Let `w : ℕ → ℝ≥0` be an antitone weight with `w 0 = 1`. The **weighted gauge** of a finitely
supported nonnegative sequence `a` is `∑ⱼ w j * a*ⱼ`, where `a*` is the decreasing rearrangement of
`a`. It is a symmetric gauge (`TauCeti.SymmetricGauge.weightedGauge`); Gohberg and Krein
study these norming functions, written `Φ_Π` for the nonincreasing sequence `Π = (w j)`, and their
operator ideals `S_Π`.

To avoid constructing the decreasing rearrangement, the gauge is defined as the supremum over all
permutations `σ` of `ℕ` of the weighted sums `∑ₙ w (σ n) * a n`. Each of these sums is additive,
homogeneous and monotone in `a`, so the supremum is subadditive, homogeneous and monotone, and
reindexing by `σ` makes it permutation invariant. That the supremum is attained by placing the
largest weights on the largest entries is the rearrangement inequality
`Finset.sum_range_mul_comp_perm_le`: for antitone `a` and every permutation `σ`,
`∑_{n < N} w (σ n) * a n ≤ ∑_{n < N} w n * a n`. Consequently the extension of the weighted gauge
to an antitone sequence `a : ℕ → ℝ≥0∞` is the weighted series `∑' n, w n * a n`
(`TauCeti.SymmetricGauge.extend_weightedGauge`); this is the form in which it is evaluated on
approximation numbers.

For a real exponent `p ≥ 1` the weights `(j + 1) ^ (1 / p - 1)` are antitone with first term `1`.
Their weighted gauge is the **Lorentz gauge** `TauCeti.SymmetricGauge.lorentzGauge p`, whose
operator ideal is the Lorentz ideal `L^(p,1)`. The Lorentz gauges decrease as `p` grows, and at
`p = 1` every weight is `1`, so the Lorentz gauge is the `ℓ¹` gauge (`lorentzGauge_one`).

## Main definitions

* `TauCeti.SymmetricGauge.weightedGauge`: the symmetric gauge `∑ⱼ w j * a*ⱼ` of an antitone weight
  `w` with `w 0 = 1`.
* `TauCeti.SymmetricGauge.lorentzGauge`: the Lorentz gauge `∑ⱼ (j + 1) ^ (1 / p - 1) * a*ⱼ`.

## Main results

* `TauCeti.SymmetricGauge.extend_weightedGauge`, `TauCeti.SymmetricGauge.extend_lorentzGauge`: on
  antitone sequences the extended gauges are the weighted series.
* `TauCeti.SymmetricGauge.weightedGauge_mono`: the weighted gauge is monotone in the weight.
* `TauCeti.SymmetricGauge.lorentzGauge_le_of_le`,
  `TauCeti.SymmetricGauge.extend_lorentzGauge_le_of_le`: the Lorentz gauges decrease in `p`.
* `TauCeti.SymmetricGauge.lorentzGauge_one`: the Lorentz gauge at `p = 1` is the `ℓ¹` gauge.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
* D. Voiculescu, *Some results on norm-ideal perturbations of Hilbert space operators*,
  J. Operator Theory 2 (1979), §1, for the ideals `L^(p,1)`.
-/

public section

open Finset
open scoped NNReal ENNReal

namespace TauCeti.SymmetricGauge

section Weighted

variable {w : ℕ → ℝ≥0}

/-- An antitone weight with first term `1` is bounded by `1`. -/
private theorem weight_le_one (hw : Antitone w) (hw0 : w 0 = 1) (n : ℕ) : w n ≤ 1 :=
  hw0 ▸ hw (Nat.zero_le n)

/-- A weighted sum against permuted weights is at most the plain sum. -/
private theorem sum_mul_comp_perm_le_sum (hw : Antitone w) (hw0 : w 0 = 1)
    (σ : Equiv.Perm ℕ) (a : ℕ →₀ ℝ≥0) :
    (a.sum fun n x ↦ w (σ n) * x) ≤ a.sum fun _ x ↦ x :=
  Finsupp.sum_le_sum fun n _ ↦ mul_le_of_le_one_left zero_le (weight_le_one hw hw0 (σ n))

private theorem bddAbove_range_sum_mul_comp_perm (hw : Antitone w) (hw0 : w 0 = 1)
    (a : ℕ →₀ ℝ≥0) :
    BddAbove (Set.range fun σ : Equiv.Perm ℕ ↦ a.sum fun n x ↦ w (σ n) * x) :=
  ⟨a.sum fun _ x ↦ x, Set.forall_mem_range.2 fun σ ↦ sum_mul_comp_perm_le_sum hw hw0 σ a⟩

/-- The rearrangement inequality `Finset.sum_range_mul_comp_perm_le` for nonnegative sequences. -/
private theorem sum_range_mul_comp_perm_le_nnreal {a : ℕ → ℝ≥0} (hw : Antitone w) (ha : Antitone a)
    (σ : Equiv.Perm ℕ) (N : ℕ) :
    ∑ n ∈ range N, w (σ n) * a n ≤ ∑ n ∈ range N, w n * a n := by
  have h := Finset.sum_range_mul_comp_perm_le (w := fun n ↦ (w n : ℝ)) (a := fun n ↦ (a n : ℝ))
    (fun _ _ h ↦ NNReal.coe_le_coe.2 (hw h)) (fun _ _ h ↦ NNReal.coe_le_coe.2 (ha h))
    (fun n ↦ NNReal.coe_nonneg (a n)) σ N
  exact_mod_cast h

/-- The **weighted symmetric gauge** of an antitone weight `w` with `w 0 = 1`: the gauge
`a ↦ ∑ⱼ w j * a*ⱼ`, where `a*` is the decreasing rearrangement of `a`. It is defined as the
supremum over all permutations `σ` of `ℕ` of `∑ₙ w (σ n) * a n`, and its extension to antitone
sequences is the weighted series (`TauCeti.SymmetricGauge.extend_weightedGauge`). -/
noncomputable def weightedGauge (w : ℕ → ℝ≥0) (hw : Antitone w) (hw0 : w 0 = 1) :
    SymmetricGauge where
  toFun a := ⨆ σ : Equiv.Perm ℕ, a.sum fun n x ↦ w (σ n) * x
  map_add_le' a b := ciSup_le fun σ ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) fun _ _ _ ↦ mul_add _ _ _]
    exact add_le_add (le_ciSup (bddAbove_range_sum_mul_comp_perm hw hw0 a) σ)
      (le_ciSup (bddAbove_range_sum_mul_comp_perm hw hw0 b) σ)
  map_smul' c a := by
    rw [NNReal.mul_iSup]
    refine iSup_congr fun σ ↦ ?_
    rw [Finsupp.sum_smul_index' fun _ ↦ mul_zero _, Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul]; ring
  map_equivMapDomain' τ a := by
    simp only [Finsupp.sum_equivMapDomain]
    simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply] using
      (Equiv.mulRight τ).iSup_comp (g := fun σ : Equiv.Perm ℕ ↦ a.sum fun n x ↦ w (σ n) * x)
  monotone' a b hab := ciSup_mono (bddAbove_range_sum_mul_comp_perm hw hw0 b) fun σ ↦
    Finsupp.sum_le_sum_index hab (fun _ _ _ _ h ↦ by gcongr) (by simp)
  map_single_zero_one' := by
    simp only [Finsupp.sum_single_index, mul_zero, mul_one]
    exact le_antisymm (ciSup_le fun σ ↦ weight_le_one hw hw0 (σ 0))
      (le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun σ ↦ weight_le_one hw hw0 (σ 0)⟩ 1
        hw0.ge)

/-- The weighted gauge is the supremum over permutations of the permuted weighted sums. -/
theorem weightedGauge_apply (hw : Antitone w) (hw0 : w 0 = 1) (a : ℕ →₀ ℝ≥0) :
    weightedGauge w hw hw0 a = ⨆ σ : Equiv.Perm ℕ, a.sum fun n x ↦ w (σ n) * x := (rfl)

/-- **The weighted gauge is monotone in the weight.** If `w ≤ w'` termwise, then the weighted
gauge of `w` is at most that of `w'` on every finitely supported sequence. -/
theorem weightedGauge_mono {w' : ℕ → ℝ≥0} (hw : Antitone w) (hw0 : w 0 = 1) (hw' : Antitone w')
    (hw0' : w' 0 = 1) (h : ∀ j, w j ≤ w' j) (a : ℕ →₀ ℝ≥0) :
    weightedGauge w hw hw0 a ≤ weightedGauge w' hw' hw0' a :=
  ciSup_mono (bddAbove_range_sum_mul_comp_perm hw' hw0' a) fun σ ↦
    Finsupp.sum_le_sum fun n _ ↦ mul_le_mul_left (h (σ n)) _

/-- On the truncation of an antitone sequence to its first `N` terms, the weighted gauge is the
weighted sum `∑_{n < N} w n * a n`. -/
private theorem weightedGauge_indicator_range (hw : Antitone w) (hw0 : w 0 = 1) {a : ℕ → ℝ≥0}
    (ha : Antitone a) (N : ℕ) :
    weightedGauge w hw hw0 (Finsupp.indicator (range N) fun n _ ↦ a n) =
      ∑ n ∈ range N, w n * a n := by
  classical
  have hsum (σ : Equiv.Perm ℕ) :
      ((Finsupp.indicator (range N) fun n _ ↦ a n).sum fun n x ↦ w (σ n) * x) =
        ∑ n ∈ range N, w (σ n) * a n := by
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _
      fun _ _ ↦ mul_zero _]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [Finsupp.indicator_of_mem hn]
  rw [weightedGauge_apply]
  simp only [hsum]
  refine le_antisymm (ciSup_le fun σ ↦ sum_range_mul_comp_perm_le_nnreal hw ha σ N) ?_
  exact le_ciSup_of_le ⟨∑ n ∈ range N, w n * a n, Set.forall_mem_range.2 fun σ ↦
    sum_range_mul_comp_perm_le_nnreal hw ha σ N⟩ 1 le_rfl

/-- **The weighted gauge of an antitone sequence.** For an antitone sequence `a : ℕ → ℝ≥0∞`, the
extended weighted gauge is the weighted series `∑' n, w n * a n`, including when it is infinite. -/
theorem extend_weightedGauge (hw : Antitone w) (hw0 : w 0 = 1) {a : ℕ → ℝ≥0∞}
    (ha : Antitone a) : (weightedGauge w hw hw0).extend a = ∑' n, (w n : ℝ≥0∞) * a n := by
  by_cases htop : ∃ n, a n = ∞
  · -- An infinite term forces `a 0 = ∞`, and both sides are infinite.
    obtain ⟨n, hn⟩ := htop
    have h0 : a 0 = ∞ := top_unique (hn ▸ ha (Nat.zero_le n))
    have hL : (weightedGauge w hw hw0).extend a = ∞ := top_unique <| by
      rw [← h0]
      exact (le_iSup a 0).trans ((weightedGauge w hw hw0).iSup_le_extend a)
    rw [hL, eq_comm, eq_top_iff]
    calc ∞ = (w 0 : ℝ≥0∞) * a 0 := by rw [hw0, h0, ENNReal.coe_one, one_mul]
      _ ≤ ∑' n, (w n : ℝ≥0∞) * a n := le_tsum (f := fun n ↦ (w n : ℝ≥0∞) * a n) 0
  push Not at htop
  lift a to ℕ → ℝ≥0 using htop
  have ha' : Antitone a := fun _ _ h ↦ ENNReal.coe_le_coe.1 (ha h)
  rw [extend_coe_eq_iSup_indicator, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N ↦ ?_
  rw [weightedGauge_indicator_range hw hw0 ha' N]
  simp [ENNReal.ofNNReal_finsetSum]

end Weighted

/-! ### The Lorentz gauges -/

/-- The Lorentz weights `(j + 1) ^ (1 / p - 1)` are antitone for `p ≥ 1`. -/
theorem antitone_lorentzWeight {p : ℝ} (hp : 1 ≤ p) :
    Antitone fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1) := fun i j hij ↦
  NNReal.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (sub_nonpos.2 (div_le_one_of_le₀ hp (zero_le_one.trans hp)))

/-- The **Lorentz gauge** of a real exponent `p ≥ 1`: the weighted symmetric gauge of the weights
`(j + 1) ^ (1 / p - 1)`, so that `a ↦ ∑ⱼ (j + 1) ^ (1 / p - 1) * a*ⱼ`. Applied to approximation
numbers it gives the norm of the Lorentz ideal `L^(p,1)`. -/
noncomputable def lorentzGauge (p : ℝ) (hp : 1 ≤ p) : SymmetricGauge :=
  weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1)) (antitone_lorentzWeight hp) (by simp)

/-- The Lorentz gauge is the weighted gauge of the Lorentz weights `(j + 1) ^ (1 / p - 1)`. -/
theorem lorentzGauge_def (p : ℝ) (hp : 1 ≤ p) :
    lorentzGauge p hp = weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1))
      (antitone_lorentzWeight hp) (by simp) := (rfl)

/-- The Lorentz gauge is the supremum over permutations `σ` of `ℕ` of the weighted sums
`∑ₙ (σ n + 1) ^ (1 / p - 1) * a n`. -/
theorem lorentzGauge_apply (p : ℝ) (hp : 1 ≤ p) (a : ℕ →₀ ℝ≥0) :
    lorentzGauge p hp a =
      ⨆ σ : Equiv.Perm ℕ, a.sum fun n x ↦ (((σ n : ℕ) : ℝ≥0) + 1) ^ (1 / p - 1) * x := (rfl)

/-- **The Lorentz gauge of an antitone sequence** is the series
`∑' j, (j + 1) ^ (1 / p - 1) * a j`, including when it is infinite. -/
theorem extend_lorentzGauge (p : ℝ) (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞} (ha : Antitone a) :
    (lorentzGauge p hp).extend a = ∑' j : ℕ, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a j :=
  extend_weightedGauge _ _ ha

/-- **The Lorentz gauges decrease in the exponent.** For `1 ≤ p ≤ q`, the Lorentz `q` gauge of a
finitely supported sequence is at most its Lorentz `p` gauge. -/
theorem lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ →₀ ℝ≥0) : lorentzGauge q hq a ≤ lorentzGauge p hp a :=
  -- The base `j + 1` is at least `1` and the exponent `1 / q - 1` is at most `1 / p - 1`.
  weightedGauge_mono _ _ _ _ (fun _ ↦ NNReal.rpow_le_rpow_of_exponent_le (by simp) (by gcongr)) a

/-- **The extended Lorentz gauges decrease in the exponent.** For `1 ≤ p ≤ q` and every sequence
`a`, the extended Lorentz `q` gauge of `a` is at most its extended Lorentz `p` gauge. -/
theorem extend_lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ → ℝ≥0∞) : (lorentzGauge q hq).extend a ≤ (lorentzGauge p hp).extend a :=
  (extend_le_iff _).2 fun b hb ↦
    (ENNReal.coe_le_coe.2 (lorentzGauge_le_of_le hp hq hpq b)).trans (apply_le_extend _ hb)

/-- **The Lorentz gauge at `p = 1` is the `ℓ¹` gauge**: every Lorentz weight equals `1`. -/
theorem lorentzGauge_one : lorentzGauge 1 le_rfl = lpGauge 1 le_rfl := by
  ext a
  rw [lorentzGauge_apply, lpGauge_apply]
  simp only [div_one, sub_self, NNReal.rpow_zero, one_mul, NNReal.rpow_one, ciSup_const]

end TauCeti.SymmetricGauge
