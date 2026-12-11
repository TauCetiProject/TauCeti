/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomProjection.EntryLaw
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Moments.FourthMomentSum
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.ChiSquaredRate

/-!
# Sub-Gaussian random projections

Let `R` be a random `k × d` matrix whose entries are independent with a common law `ν`, and let
`x` be a fixed vector of `ℝ^d`. If `ν` is sub-Gaussian with variance proxy `1`, has second moment
`1` and has fourth moment at most `3`, then the squared length of the sketch `Rx / √k` satisfies
the same bound as for a Gaussian matrix: with `g(ε) = ε² / 2 - ε³ / 3`,
`P(|‖Rx‖² / k - ‖x‖²| > ε ‖x‖²) ≤ 2 exp (-k g(ε) / 2)` for every `ε ≥ 0`.

For a unit vector `u`, the coordinates `Qᵢ = ∑ⱼ Rᵢⱼ uⱼ` of `Ru` are independent, since the rows of
`R` are independent, and each `Qᵢ` is again sub-Gaussian with variance proxy `1`, has second
moment `1` and has fourth moment at most `3`. The tails of `∑ᵢ Qᵢ ^ 2` are then those of
`TauCeti.Probability.Moments.SubGaussian.ChiSquaredRate`.

The three Johnson–Lindenstrauss entry laws (`TauCeti.Probability.IsJLEntryLaw`) satisfy the
hypotheses. For the Rademacher and the sparse sign laws this is Achlioptas' theorem
(`TauCeti.Probability.sign_jl_tail`).

## Main statements

* `TauCeti.Probability.subgaussian_jl_tail`: the distributional Johnson–Lindenstrauss lemma for
  an entry law that is sub-Gaussian with variance proxy `1`, with second moment `1` and fourth
  moment at most `3`.
* `TauCeti.Probability.sign_jl_tail`: the lemma for the Rademacher and the sparse sign laws.

## References

* D. Achlioptas, *Database-friendly random projections*, Proceedings of the twentieth ACM
  SIGMOD-SIGACT-SIGART symposium on Principles of database systems (PODS 2001), 274–281.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Matrix

namespace TauCeti.Probability

variable {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Fintype n]
  {R : Ω → Matrix m n ℝ} {ν : Measure ℝ}

/-- A linear combination `∑ⱼ uⱼ rⱼ` with `∑ⱼ uⱼ ^ 2 = 1` of independent variables `rⱼ` with a
common law `ν`, sub-Gaussian with variance proxy `1`, with second moment `1` and fourth moment at
most `3`, has the same three properties. -/
private theorem sum_mul_facts {r : n → Ω → ℝ} (hind : iIndepFun r μ)
    (hlaw : ∀ j, HasLaw (r j) ν μ) (hν : HasSubgaussianMGF id 1 ν) (hν2 : ∫ y, y ^ 2 ∂ν = 1)
    (hν4 : ∫ y, y ^ 4 ∂ν ≤ 3) {u : n → ℝ} (hu : ∑ j, u j ^ 2 = 1) :
    HasSubgaussianMGF (fun ω ↦ ∑ j, u j * r j ω) 1 μ ∧
      ∫ ω, (∑ j, u j * r j ω) ^ 2 ∂μ = 1 ∧ ∫ ω, (∑ j, u j * r j ω) ^ 4 ∂μ ≤ 3 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hr (j : n) : HasSubgaussianMGF (r j) 1 μ := by
    rw [← HasSubgaussianMGF.id_map_iff (hlaw j).aemeasurable, (hlaw j).map_eq]
    exact hν
  have hY (j : n) := (hr j).const_mul (u j)
  have hindY : iIndepFun (fun j ω ↦ u j * r j ω) μ :=
    hind.comp (fun j y ↦ u j * y) fun _ ↦ measurable_const_mul _
  have hproxy : ∑ j, (⟨u j ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) = 1 := by
    -- The coercion of `⟨u j ^ 2, _⟩ * 1` to `ℝ` is `u j ^ 2 * 1` by definition.
    exact NNReal.eq ((NNReal.coe_sum _ _).trans
      ((Finset.sum_congr rfl fun j _ ↦ mul_one (u j ^ 2)).trans hu))
  have hsub := HasSubgaussianMGF.sum_of_iIndepFun hindY (s := Finset.univ) fun j _ ↦ hY j
  rw [hproxy] at hsub
  have h0 (j : n) : ∫ ω, u j * r j ω ∂μ = 0 := (hY j).integral_eq_zero
  have h2 (j : n) : ∫ ω, (u j * r j ω) ^ 2 ∂μ = u j ^ 2 := by
    have e : ∫ ω, r j ω ^ 2 ∂μ = ∫ y, y ^ 2 ∂ν :=
      (hlaw j).integral_comp (f := fun y ↦ y ^ 2) (by fun_prop)
    simp_rw [mul_pow]
    rw [integral_const_mul, e, hν2, mul_one]
  have h4 (j : n) : ∫ ω, (u j * r j ω) ^ 4 ∂μ ≤ 3 * (∫ ω, (u j * r j ω) ^ 2 ∂μ) ^ 2 := by
    rw [h2]
    have e : ∫ ω, r j ω ^ 4 ∂μ = ∫ y, y ^ 4 ∂ν :=
      (hlaw j).integral_comp (f := fun y ↦ y ^ 4) (by fun_prop)
    simp_rw [mul_pow]
    rw [integral_const_mul, e]
    nlinarith [mul_le_mul_of_nonneg_left hν4 (by positivity : 0 ≤ u j ^ 4)]
  refine ⟨hsub, ?_, ?_⟩
  · rw [hindY.integral_sum_sq (fun j ↦ (hY j).memLp 2) h0, Finset.sum_congr rfl fun j _ ↦ h2 j,
      hu]
  · refine (hindY.integral_sum_pow_four_le (fun j ↦ (hY j).memLp 4) h0 h4 _).trans_eq ?_
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j, hu]
    norm_num

/-- **The distributional Johnson–Lindenstrauss lemma for sub-Gaussian entries.** If the entries
of a random `k × d` matrix `R` are independent with a common law `ν` that is sub-Gaussian with
variance proxy `1`, has second moment `1` and has fourth moment at most `3`, then for every vector
`x` and every `ε ≥ 0`, the squared length `‖Rx‖² / k` of the sketch `Rx / √k` differs from `‖x‖²`
by more than `ε ‖x‖²` with probability at most `2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem subgaussian_jl_tail (x : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) ν μ) (hν : HasSubgaussianMGF id 1 ν)
    (hν2 : ∫ y, y ^ 2 ∂ν = 1) (hν4 : ∫ y, y ^ 4 ∂ν ≤ 3) :
    μ.real {ω | ε * (x ⬝ᵥ x) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - x ⬝ᵥ x|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hv0 : 0 ≤ x ⬝ᵥ x := Matrix.dotProduct_self_nonneg x
  rcases hv0.eq_or_lt with hv | hv
  · -- For `x = 0` the event is empty.
    obtain rfl : x = 0 := dotProduct_self_eq_zero.1 hv.symm
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, abs_zero, lt_self_iff_false,
      ofPred_false, measureReal_empty]
    positivity
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm | hm
  · -- For `k = 0` the bound is `2`.
    rw [hm, Nat.cast_zero, neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  set k : ℝ := (Fintype.card m : ℝ)
  have hk0 : 0 < k := Nat.cast_pos.2 hm
  set v := x ⬝ᵥ x
  -- Scale `x` to the unit vector `u`, and let `Q i` be the coordinates of `R u`.
  set u : n → ℝ := fun j ↦ (√v)⁻¹ * x j with hu_def
  have hsv : √v ≠ 0 := (sqrt_pos.2 hv).ne'
  have hx (j : n) : x j = √v * u j := by rw [hu_def, ← mul_assoc, mul_inv_cancel₀ hsv, one_mul]
  have hu : ∑ j, u j ^ 2 = 1 := by
    simp_rw [hu_def, mul_pow, inv_pow, sq_sqrt hv.le, ← Finset.mul_sum]
    rw [show ∑ j, x j ^ 2 = v by simp [v, dotProduct, sq]]
    exact inv_mul_cancel₀ hv.ne'
  set Q : m → Ω → ℝ := fun i ω ↦ ∑ j, u j * R ω i j
  have hS (ω : Ω) : (R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x) = v * ∑ i, Q i ω ^ 2 := by
    have hrow (i : m) : (R ω *ᵥ x) i = √v * Q i ω := by
      simp only [Matrix.mulVec, dotProduct, hx, Q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination Q i ω ^ 2 * mul_self_sqrt hv.le
  have hQind : iIndepFun Q μ := by
    have hrows := hind.matrix_row fun i j ↦ (hlaw (i, j)).aemeasurable
    exact hrows.comp (fun _ r ↦ ∑ j, u j * r j) fun _ ↦ by fun_prop
  have hfacts (i : m) := sum_mul_facts (r := fun j ω ↦ R ω i j)
    (hind.precomp (g := fun j ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2) (fun j ↦ hlaw (i, j)) hν
    hν2 hν4 hu
  have hup := hQind.measureReal_one_add_mul_card_le_sum_sq_le (fun i ↦ (hfacts i).1) hε
  have hlow := hQind.measureReal_sum_sq_lt_one_sub_mul_card_le (fun i ↦ (hfacts i).1.memLp 4)
    (fun i ↦ (hfacts i).2.1) (fun i ↦ (hfacts i).2.2) hε
  -- The deviation event lies in the union of the two tails.
  have hsub : {ω | ε * v < |k⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - v|} ⊆
      {ω | (1 + ε) * k ≤ ∑ i, Q i ω ^ 2} ∪ {ω | ∑ i, Q i ω ^ 2 < (1 - ε) * k} := by
    intro ω hω
    rw [mem_ofPred_eq, hS, show k⁻¹ * (v * ∑ i, Q i ω ^ 2) - v = v * (k⁻¹ * ∑ i, Q i ω ^ 2 - 1)
      by ring, abs_mul, abs_of_pos hv, mul_comm ε v, mul_lt_mul_iff_of_pos_left hv] at hω
    have hkT : k * (k⁻¹ * ∑ i, Q i ω ^ 2) = ∑ i, Q i ω ^ 2 := by field_simp
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.1 hω with h | h
    · left
      nlinarith [mul_lt_mul_of_pos_left h hk0]
    · right
      nlinarith [mul_lt_mul_of_pos_left h hk0]
  calc μ.real {ω | ε * v < |k⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - v|}
      ≤ μ.real ({ω | (1 + ε) * k ≤ ∑ i, Q i ω ^ 2} ∪ {ω | ∑ i, Q i ω ^ 2 < (1 - ε) * k}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hup hlow
    _ = 2 * exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := (two_mul _).symm

/-- **Achlioptas' distributional Johnson–Lindenstrauss lemma.** If the entries of a random
`k × d` matrix `R` are independent, all with the Rademacher law or all with the sparse sign law,
then for every vector `x` and every `ε ≥ 0`, the squared length `‖Rx‖² / k` of the sketch
`Rx / √k` differs from `‖x‖²` by more than `ε ‖x‖²` with probability at most
`2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem sign_jl_tail (hν : ν = rademacherMeasure ∨ ν = sparseSignMeasure) (x : n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) ν μ) :
    μ.real {ω | ε * (x ⬝ᵥ x) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - x ⬝ᵥ x|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have hJL : IsJLEntryLaw ν := isJLEntryLaw_iff.2 (Or.inr hν)
  exact subgaussian_jl_tail x hε hind hlaw hJL.hasSubgaussianMGF_id hJL.integral_sq
    hJL.integral_pow_four_le

end TauCeti.Probability
