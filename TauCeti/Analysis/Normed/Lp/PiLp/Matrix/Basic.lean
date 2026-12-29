/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Finite matrix norms and coordinate unit vectors

The counting ℓᵖ norm of the row supremum norms is bounded by the counting ℓᵖ norm
of the column ℓᵖ norms. In particular, a common bound on the column norms gives a
bound with the number of columns raised to the reciprocal exponent. This permits
scalar random-sum estimates to control sums in finite supremum-norm spaces.
We also compute the norms of the coordinate unit families in finite `ℓʳ` spaces.

A scalar matrix `k : κ → ι → 𝕜` acts on finite families by `x ↦ (∑ i, k j i • x i)ⱼ`; between
finite `ℓᵖ` sums this is the continuous linear map `PiLp.matrixCLM`.
-/

public noncomputable section

open scoped ENNReal

namespace PiLp

/-- The ℓᵖ norm of the coordinate unit vectors in a nonempty finite supremum-norm
space is the cardinality raised to the reciprocal exponent. -/
@[simp]
theorem norm_toLp_pi_single_one {κ E : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [NormedAddCommGroup E] [One E] [NormOneClass E] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖WithLp.toLp p (fun i : κ ↦ (Pi.single i (1 : E) : κ → E))‖ =
      (Fintype.card κ : ℝ) ^ (1 / p.toReal) := by
  calc
    _ = ‖WithLp.toLp p (fun _ : κ ↦ (1 : ℝ))‖ :=
      norm_eq_of_forall_norm_eq fun i ↦ by simp [Pi.norm_single]
    _ = _ := by
      simpa [Function.const_def, ENNReal.toReal_div] using
        norm_toLp_const' (ι := κ) (1 : ℝ)

/-- The family of coordinate unit vectors in finite `ℓʳ`, measured in `ℓᵖ` over the index,
has norm `(card κ) ^ (1 / p.toReal)` for every positive finite exponent `p`. -/
theorem norm_toLp_piLp_single_one {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [SeminormedAddCommGroup E] [One E] [NormOneClass E]
    {p r : ℝ≥0∞} (hp : 0 < p.toReal) [Fact (1 ≤ r)] :
    ‖WithLp.toLp p (fun i : κ ↦ (single r i (1 : E) : PiLp r (fun _ : κ ↦ E)))‖ =
      (Fintype.card κ : ℝ) ^ (1 / p.toReal) := by
  simp [norm_eq_sum hp]

/-- On a nonempty finite index type, the `ℓᵖ` norm of the coordinate unit family in `ℓʳ`
is `(card κ) ^ (1 / p.toReal)`, including the infinite exponent. -/
@[simp]
theorem norm_toLp_piLp_single_one' {κ E : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [SeminormedAddCommGroup E] [One E] [NormOneClass E]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] :
    ‖WithLp.toLp p (fun i : κ ↦ (single r i (1 : E) : PiLp r (fun _ : κ ↦ E)))‖ =
      (Fintype.card κ : ℝ) ^ (1 / p.toReal) := by
  exact (norm_eq_of_forall_norm_eq fun i ↦ by simp [Pi.norm_single]).trans
    (norm_toLp_pi_single_one (κ := κ) (E := ℝ))

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The ℓᵖ norm of row supremum norms is at most the ℓᵖ norm of column ℓᵖ norms. -/
theorem norm_toLp_pi_le_norm_toLp_flip (x : ι → κ → E) :
    ‖WithLp.toLp p x‖ ≤
      ‖WithLp.toLp p (fun j ↦ WithLp.toLp p (fun i ↦ x i j))‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
    exact (norm_le_pi_norm (fun i ↦ x i j) i).trans
      (by simpa using norm_le_pi_norm (fun j ↦ WithLp.toLp ∞ (fun i ↦ x i j)) j)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  calc
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p (fun i ↦ WithLp.toLp p (x i))‖ :=
      norm_mono fun i ↦ norm_ofLp_le (WithLp.toLp p (x i))
    _ = _ := by
      apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp
      simp_rw [norm_rpow_eq_sum hp0]
      exact Finset.sum_comm

/-- A common column ℓᵖ bound controls the ℓᵖ norm of the row supremum norms,
with the sharp cardinality factor. -/
theorem norm_toLp_pi_le_card_rpow_mul (x : ι → κ → E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖WithLp.toLp p (fun i ↦ x i j)‖ ≤ C) :
    ‖WithLp.toLp p x‖ ≤ (Fintype.card κ : ℝ) ^ (1 / p.toReal) * C := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul, norm_toLp]
    refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ ?_
    exact (pi_norm_le_iff_of_nonneg hC).2 fun j ↦
      (norm_le_pi_norm (fun i ↦ x i j) i).trans (by simpa using h j)
  calc
    ‖WithLp.toLp p x‖ ≤
        ‖WithLp.toLp p (fun j ↦ WithLp.toLp p (fun i ↦ x i j))‖ :=
      norm_toLp_pi_le_norm_toLp_flip x
    _ ≤ ‖WithLp.toLp p (fun _ : κ ↦ C)‖ :=
      norm_mono fun j ↦ (h j).trans_eq (Real.norm_of_nonneg hC).symm
    _ = _ := by
      simpa [Function.const_def, ENNReal.toReal_div, Real.norm_of_nonneg hC] using
        norm_toLp_const (ι := κ) hp C

end PiLp

namespace PiLp

variable (p : ℝ≥0∞) {𝕜 : Type*} [CommSemiring 𝕜] {ι κ : Type*} [Fintype ι]

/-- The scalar matrix `k` acting on finite families, `x ↦ (∑ i, k j i • x i)ⱼ`, as a continuous
linear map between finite `ℓᵖ` sums. -/
def matrixCLM (E : Type*) [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (k : κ → ι → 𝕜) : PiLp p (fun _ : ι => E) →L[𝕜] PiLp p (fun _ : κ => E) :=
  (PiLp.continuousLinearEquiv p 𝕜 fun _ : κ => E).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j => ∑ i, k j i • ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv p 𝕜 fun _ : ι => E).toContinuousLinearMap)

/-- `PiLp.matrixCLM p E k` sends `x` to `(∑ i, k j i • x i)ⱼ`. -/
@[simp]
theorem matrixCLM_apply (E : Type*) [SeminormedAddCommGroup E] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (k : κ → ι → 𝕜) (x : PiLp p fun _ : ι => E) :
    matrixCLM p E k x = WithLp.toLp p fun j => ∑ i, k j i • x i := by
  simp [matrixCLM]

end PiLp
