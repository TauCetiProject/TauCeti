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
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import TauCeti.Probability.Moments.SubGaussian.SquaredSum

/-!
# Sub-Gaussian random projections

Let `R` be a random `k × d` matrix whose entries are independent, and let
`x` be a fixed vector of `ℝ^d`. If each entry is sub-Gaussian with variance proxy `1` and has second
moment `1`, then the squared length of the sketch `Rx / √k` satisfies
the same bound as for a Gaussian matrix: with `g(ε) = ε² / 2 - ε³ / 3`,
`P(|‖Rx‖² / k - ‖x‖²| > ε ‖x‖²) ≤ 2 exp (-k g(ε) / 2)` for every `ε ≥ 0`.

For a unit vector `u`, the coordinates `Qᵢ = ∑ⱼ Rᵢⱼ uⱼ` of `Ru` are independent, since the rows of
`R` are independent, and each `Qᵢ` is again sub-Gaussian with variance proxy `1` and has second
moment `1`. The deviation bounds of `∑ᵢ Qᵢ ^ 2` are then those of
`TauCeti.Probability.Moments.SubGaussian.SquaredSum`.

The three Johnson-Lindenstrauss entry laws (`TauCeti.Probability.IsJLEntryLaw`) satisfy the
hypotheses. For the Rademacher and the sparse sign laws this is Achlioptas' theorem
(`TauCeti.Probability.sign_jl_tail`).

## Main statements

* `TauCeti.Probability.subgaussian_jl_tail`: the distributional Johnson-Lindenstrauss lemma for
  independent entries that are sub-Gaussian with variance proxy `1` and have second moment `1`.
* `TauCeti.Probability.subgaussian_jl_tail_of_hasLaw`: its case of entries with a common law.
* `TauCeti.Probability.sign_jl_tail`: the lemma for the Rademacher and the sparse sign laws.

## References

* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Matrix

namespace TauCeti.Probability

variable {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Fintype n]
  {R : Ω → Matrix m n ℝ} {ν : Measure ℝ}

/-- **The distributional Johnson-Lindenstrauss lemma for sub-Gaussian entries.** If the entries
of a random `k × d` matrix `R` are independent, and each entry is sub-Gaussian with
variance proxy `1` and has second moment `1`, then for every vector
`x` and every `ε ≥ 0`, the squared length `‖Rx‖² / k` of the sketch `Rx / √k` differs from `‖x‖²`
by more than `ε ‖x‖²` with probability at most `2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem subgaussian_jl_tail (x : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hsub : ∀ p : m × n, HasSubgaussianMGF (fun ω ↦ R ω p.1 p.2) 1 μ)
    (h2 : ∀ p : m × n, ∫ ω, R ω p.1 p.2 ^ 2 ∂μ = 1) :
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
  set v := x ⬝ᵥ x
  -- Scale `x` to the unit vector `u`, and let `Q i` be the coordinates of `R u`.
  set u : n → ℝ := fun j ↦ (√v)⁻¹ * x j with hu_def
  have hsv : √v ≠ 0 := (sqrt_pos.2 hv).ne'
  have hx (j : n) : x j = √v * u j := by rw [hu_def, ← mul_assoc, mul_inv_cancel₀ hsv, one_mul]
  have hxv : ∑ j, x j ^ 2 = v := by simp [v, dotProduct, sq]
  have hu : ∑ j, u j ^ 2 = 1 := by
    simp_rw [hu_def, mul_pow, inv_pow, sq_sqrt hv.le, ← Finset.mul_sum]
    rw [hxv, inv_mul_cancel₀ hv.ne']
  set Q : m → Ω → ℝ := fun i ω ↦ R ω i ⬝ᵥ u
  have hxu : x = √v • u := funext hx
  have hS (ω : Ω) : (R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x) = v * ∑ i, Q i ω ^ 2 := by
    rw [hxu, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_self_sqrt hv.le]
    simp [dotProduct, Q, Matrix.mulVec, sq]
  have hQind : iIndepFun Q μ := by
    have hrows := hind.matrix_row fun i j ↦ (hsub (i, j)).aemeasurable
    exact hrows.comp (fun _ r ↦ ∑ j, r j * u j) fun _ ↦ by fun_prop
  -- Each `Q i` is `1`-sub-Gaussian with second moment `1`.
  have hunit : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ n)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, hu]
  have hsubQ (i : m) : HasSubgaussianMGF (Q i) 1 μ := by
    simpa [Q] using hind.hasSubgaussianMGF_matrix_dotProduct i (fun j ↦ hsub (i, j)) hunit
  have h2Q (i : m) : ∫ ω, Q i ω ^ 2 ∂μ = 1 := by
    have h := hind.integral_matrix_dotProduct_sq i (fun j ↦ (hsub (i, j)).memLp 2)
      (fun j ↦ (hsub (i, j)).integral_eq_zero) u
    simp only [h2 (i, _), mul_one] at h
    exact h.trans hu
  -- The deviation event is the two-sided deviation event for the sum of squared row projections
  -- `Q i`, bounded in `TauCeti.Probability.Moments.SubGaussian.SquaredSum`.
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    (hQind.measureReal_lt_abs_inv_card_mul_sum_sq_sub_one_le hsubQ one_ne_zero h2Q hε)
  have hfac : (Fintype.card m : ℝ)⁻¹ * (v * ∑ i, Q i ω ^ 2) - v =
      v * ((Fintype.card m : ℝ)⁻¹ * ∑ i, Q i ω ^ 2 - 1) := by ring
  rw [mem_ofPred_eq, hS, hfac, abs_mul, abs_of_pos hv,
    mul_comm ε v, mul_lt_mul_iff_of_pos_left hv] at hω
  simpa using hω

/-- **The distributional Johnson-Lindenstrauss lemma for a common sub-Gaussian entry law.** This is
`subgaussian_jl_tail` for entries that all have the law `ν`, where `ν` is sub-Gaussian with
variance proxy `1` and has second moment `1`. -/
theorem subgaussian_jl_tail_of_hasLaw (x : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) ν μ) (hν : HasSubgaussianMGF id 1 ν)
    (hν2 : ∫ y, y ^ 2 ∂ν = 1) :
    μ.real {ω | ε * (x ⬝ᵥ x) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - x ⬝ᵥ x|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  refine subgaussian_jl_tail x hε hind (fun p ↦ ?_) fun p ↦
    ((hlaw p).integral_comp (f := fun y ↦ y ^ 2) (by fun_prop)).trans hν2
  rw [← HasSubgaussianMGF.id_map_iff (hlaw p).aemeasurable, (hlaw p).map_eq]
  exact hν

/-- **Achlioptas' distributional Johnson-Lindenstrauss lemma.** If the entries of a random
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
  exact subgaussian_jl_tail_of_hasLaw x hε hind hlaw hJL.hasSubgaussianMGF_id hJL.integral_sq

end TauCeti.Probability
