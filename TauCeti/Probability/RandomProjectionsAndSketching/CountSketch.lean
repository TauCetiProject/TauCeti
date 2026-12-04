/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# CountSketch matrices

`countSketchMatrix` places each column's sign in its assigned bucket, as expressed by
`countSketchMatrix_col`.
`countSketchMatrix_mulVec_apply` sums the signed coordinates in each bucket, and
`norm_countSketchMatrix_single` gives the Euclidean norm of a column.

`HasKWiseIndepSigns` uses `rademacherMeasure` for the sign marginals.
`HasPairwiseUniformBuckets` uses Mathlib's `uniformOn` for the bucket marginals.
The two predicates impose no independence between the signs and the buckets.

## References

* M. Charikar, K. Chen and M. Farach-Colton, *Finding Frequent Items in Data Streams* (2002).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal

namespace TauCeti.Probability

/-- The CountSketch matrix with value `σ j` in row `h j` of column `j` and zero elsewhere. -/
def countSketchMatrix {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) : Matrix κ ι R :=
  Matrix.of fun i j ↦ (Pi.single (h j) (σ j) : κ → R) i

/-- The bucket assignments `h` have uniform marginals on `Fin k`, and the assignments
of distinct columns are independent under `μ`. -/
structure HasPairwiseUniformBuckets {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (h : Ω → ι → Fin k) : Prop where
  /-- Each bucket assignment has the uniform law `uniformOn Set.univ`. -/
  hasLaw (j : ι) : HasLaw (fun ω ↦ h ω j) (uniformOn Set.univ) μ
  /-- Assignments at distinct columns are independent as measured by `IndepFun`. -/
  pairwise_indepFun : Pairwise fun j l ↦ (fun ω ↦ h ω j) ⟂ᵢ[μ] (fun ω ↦ h ω l)

/-- Entry `(i,j)` of the CountSketch matrix is the sign of `j` if `j` hashes to `i`. -/
@[simp] theorem countSketchMatrix_apply {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) (i : κ) (j : ι) :
    countSketchMatrix h σ i j = if h j = i then σ j else 0 := by
  rw [countSketchMatrix, Matrix.of_apply]
  simp only [Pi.single_apply, eq_comm]

/-- Column `j` of `countSketchMatrix h σ` is supported at its assigned bucket `h j`
with value `σ j`. -/
@[simp] theorem countSketchMatrix_col {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) (j : ι) :
    (countSketchMatrix h σ).col j = Pi.single (h j) (σ j) := by
  funext i
  rw [Matrix.col_apply, countSketchMatrix, Matrix.of_apply]

/-- The `i`th output coordinate of CountSketch sums the signed inputs assigned to bucket `i`. -/
@[simp] theorem countSketchMatrix_mulVec_apply {ι κ R : Type*} [Fintype ι] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] (h : ι → κ) (σ x : ι → R) (i : κ) :
    (countSketchMatrix h σ *ᵥ x) i = ∑ j ∈ Finset.univ.filter (fun j ↦ h j = i), σ j * x j := by
  simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_filter, countSketchMatrix_apply,
    ite_mul, zero_mul]

/-- The Euclidean norm of CountSketch applied to the coordinate vector at `j` is `|σ j|`;
in particular, a sign of absolute value one gives a unit column. -/
theorem norm_countSketchMatrix_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (h : ι → κ) (σ : ι → ℝ) (j : ι) :
    ‖(toLp 2 (countSketchMatrix h σ *ᵥ Pi.single j 1) : EuclideanSpace ℝ κ)‖ = |σ j| := by
  rw [Matrix.mulVec_single_one, countSketchMatrix_col, PiLp.toLp_single, PiLp.norm_single,
    Real.norm_eq_abs]

/-- Under `HasPairwiseUniformBuckets`, distinct columns hit any prescribed pair of buckets
with mass equal to the product of the uniform singleton masses. -/
theorem HasPairwiseUniformBuckets.measure_setOf_eq_and_eq {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h)
    {j l : ι} (hjl : j ≠ l) (a b : Fin k) :
    μ {ω | h ω j = a ∧ h ω l = b} = (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ := by
  have hmass (i : ι) (c : Fin k) : μ {ω | h ω i = c} = (k : ℝ≥0∞)⁻¹ := by
    have hlaw : μ {ω | h ω i = c} = uniformOn Set.univ ({c} : Set (Fin k)) :=
      (hh.hasLaw i).measure_eq (measurableSet_singleton c)
    rw [hlaw]
    simpa using (Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin k)) c)
  have hjoint : μ {ω | h ω j = a ∧ h ω l = b} =
      μ {ω | h ω j = a} * μ {ω | h ω l = b} :=
    (hh.pairwise_indepFun hjl).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
      (measurableSet_singleton b)
  rw [hjoint, hmass j a, hmass l b]

end TauCeti.Probability
