/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# CountSketch matrices

`countSketchMatrix` places each column's sign in its assigned bucket.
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
  Matrix.of fun i j ↦ if h j = i then σ j else 0

/-- The coordinates of `σ` have Rademacher law, and every subfamily of at most `m`
coordinates is mutually independent under `μ`. -/
structure HasKWiseIndepSigns {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (σ : Ω → ι → ℝ) (m : ℕ) : Prop where
  /-- Each sign has law `rademacherMeasure`, regardless of the independence order `m`. -/
  hasLaw (j : ι) : HasLaw (fun ω ↦ σ ω j) rademacherMeasure μ
  /-- The coordinates indexed by a finite set of size at most `m` are jointly independent. -/
  iIndepFun (s : Finset ι) (hs : s.card ≤ m) : iIndepFun (fun j : s ↦ fun ω ↦ σ ω j) μ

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

/-- The `i`th output coordinate of CountSketch sums the signed inputs assigned to bucket `i`. -/
@[simp] theorem countSketchMatrix_mulVec_apply {ι κ R : Type*} [Fintype ι] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] (h : ι → κ) (σ x : ι → R) (i : κ) :
    (countSketchMatrix h σ *ᵥ x) i = ∑ j ∈ Finset.univ.filter (fun j ↦ h j = i), σ j * x j := by
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [countSketchMatrix_apply]
    split <;> simp only [zero_mul]

/-- The Euclidean norm of CountSketch applied to the coordinate vector at `j` is `|σ j|`;
in particular, a sign of absolute value one gives a unit column. -/
theorem norm_countSketchMatrix_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (h : ι → κ) (σ : ι → ℝ) (j : ι) :
    ‖(toLp 2 (countSketchMatrix h σ *ᵥ Pi.single j 1) : EuclideanSpace ℝ κ)‖ = |σ j| := by
  have hcol : (countSketchMatrix h σ).col j = Pi.single (h j) (σ j) := by
    funext i
    simp only [Matrix.col_apply, countSketchMatrix_apply, Pi.single_apply, eq_comm]
  rw [Matrix.mulVec_single_one, hcol, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]

/-- Under `HasKWiseIndepSigns` with `2 ≤ m`, distinct signs are independent. -/
theorem HasKWiseIndepSigns.indepFun_of_two_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : Ω → ι → ℝ} {m : ℕ} (hσ : HasKWiseIndepSigns μ σ m) (hm : 2 ≤ m)
    {j l : ι} (hjl : j ≠ l) :
    (fun ω ↦ σ ω j) ⟂ᵢ[μ] (fun ω ↦ σ ω l) := by
  classical
  let s : Finset ι := {j, l}
  let j': s := ⟨j, by simp [s]⟩
  let l': s := ⟨l, by simp [s]⟩
  have hs : s.card = 2 := Finset.card_pair_eq_two_iff.mpr hjl
  have hindep : ProbabilityTheory.iIndepFun (fun i : s ↦ fun ω ↦ σ ω i) μ :=
    hσ.iIndepFun s (hs.le.trans hm)
  exact hindep.indepFun (fun he ↦ hjl (congrArg Subtype.val he) : j' ≠ l')

/-- Under `HasPairwiseUniformBuckets`, distinct columns hit any prescribed pair of buckets
with mass equal to the product of the uniform singleton masses. -/
theorem HasPairwiseUniformBuckets.measure_eq_buckets {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h)
    {j l : ι} (hjl : j ≠ l) (a b : Fin k) :
    μ {ω | h ω j = a ∧ h ω l = b} = (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ := by
  have hmass (i : ι) (c : Fin k) : μ {ω | h ω i = c} = (k : ℝ≥0∞)⁻¹ := by
    have hlaw : μ {ω | h ω i = c} = uniformOn Set.univ ({c} : Set (Fin k)) :=
      (hh.hasLaw i).measure_eq (measurableSet_singleton c)
    rw [hlaw, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  have hjoint : μ {ω | h ω j = a ∧ h ω l = b} =
      μ {ω | h ω j = a} * μ {ω | h ω l = b} :=
    (hh.pairwise_indepFun hjl).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
      (measurableSet_singleton b)
  rw [hjoint, hmass j a, hmass l b]

end TauCeti.Probability
