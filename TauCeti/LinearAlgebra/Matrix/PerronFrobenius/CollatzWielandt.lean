/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.MulVecNorm
import TauCeti.Algebra.Order.GroupWithZero.Pi
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The Collatz–Wielandt bound and weighted row sums

Let `A` be an entrywise nonnegative square matrix over a linearly ordered semifield and `v` a vector
with strictly positive entries such that `A v ≤ r v`. The Collatz–Wielandt bound says that
`t y ≤ A y` for a nonzero nonnegative vector `y` forces `t ≤ r`. Applied to the vector of norms of
an eigenvector, it bounds the norm of every eigenvalue of a matrix `A` over a normed field whose
entry norms are dominated by a real matrix `B` with `B v ≤ r v`.

With `B` the matrix of entry norms of `A`, this becomes a bound on the spectral radius by weighted
row sums. If positive weights `w` satisfy `∑ j, ‖A i j‖ * w j ≤ r * w i` for every row, then the
spectral radius of `A` over its base field is at most `ENNReal.ofReal r`; with a nonempty index type
and `w = 1`, `r` can be the largest row sum `∑ j, ‖A i j‖`. Strict inequalities
`∑ j, ‖A i j‖ * w j < w i` for nonnegative `w` imply that the spectral radius is less than `1`. On
an empty index type these row hypotheses are vacuous, the spectral radius is zero, and
`ENNReal.ofReal r` is also zero when `r` is negative.

None of these statements assumes strict positivity of `A` or the existence of a Perron
eigenvector.

## Main results

* `Matrix.le_of_smul_le_mulVec`: the Collatz–Wielandt bound against a positive vector.
* `Matrix.norm_le_of_norm_le_of_mulVec_le_smul`: if a real matrix `B` dominates the entry norms of
  `A` and `B v ≤ r v` for a strictly positive vector `v`, then every eigenvalue of `A` has norm at
  most `r`.
* `Matrix.norm_le_of_mulVec_le_smul`: if `A v ≤ r v` for a strictly positive vector `v` and an
  entrywise nonnegative real matrix `A`, then every complex eigenvalue of `A` has modulus at most
  `r`.
* `Matrix.spectralRadius_le_ofReal_of_sum_norm_mul_le`: the spectral radius of `A` over its base
  field is at most `ENNReal.ofReal r` when positive weights `w` satisfy
  `∑ j, ‖A i j‖ * w j ≤ r * w i` for every row `i`.
* `Matrix.spectralRadius_lt_one_of_sum_norm_mul_lt`: the spectral radius of `A` over its base field
  is less than `1` when nonnegative weights `w` satisfy `∑ j, ‖A i j‖ * w j < w i` for every row
  `i`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer (2006), Chapter 1.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Section 8.1.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

section OrderedSemifield

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix n n K}
  {v y : n → K} {r t : K}

/-- **Collatz–Wielandt bound.** Let `A` be entrywise nonnegative with `A v ≤ r v` for a vector `v`
all of whose entries are strictly positive. If `t y ≤ A y` entrywise for some nonzero nonnegative
vector `y`, then `t ≤ r`. -/
theorem le_of_smul_le_mulVec (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v ≤ r • v) (hy : 0 ≤ y) (hy0 : y ≠ 0) (h : t • y ≤ A *ᵥ y) : t ≤ r := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  have : Nonempty n := ⟨j⟩
  obtain ⟨i, hyc, hyi⟩ := TauCeti.exists_le_smul_of_pos hv y
  set c := y i / v i
  have hc : 0 < c := (mul_pos_iff_of_pos_right (hv j)).mp <| by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      ((hy j).lt_of_ne' hj).trans_le (hyc j)
  have key : t * y i ≤ r * y i :=
    calc t * y i = (t • y) i := by rw [Pi.smul_apply, smul_eq_mul]
      _ ≤ (A *ᵥ y) i := h i
      _ ≤ (A *ᵥ (c • v)) i := mulVec_mono hA hyc i
      _ ≤ (c • (r • v)) i := by
        rw [mulVec_smul]
        exact smul_le_smul_of_nonneg_left hAv hc.le i
      _ = r * y i := by simp [hyi, mul_left_comm]
  exact le_of_mul_le_mul_right key (hyi ▸ mul_pos hc (hv i))

end OrderedSemifield

section Real

variable {v : n → ℝ} {r : ℝ}

/-- If a real matrix `B` dominates a matrix `A` over a normed field entrywise,
`‖A i j‖ ≤ B i j`, and `B v ≤ r v` for a vector `v` with strictly positive entries, then `r`
bounds the norm of every eigenvalue of `A`. -/
theorem norm_le_of_norm_le_of_mulVec_le_smul {𝕜 : Type*} [NormedField 𝕜] (A : Matrix n n 𝕜)
    {B : Matrix n n ℝ} (hAB : ∀ i j, ‖A i j‖ ≤ B i j) (hv : ∀ i, 0 < v i)
    (hBv : B *ᵥ v ≤ r • v) {μ : 𝕜} {z : n → 𝕜} (hz : z ≠ 0)
    (hAz : A *ᵥ z = μ • z) : ‖μ‖ ≤ r :=
  le_of_smul_le_mulVec (fun i j => (norm_nonneg _).trans (hAB i j)) hv hBv
    (fun _ => norm_nonneg _) (fun h => hz (funext fun i => norm_eq_zero.1 (congrFun h i)))
    (norm_smul_le_mulVec_norm_of_norm_le hAB hAz)

/-- If `A v ≤ r v` for a vector `v` with strictly positive entries and an entrywise nonnegative
real matrix `A`, then `r` bounds the modulus of every complex eigenvalue. -/
theorem norm_le_of_mulVec_le_smul {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v ≤ r • v) {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0)
    (hAz : A.map (↑) *ᵥ z = μ • z) : ‖μ‖ ≤ r :=
  norm_le_of_norm_le_of_mulVec_le_smul _
    (fun i j => by rw [map_apply, Complex.norm_of_nonneg (hA i j)]) hv hAv hz hAz

/-- **Weighted row-sum bound on the spectral radius.** If positive weights `w` satisfy
`∑ j, ‖A i j‖ * w j ≤ r * w i` for every row `i` of a square matrix `A` over a normed field `𝕜`,
then the spectral radius of `A` over `𝕜` is at most `ENNReal.ofReal r`. For a real matrix `A`, its
full spectral radius is bounded by taking `𝕜 = ℂ` and `A.map (↑)`. For a nonempty index type and
`w = 1`, `r` can be the largest row sum `∑ j, ‖A i j‖`. If the index type is empty, the row
hypotheses hold vacuously and the spectral radius is zero. -/
theorem spectralRadius_le_ofReal_of_sum_norm_mul_le {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix n n 𝕜) {w : n → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i, ∑ j, ‖A i j‖ * w j ≤ r * w i) : spectralRadius 𝕜 A ≤ ENNReal.ofReal r := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal <| A.norm_le_of_norm_le_of_mulVec_le_smul (B := A.map (‖·‖))
    (fun i j => (map_apply ..).ge) hw (fun i => ?_) hz hAz
  simpa only [mulVec_apply_eq_sum, map_apply, Pi.smul_apply, smul_eq_mul] using h i

/-- If nonnegative weights `w` satisfy the strict inequalities `∑ j, ‖A i j‖ * w j < w i` for every
row `i` of a square matrix `A` over a normed field `𝕜`, then the spectral radius of `A` over `𝕜` is
less than `1`. For a real matrix `A`, its full spectral radius is bounded by taking `𝕜 = ℂ` and
`A.map (↑)`. -/
theorem spectralRadius_lt_one_of_sum_norm_mul_lt {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix n n 𝕜) {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, ∑ j, ‖A i j‖ * w j < w i) :
    spectralRadius 𝕜 A < 1 := by
  cases isEmpty_or_nonempty n
  · simp [spectralRadius_of_subsingleton]
  have hw' (i : n) : 0 < w i :=
    (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hw j)).trans_lt (h i)
  -- On a nonempty index type, the largest weighted row ratio is attained at some `i`.
  obtain ⟨i, hi, -⟩ := TauCeti.exists_le_smul_of_pos hw' fun i => ∑ j, ‖A i j‖ * w j
  refine (A.spectralRadius_le_ofReal_of_sum_norm_mul_le
    (r := (∑ j, ‖A i j‖ * w j) / w i) hw' fun k => by simpa using hi k).trans_lt ?_
  rw [ENNReal.ofReal_lt_one, div_lt_one (hw' i)]
  exact h i

end Real

end Matrix
