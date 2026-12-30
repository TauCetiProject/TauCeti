/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Box-counting dimension in finite-dimensional normed spaces

A bounded subset of a real seminormed space of finite dimension `n` is covered by a constant
multiple of `ε ^ (-n)` balls of radius `ε ≤ 1`, by the volumetric bound
`TauCeti.coveringNumber_le_of_subset_closedBall_mul_rpow`. Its box-counting dimensions are
therefore at most `n`. Conversely, in a finite-dimensional real normed space, any set with nonempty
interior has Hausdorff dimension `n`, and hence both box-counting dimensions at least `n`.
Together these show that every bounded subset with nonempty interior has both box-counting
dimensions equal to `n`.

Continuous linear equivalences are bi-Lipschitz, so they preserve both box-counting dimensions.

## Main results

* `ContinuousLinearEquiv.upperBoxDim_image`, `ContinuousLinearEquiv.lowerBoxDim_image`,
  `ContinuousLinearEquiv.upperBoxDim_preimage`, `ContinuousLinearEquiv.lowerBoxDim_preimage`:
  continuous linear equivalences preserve both box-counting dimensions.
* `Bornology.IsBounded.upperBoxDim_le_finrank`, `Bornology.IsBounded.lowerBoxDim_le_finrank`:
  a bounded set has both box-counting dimensions at most the dimension of the space.
* `TauCeti.finrank_le_lowerBoxDim_of_mem_nhds`, `TauCeti.finrank_le_upperBoxDim_of_mem_nhds`,
  `TauCeti.finrank_le_lowerBoxDim_of_nonempty_interior`,
  `TauCeti.finrank_le_upperBoxDim_of_nonempty_interior`: sets containing a neighbourhood or having
  nonempty interior have both box-counting dimensions at least the dimension of the space.
* `Bornology.IsBounded.lowerBoxDim_eq_finrank_of_mem_nhds`,
  `Bornology.IsBounded.upperBoxDim_eq_finrank_of_mem_nhds`,
  `Bornology.IsBounded.lowerBoxDim_eq_finrank_of_nonempty_interior`,
  `Bornology.IsBounded.upperBoxDim_eq_finrank_of_nonempty_interior`: bounded sets with nonempty
  interior have both box-counting dimensions equal to the dimension of the space.
* `TauCeti.lowerBoxDim_ball`, `TauCeti.upperBoxDim_ball`, `TauCeti.lowerBoxDim_closedBall`,
  `TauCeti.upperBoxDim_closedBall`, `TauCeti.lowerBoxDim_Icc`, `TauCeti.upperBoxDim_Icc`,
  `TauCeti.lowerBoxDim_Ioo`, `TauCeti.upperBoxDim_Ioo`: dimensions of positive-radius balls and
  nondegenerate intervals.
* `NNReal.upperBoxDim_le_one_of_isBounded`: a bounded set of nonnegative reals has upper
  box-counting dimension at most one.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Example 1.1.2.
-/

public section

open Filter Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

section ContinuousLinearEquiv

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₁]

/-- A continuous (semi)linear equivalence preserves the upper box-counting dimension of images. -/
@[simp]
theorem ContinuousLinearEquiv.upperBoxDim_image (e : E ≃SL[σ₁₂] F) (A : Set E) :
    upperBoxDim (e '' A) = upperBoxDim A :=
  le_antisymm (e.lipschitzWith.upperBoxDim_image_le A) <| by
    simpa only [e.symm_image_image] using e.symm.lipschitzWith.upperBoxDim_image_le (e '' A)

/-- A continuous (semi)linear equivalence preserves the lower box-counting dimension of images. -/
@[simp]
theorem ContinuousLinearEquiv.lowerBoxDim_image (e : E ≃SL[σ₁₂] F) (A : Set E) :
    lowerBoxDim (e '' A) = lowerBoxDim A :=
  le_antisymm (e.lipschitzWith.lowerBoxDim_image_le A) <| by
    simpa only [e.symm_image_image] using e.symm.lipschitzWith.lowerBoxDim_image_le (e '' A)

/-- A continuous (semi)linear equivalence preserves the upper box-counting dimension of
preimages. -/
@[simp]
theorem ContinuousLinearEquiv.upperBoxDim_preimage (e : E ≃SL[σ₁₂] F) (B : Set F) :
    upperBoxDim (e ⁻¹' B) = upperBoxDim B := by
  rw [← e.image_symm_eq_preimage, e.symm.upperBoxDim_image]

/-- A continuous (semi)linear equivalence preserves the lower box-counting dimension of
preimages. -/
@[simp]
theorem ContinuousLinearEquiv.lowerBoxDim_preimage (e : E ≃SL[σ₁₂] F) (B : Set F) :
    lowerBoxDim (e ⁻¹' B) = lowerBoxDim B := by
  rw [← e.image_symm_eq_preimage, e.symm.lowerBoxDim_image]

end ContinuousLinearEquiv

/-- A bounded subset of a finite-dimensional real seminormed space has upper box-counting dimension
at most the dimension of the space. -/
theorem Bornology.IsBounded.upperBoxDim_le_finrank {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ finrank ℝ E := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall 0
  have hr' : A ⊆ closedBall (0 : E) (r.toNNReal : ℝ) :=
    hr.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal r))
  rw [← ENNReal.coe_natCast]
  refine upperBoxDim_le_of_eventually_le_mul (C := (1 + 2 * r.toNNReal) ^ finrank ℝ E)
    (by finiteness) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  simpa using coveringNumber_le_of_subset_closedBall_mul_rpow (γ := 0) hε.2 (by simpa using hr')

/-- A bounded subset of a finite-dimensional real seminormed space has lower box-counting dimension
at most the dimension of the space. -/
theorem Bornology.IsBounded.lowerBoxDim_le_finrank {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    lowerBoxDim A ≤ finrank ℝ E :=
  lowerBoxDim_le_upperBoxDim.trans hA.upperBoxDim_le_finrank

section NormedFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A neighbourhood of a point in a finite-dimensional real normed space has lower box-counting
dimension at least the dimension of the space. -/
theorem TauCeti.finrank_le_lowerBoxDim_of_mem_nhds {x : E} {A : Set E} (h : A ∈ 𝓝 x) :
    (finrank ℝ E : ℝ≥0∞) ≤ lowerBoxDim A := by
  rw [← Real.dimH_of_mem_nhds h]
  exact dimH_le_lowerBoxDim A

/-- A neighbourhood of a point in a finite-dimensional real normed space has upper box-counting
dimension at least the dimension of the space. -/
theorem TauCeti.finrank_le_upperBoxDim_of_mem_nhds {x : E} {A : Set E} (h : A ∈ 𝓝 x) :
    (finrank ℝ E : ℝ≥0∞) ≤ upperBoxDim A :=
  (finrank_le_lowerBoxDim_of_mem_nhds h).trans lowerBoxDim_le_upperBoxDim

/-- A subset with nonempty interior of a finite-dimensional real normed space has lower
box-counting dimension at least the dimension of the space. -/
theorem TauCeti.finrank_le_lowerBoxDim_of_nonempty_interior {A : Set E}
    (h : (interior A).Nonempty) : (finrank ℝ E : ℝ≥0∞) ≤ lowerBoxDim A :=
  let ⟨_, hx⟩ := h
  finrank_le_lowerBoxDim_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)

/-- A subset with nonempty interior of a finite-dimensional real normed space has upper
box-counting dimension at least the dimension of the space. -/
theorem TauCeti.finrank_le_upperBoxDim_of_nonempty_interior {A : Set E}
    (h : (interior A).Nonempty) : (finrank ℝ E : ℝ≥0∞) ≤ upperBoxDim A :=
  (finrank_le_lowerBoxDim_of_nonempty_interior h).trans lowerBoxDim_le_upperBoxDim

/-- A bounded neighbourhood of a point in a finite-dimensional real normed space has lower
box-counting dimension equal to the dimension of the space. -/
theorem Bornology.IsBounded.lowerBoxDim_eq_finrank_of_mem_nhds {A : Set E}
    (hA : Bornology.IsBounded A) {x : E} (hx : A ∈ 𝓝 x) :
    lowerBoxDim A = finrank ℝ E :=
  le_antisymm hA.lowerBoxDim_le_finrank (finrank_le_lowerBoxDim_of_mem_nhds hx)

/-- A bounded neighbourhood of a point in a finite-dimensional real normed space has upper
box-counting dimension equal to the dimension of the space. -/
theorem Bornology.IsBounded.upperBoxDim_eq_finrank_of_mem_nhds {A : Set E}
    (hA : Bornology.IsBounded A) {x : E} (hx : A ∈ 𝓝 x) :
    upperBoxDim A = finrank ℝ E :=
  le_antisymm hA.upperBoxDim_le_finrank (finrank_le_upperBoxDim_of_mem_nhds hx)

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has lower
box-counting dimension equal to the dimension of the space (Bishop and Peres, Example 1.1.2). -/
theorem Bornology.IsBounded.lowerBoxDim_eq_finrank_of_nonempty_interior {A : Set E}
    (hA : Bornology.IsBounded A) (h : (interior A).Nonempty) :
    lowerBoxDim A = finrank ℝ E :=
  le_antisymm hA.lowerBoxDim_le_finrank (finrank_le_lowerBoxDim_of_nonempty_interior h)

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has upper
box-counting dimension equal to the dimension of the space (Bishop and Peres, Example 1.1.2). -/
theorem Bornology.IsBounded.upperBoxDim_eq_finrank_of_nonempty_interior {A : Set E}
    (hA : Bornology.IsBounded A) (h : (interior A).Nonempty) :
    upperBoxDim A = finrank ℝ E :=
  le_antisymm hA.upperBoxDim_le_finrank (finrank_le_upperBoxDim_of_nonempty_interior h)

/-- An open ball of positive radius in a finite-dimensional real normed space has lower
box-counting dimension equal to the dimension of the space. -/
theorem TauCeti.lowerBoxDim_ball (x : E) {r : ℝ} (hr : 0 < r) :
    lowerBoxDim (ball x r) = finrank ℝ E :=
  isBounded_ball.lowerBoxDim_eq_finrank_of_mem_nhds (ball_mem_nhds x hr)

/-- An open ball of positive radius in a finite-dimensional real normed space has upper
box-counting dimension equal to the dimension of the space. -/
theorem TauCeti.upperBoxDim_ball (x : E) {r : ℝ} (hr : 0 < r) :
    upperBoxDim (ball x r) = finrank ℝ E :=
  isBounded_ball.upperBoxDim_eq_finrank_of_mem_nhds (ball_mem_nhds x hr)

/-- A closed ball of positive radius in a finite-dimensional real normed space has lower
box-counting dimension equal to the dimension of the space. -/
theorem TauCeti.lowerBoxDim_closedBall (x : E) {r : ℝ} (hr : 0 < r) :
    lowerBoxDim (closedBall x r) = finrank ℝ E :=
  isBounded_closedBall.lowerBoxDim_eq_finrank_of_mem_nhds (closedBall_mem_nhds x hr)

/-- A closed ball of positive radius in a finite-dimensional real normed space has upper
box-counting dimension equal to the dimension of the space. -/
theorem TauCeti.upperBoxDim_closedBall (x : E) {r : ℝ} (hr : 0 < r) :
    upperBoxDim (closedBall x r) = finrank ℝ E :=
  isBounded_closedBall.upperBoxDim_eq_finrank_of_mem_nhds (closedBall_mem_nhds x hr)

end NormedFiniteDimensional

/-- A nondegenerate closed real interval has lower box-counting dimension `1`. -/
theorem TauCeti.lowerBoxDim_Icc {a b : ℝ} (h : a < b) : lowerBoxDim (Icc a b) = 1 := by
  simpa using isBounded_Icc a b |>.lowerBoxDim_eq_finrank_of_nonempty_interior
    (by rw [interior_Icc]; exact nonempty_Ioo.2 h)

/-- A nondegenerate closed real interval has upper box-counting dimension `1`. -/
theorem TauCeti.upperBoxDim_Icc {a b : ℝ} (h : a < b) : upperBoxDim (Icc a b) = 1 := by
  simpa using isBounded_Icc a b |>.upperBoxDim_eq_finrank_of_nonempty_interior
    (by rw [interior_Icc]; exact nonempty_Ioo.2 h)

/-- A nondegenerate open real interval has lower box-counting dimension `1`. -/
theorem TauCeti.lowerBoxDim_Ioo {a b : ℝ} (h : a < b) : lowerBoxDim (Ioo a b) = 1 := by
  simpa using isBounded_Ioo a b |>.lowerBoxDim_eq_finrank_of_nonempty_interior
    (by rw [interior_Ioo]; exact nonempty_Ioo.2 h)

/-- A nondegenerate open real interval has upper box-counting dimension `1`. -/
theorem TauCeti.upperBoxDim_Ioo {a b : ℝ} (h : a < b) : upperBoxDim (Ioo a b) = 1 := by
  simpa using isBounded_Ioo a b |>.upperBoxDim_eq_finrank_of_nonempty_interior
    (by rw [interior_Ioo]; exact nonempty_Ioo.2 h)

/-- A bounded set of nonnegative real numbers has upper box-counting dimension at most one. -/
theorem NNReal.upperBoxDim_le_one_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ 1 := by
  rw [← NNReal.isometry_coe.upperBoxDim_image]
  simpa using (NNReal.isometry_coe.lipschitzWith.isBounded_image hA).upperBoxDim_le_finrank
