/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Topology.MetricSpace.BoxCountingDimension.Map

/-!
# Box-counting dimension in finite-dimensional normed spaces

A bounded subset of a real seminormed space of finite dimension `n` is covered by a constant
multiple of `ε ^ (-n)` balls of radius `ε ≤ 1`, by the volumetric bound
`TauCeti.coveringNumber_le_of_subset_closedBall_mul_rpow`. Its box-counting dimensions are
therefore at most `n`. In a normed space, if the set also has nonempty interior, its Hausdorff
dimension already equals `n`, so both box-counting dimensions equal `n`. Continuous semilinear
equivalences over isometric scalar homomorphisms preserve both box-counting dimensions.

## Main results

* `Bornology.IsBounded.upperBoxDim_le_finrank` and `Bornology.IsBounded.lowerBoxDim_le_finrank`:
  a bounded set has both box-counting dimensions at most the dimension of the space.
* `TauCeti.finrank_le_lowerBoxDim_of_mem_nhds`, `TauCeti.finrank_le_upperBoxDim_of_mem_nhds`,
  `TauCeti.finrank_le_lowerBoxDim_of_nonempty_interior` and
  `TauCeti.finrank_le_upperBoxDim_of_nonempty_interior`: neighbourhoods and sets with nonempty
  interior have both box-counting dimensions at least the dimension of the space.
* `Bornology.IsBounded.lowerBoxDim_eq_finrank_of_mem_nhds`,
  `Bornology.IsBounded.upperBoxDim_eq_finrank_of_mem_nhds`,
  `Bornology.IsBounded.lowerBoxDim_eq_finrank_of_nonempty_interior` and
  `Bornology.IsBounded.upperBoxDim_eq_finrank_of_nonempty_interior`: a bounded neighbourhood or
  bounded set with nonempty interior in a finite-dimensional real normed space has both
  box-counting dimensions equal to the dimension of the space.
* `TauCeti.lowerBoxDim_ball`, `TauCeti.upperBoxDim_ball`, `TauCeti.lowerBoxDim_closedBall` and
  `TauCeti.upperBoxDim_closedBall`: positive-radius open and closed balls have both box-counting
  dimensions equal to the dimension of the space.
* `Real.lowerBoxDim_Icc`, `Real.upperBoxDim_Icc`, `Real.lowerBoxDim_Ioo` and
  `Real.upperBoxDim_Ioo`: nondegenerate closed and open intervals have both box-counting dimensions
  equal to one.
* `ContinuousLinearEquiv.upperBoxDim_image`, `ContinuousLinearEquiv.lowerBoxDim_image`,
  `ContinuousLinearEquiv.upperBoxDim_preimage` and
  `ContinuousLinearEquiv.lowerBoxDim_preimage`: invariance under continuous semilinear
  equivalences over isometric scalar homomorphisms.
* `NNReal.upperBoxDim_le_one_of_isBounded`: a bounded set of nonnegative reals has upper
  box-counting dimension at most one.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Example 1.1.2.
* The `ContinuousLinearEquiv` invariance lemmas are modeled on
  `ContinuousLinearEquiv.dimH_image` and `ContinuousLinearEquiv.dimH_preimage` in Yury
  Kudryashov's `Mathlib.Topology.MetricSpace.HausdorffDimension`.
-/

public section

open Filter Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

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

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A neighbourhood of a point in a real normed space has lower box-counting dimension at least
the dimension of the space (which is `0` when infinite-dimensional). -/
theorem TauCeti.finrank_le_lowerBoxDim_of_mem_nhds {x : E} {A : Set E} (h : A ∈ 𝓝 x) :
    (finrank ℝ E : ℝ≥0∞) ≤ lowerBoxDim A := by
  by_cases hE : FiniteDimensional ℝ E
  · rw [← Real.dimH_of_mem_nhds h]
    exact dimH_le_lowerBoxDim A
  · simp [Module.finrank_of_not_finite hE]

/-- A neighbourhood of a point in a real normed space has upper box-counting dimension at least
the dimension of the space (which is `0` when infinite-dimensional). -/
theorem TauCeti.finrank_le_upperBoxDim_of_mem_nhds {x : E} {A : Set E} (h : A ∈ 𝓝 x) :
    (finrank ℝ E : ℝ≥0∞) ≤ upperBoxDim A :=
  (finrank_le_lowerBoxDim_of_mem_nhds h).trans lowerBoxDim_le_upperBoxDim

/-- A subset with nonempty interior of a real normed space has lower box-counting dimension at
least the dimension of the space (which is `0` when infinite-dimensional). -/
theorem TauCeti.finrank_le_lowerBoxDim_of_nonempty_interior {A : Set E}
    (h : (interior A).Nonempty) : (finrank ℝ E : ℝ≥0∞) ≤ lowerBoxDim A :=
  let ⟨_, hx⟩ := h
  finrank_le_lowerBoxDim_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)

/-- A subset with nonempty interior of a real normed space has upper box-counting dimension at
least the dimension of the space (which is `0` when infinite-dimensional). -/
theorem TauCeti.finrank_le_upperBoxDim_of_nonempty_interior {A : Set E}
    (h : (interior A).Nonempty) : (finrank ℝ E : ℝ≥0∞) ≤ upperBoxDim A :=
  (finrank_le_lowerBoxDim_of_nonempty_interior h).trans lowerBoxDim_le_upperBoxDim

end NormedSpace

section NormedFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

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
  le_antisymm hA.upperBoxDim_le_finrank
    ((hA.lowerBoxDim_eq_finrank_of_nonempty_interior h).symm.trans_le lowerBoxDim_le_upperBoxDim)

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

/-- A nondegenerate closed interval `[a, b]` in `ℝ` has lower box-counting dimension one. -/
theorem Real.lowerBoxDim_Icc {a b : ℝ} (hab : a < b) : lowerBoxDim (Icc a b) = 1 := by
  simpa using (isBounded_Icc a b).lowerBoxDim_eq_finrank_of_nonempty_interior
    (by simp [interior_Icc, hab])

/-- A nondegenerate closed interval `[a, b]` in `ℝ` has upper box-counting dimension one. -/
theorem Real.upperBoxDim_Icc {a b : ℝ} (hab : a < b) : upperBoxDim (Icc a b) = 1 := by
  simpa using (isBounded_Icc a b).upperBoxDim_eq_finrank_of_nonempty_interior
    (by simp [interior_Icc, hab])

/-- A nondegenerate open interval `(a, b)` in `ℝ` has lower box-counting dimension one. -/
theorem Real.lowerBoxDim_Ioo {a b : ℝ} (hab : a < b) : lowerBoxDim (Ioo a b) = 1 := by
  simpa using (isBounded_Ioo a b).lowerBoxDim_eq_finrank_of_nonempty_interior
    (by simp [interior_Ioo, hab])

/-- A nondegenerate open interval `(a, b)` in `ℝ` has upper box-counting dimension one. -/
theorem Real.upperBoxDim_Ioo {a b : ℝ} (hab : a < b) : upperBoxDim (Ioo a b) = 1 := by
  simpa using (isBounded_Ioo a b).upperBoxDim_eq_finrank_of_nonempty_interior
    (by simp [interior_Ioo, hab])

section ContinuousLinearEquiv

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [RingHomIsometric σ₁₂]

/-- A continuous semilinear equivalence over isometric scalar homomorphisms preserves the upper
box-counting dimension of images. -/
@[simp]
theorem ContinuousLinearEquiv.upperBoxDim_image (e : E ≃SL[σ₁₂] F) (A : Set E) :
    upperBoxDim (e '' A) = upperBoxDim A := by
  have : RingHomIsometric σ₂₁ := RingHomIsometric.inv σ₁₂
  exact e.lipschitzWith.lipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn
    e.symm.lipschitzWith.lipschitzOnWith fun x _ ↦ e.symm_apply_apply x

/-- A continuous semilinear equivalence over isometric scalar homomorphisms preserves the lower
box-counting dimension of images. -/
@[simp]
theorem ContinuousLinearEquiv.lowerBoxDim_image (e : E ≃SL[σ₁₂] F) (A : Set E) :
    lowerBoxDim (e '' A) = lowerBoxDim A := by
  have : RingHomIsometric σ₂₁ := RingHomIsometric.inv σ₁₂
  exact e.lipschitzWith.lipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn
    e.symm.lipschitzWith.lipschitzOnWith fun x _ ↦ e.symm_apply_apply x

/-- A continuous semilinear equivalence over isometric scalar homomorphisms preserves the upper
box-counting dimension of preimages. -/
@[simp]
theorem ContinuousLinearEquiv.upperBoxDim_preimage (e : E ≃SL[σ₁₂] F) (B : Set F) :
    upperBoxDim (e ⁻¹' B) = upperBoxDim B := by
  have : RingHomIsometric σ₂₁ := RingHomIsometric.inv σ₁₂
  rw [← e.image_symm_eq_preimage, e.symm.upperBoxDim_image]

/-- A continuous semilinear equivalence over isometric scalar homomorphisms preserves the lower
box-counting dimension of preimages. -/
@[simp]
theorem ContinuousLinearEquiv.lowerBoxDim_preimage (e : E ≃SL[σ₁₂] F) (B : Set F) :
    lowerBoxDim (e ⁻¹' B) = lowerBoxDim B := by
  have : RingHomIsometric σ₂₁ := RingHomIsometric.inv σ₁₂
  rw [← e.image_symm_eq_preimage, e.symm.lowerBoxDim_image]

end ContinuousLinearEquiv

/-- A bounded set of nonnegative real numbers has upper box-counting dimension at most one. -/
theorem NNReal.upperBoxDim_le_one_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ 1 := by
  rw [← NNReal.isometry_coe.upperBoxDim_image]
  simpa using (NNReal.isometry_coe.lipschitzWith.isBounded_image hA).upperBoxDim_le_finrank
