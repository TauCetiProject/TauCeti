/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Width
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Mean width

The *mean width* of a set `K` in a finite-dimensional real inner product space `E` is the
average of its width function `w_K(u) = h_K(u) + h_K(-u)` over the unit sphere, for the uniform
law `σ = TauCeti.Probability.uniformSphereMeasure E`:

`meanWidth K = ∫ w_K(u) dσ(u)` (`Set.meanWidth`).

It is the average width, not the average support function: in a nontrivial space a ball of
radius `r ≥ 0` has mean width `2 r` (`Set.meanWidth_closedBall`). Since `σ` is invariant under
`u ↦ -u`, the mean width of a bounded set is twice the average of its support function
(`Set.meanWidth_eq_two_mul_integral_realSupportFunction`). For bounded sets the mean width is
nonnegative, additive under Minkowski sums of nonempty sets, positively homogeneous, monotone,
at most the diameter, and invariant under rigid motions (`Set.meanWidth_image_affineIsometryEquiv`).
In dimension zero the sphere is empty, `σ = 0`, and every mean width is zero.

Mean width is the quantity in Cauchy's perimeter formula (the perimeter of a planar convex body
is `π` times its mean width) and in Crofton's formula for curves.

## Main declarations

* `Set.meanWidth K`: the average of the width of `K` over the unit sphere.
* `Set.meanWidth_eq_two_mul_integral_realSupportFunction`: `meanWidth K = 2 ∫ h_K dσ`.
* `Set.meanWidth_add`, `Set.meanWidth_smul`, `Set.meanWidth_mono`, `Set.meanWidth_nonneg`:
  Minkowski additivity, homogeneity, monotonicity and nonnegativity.
* `Set.meanWidth_sum`: additivity over finite Minkowski sums of nonempty bounded sets.
* `Set.meanWidth_vadd`, `Set.meanWidth_image_linearIsometryEquiv`,
  `Set.meanWidth_image_affineIsometryEquiv`: invariance under rigid motions.
* `Set.meanWidth_le_diam` and `Set.meanWidth_closedBall`.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, §1.7 and §4.2 (mean width).
-/

public section

noncomputable section

open Bornology Metric MeasureTheory TauCeti.Probability
open scoped RealInnerProductSpace Pointwise

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- The mean width of a set: the average of its width function `u ↦ h_K(u) + h_K(-u)` over the
unit sphere, for the uniform law on the sphere. In a nontrivial space a ball of radius `r ≥ 0`
has mean width `2 r`. -/
def meanWidth (K : Set E) : ℝ :=
  ∫ u : sphere (0 : E) 1, widthFunction K u ∂uniformSphereMeasure E

/-- The defining formula for the mean width. -/
theorem meanWidth_def (K : Set E) :
    meanWidth K = ∫ u : sphere (0 : E) 1, widthFunction K u ∂uniformSphereMeasure E := (rfl)

/-- The support function of a bounded set is integrable on the sphere. -/
theorem integrable_realSupportFunction_uniformSphereMeasure (hK : IsBounded K) :
    Integrable (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u) (uniformSphereMeasure E) :=
  (continuous_realSupportFunction hK).integrable_uniformSphereMeasure

/-- The width function of a bounded set is integrable on the sphere. -/
theorem integrable_widthFunction_uniformSphereMeasure (hK : IsBounded K) :
    Integrable (fun u : sphere (0 : E) 1 ↦ widthFunction K u) (uniformSphereMeasure E) :=
  (continuous_widthFunction hK).integrable_uniformSphereMeasure

/-- The mean width of a bounded set is twice the average of its support function over the unit
sphere. -/
theorem meanWidth_eq_two_mul_integral_realSupportFunction (hK : IsBounded K) :
    meanWidth K =
      2 * ∫ u : sphere (0 : E) 1, realSupportFunction K u ∂uniformSphereMeasure E := by
  -- The uniform law is invariant under the antipodal map `u ↦ -u`.
  have hneg : ∫ u : sphere (0 : E) 1, realSupportFunction K (-u) ∂uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, realSupportFunction K u ∂uniformSphereMeasure E :=
    (LinearIsometryEquiv.neg ℝ).integral_comp_uniformSphereMeasure (realSupportFunction K)
  rw [meanWidth_def]
  simp only [widthFunction_def]
  rw [integral_add (integrable_realSupportFunction_uniformSphereMeasure hK), hneg, two_mul]
  exact ((continuous_realSupportFunction hK).comp continuous_neg).integrable_uniformSphereMeasure

/-- The mean width of the empty set is zero. -/
@[simp] theorem meanWidth_empty : meanWidth (∅ : Set E) = 0 := by
  simp [meanWidth_def]

/-- A point has mean width zero. -/
@[simp] theorem meanWidth_singleton (x : E) : meanWidth {x} = 0 := by
  simp [meanWidth_def]

/-- Taking the convex hull of a set does not change its mean width. -/
@[simp] theorem meanWidth_convexHull (K : Set E) : meanWidth (convexHull ℝ K) = meanWidth K := by
  simp [meanWidth_def]

/-- Taking the closure of a set does not change its mean width. -/
@[simp] theorem meanWidth_closure (K : Set E) : meanWidth (closure K) = meanWidth K := by
  simp [meanWidth_def]

/-- The mean width of a bounded set is nonnegative. -/
theorem meanWidth_nonneg (hK : IsBounded K) : 0 ≤ meanWidth K :=
  integral_nonneg fun u ↦ widthFunction_nonneg hK u

/-- The mean width is additive under Minkowski sums of nonempty bounded sets. -/
theorem meanWidth_add (hK : K.Nonempty) (hL : L.Nonempty) (hKb : IsBounded K)
    (hLb : IsBounded L) : meanWidth (K + L) = meanWidth K + meanWidth L := by
  simp only [meanWidth_def, widthFunction_add hK hL hKb hLb]
  exact integral_add (integrable_widthFunction_uniformSphereMeasure hKb)
    (integrable_widthFunction_uniformSphereMeasure hLb)

/-- Scaling a set by `c ≥ 0` scales its mean width by `c`. -/
theorem meanWidth_smul (K : Set E) {c : ℝ} (hc : 0 ≤ c) :
    meanWidth (c • K) = c * meanWidth K := by
  simp only [meanWidth_def, widthFunction_smul _ _ hc, integral_const_mul]

/-- The mean width is monotone under inclusion in a bounded set. -/
theorem meanWidth_mono (hKL : K ⊆ L) (hL : IsBounded L) :
    meanWidth K ≤ meanWidth L :=
  integral_mono (integrable_widthFunction_uniformSphereMeasure (hL.subset hKL))
    (integrable_widthFunction_uniformSphereMeasure hL) fun u ↦ widthFunction_mono hKL hL u

/-- The mean width of a bounded set is invariant under translation. -/
theorem meanWidth_vadd (hK : IsBounded K) (a : E) : meanWidth (a +ᵥ K) = meanWidth K := by
  simp only [meanWidth_def, widthFunction_vadd hK]

/-- The mean width is additive over finite Minkowski sums of nonempty bounded sets. -/
theorem meanWidth_sum {ι : Type*} (s : Finset ι) {A : ι → Set E}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hb : ∀ i ∈ s, IsBounded (A i)) :
    meanWidth (∑ i ∈ s, A i) = ∑ i ∈ s, meanWidth (A i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← singleton_zero, meanWidth_singleton]
  | cons a s ha ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hne hb
    have hsne : (∑ i ∈ s, A i).Nonempty :=
      Finset.sum_induction _ Set.Nonempty (fun _ _ ↦ Nonempty.add) zero_nonempty hne.2
    have h0 : IsBounded (0 : Set E) := by
      rw [← singleton_zero]
      exact isBounded_singleton
    have hsb : IsBounded (∑ i ∈ s, A i) :=
      Finset.sum_induction _ IsBounded (fun _ _ ↦ IsBounded.add) h0 hb.2
    rw [Finset.sum_cons, Finset.sum_cons, meanWidth_add hne.1 hsne hb.1 hsb, ih hne.2 hb.2]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The mean width is invariant under linear isometric equivalences. -/
theorem meanWidth_image_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (K : Set E) :
    meanWidth (f '' K) = meanWidth K := by
  simp only [meanWidth_def, widthFunction_image_linearIsometryEquiv]
  exact f.symm.integral_comp_uniformSphereMeasure (widthFunction K)

/-- **Invariance under rigid motions.** The mean width of a bounded set is invariant under
affine isometric equivalences `x ↦ f 0 + f.linearIsometryEquiv x`. -/
theorem meanWidth_image_affineIsometryEquiv (f : E ≃ᵃⁱ[ℝ] F) (hK : IsBounded K) :
    meanWidth (f '' K) = meanWidth K := by
  have hf : f '' K = f 0 +ᵥ f.linearIsometryEquiv '' K := by
    rw [← image_vadd, image_image]
    refine image_congr fun x _ ↦ ?_
    simpa [add_comm] using f.map_vadd 0 x
  rw [hf, meanWidth_vadd (f.linearIsometryEquiv.isometry.lipschitzWith.isBounded_image hK),
    meanWidth_image_linearIsometryEquiv]

/-- The mean width of a bounded set is at most its diameter. -/
theorem meanWidth_le_diam (hK : IsBounded K) : meanWidth K ≤ diam K := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [meanWidth_def, diam_nonneg]
  calc meanWidth K ≤ ∫ _u : sphere (0 : E) 1, diam K ∂uniformSphereMeasure E :=
        integral_mono (integrable_widthFunction_uniformSphereMeasure hK) (integrable_const _)
          fun u ↦ by simpa using widthFunction_le_diam_mul_norm hK u
    _ = diam K := by simp

/-- A closed ball of radius `r ≥ 0` in a nontrivial space has mean width `2 r`. -/
theorem meanWidth_closedBall [Nontrivial E] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    meanWidth (closedBall c r) = 2 * r := by
  have h (u : sphere (0 : E) 1) : widthFunction (closedBall c r) u = 2 * r := by
    simp only [widthFunction_def, realSupportFunction_closedBall _ _ hr, inner_neg_right,
      norm_neg, norm_eq_of_mem_sphere]
    ring
  simp [meanWidth_def, h]

end Set
