/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse

/-!
# Sets of finite Hausdorff measure in affine coordinates adapted to an almost complex structure

Let `J` be an almost complex structure near a point `p` of a finite-dimensional real normed space,
and let `Z` have finite `d`-dimensional Hausdorff measure near `p`. In the affine coordinates
`x ↦ p + Φ x` of `ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`, in
which `J` is standard at the centre, the preimage of `Z` has finite `d`-dimensional Hausdorff
measure near the centre as well, since `Φ` is bi-Lipschitz. This is the reduction used to find
`J`-holomorphic discs through `p` that meet a set of finite area in a controlled way.

## Main results

* `ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top`: the affine
  coordinates, with the structure read in them and the finiteness of the measure of the preimage.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

/-- **Adapted affine coordinates at a point, with a set of finite Hausdorff measure.** Let
`J : E → (E →L[ℝ] E)`, on a finite-dimensional real normed space `E`, be `C^m` at `p`, with
`J(x)² = -1` near `p`, and let `Z ⊆ E` have finite `d`-dimensional Hausdorff measure, `d ≥ 0`, in
the ball of radius `r > 0` about `p`. As in
`ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`, there are a
real-linear isomorphism `Φ : ℂⁿ → E` and the endomorphism field `J'` on `ℂⁿ` read from `J` through
the affine chart `x ↦ p + Φ x`, `Φ (J'(x) v) = J(p + Φ x) (Φ v)`. The field `J'` is `C^m` at `0`,
with `J'(0) v = i v`, and squares to `-1` near `0`. The chart carries solutions of the
Cauchy–Riemann equation for `J'`, read with `fderiv`, to solutions for `J`. Moreover it maps some
ball about `0` into the ball about `p`, and the preimage of `Z` has finite `d`-dimensional Hausdorff
measure in it. -/
theorem ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {J : E → E →L[ℝ] E} {p : E} {m : WithTop ℕ∞}
    (hJ : ContDiffAt ℝ m J p) (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r d : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (hZ : μH[d] (Z ∩ ball p r) ≠ ⊤) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E)
      (J' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)),
      (∀ x v, Φ (J' x v) = J (p + Φ x) (Φ v)) ∧ ContDiffAt ℝ m J' 0 ∧ (∀ v, J' 0 v = I • v) ∧
      (∀ᶠ x in 𝓝 0, ∀ v, J' x (J' x v) = -v) ∧
      (∀ (u : ℂ → EuclideanSpace ℂ (Fin n)) (z : ℂ),
        fderiv ℝ (fun w ↦ p + Φ (u w)) z = (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L
          fderiv ℝ u z ∧
        (fderiv ℝ u z 1 + J' (u z) (fderiv ℝ u z I) = 0 →
          fderiv ℝ (fun w ↦ p + Φ (u w)) z 1 +
            J (p + Φ (u z)) (fderiv ℝ (fun w ↦ p + Φ (u w)) z I) = 0)) ∧
      ∃ r' > 0, MapsTo (fun x ↦ p + Φ x) (ball 0 r') (ball p r) ∧
        μH[d] ((fun x ↦ p + Φ x) ⁻¹' Z ∩ ball 0 r') ≠ ⊤ := by
  obtain ⟨n, Φ, J', hΦJ, hJ', hJ'0, htr⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg hJJ.self_of_nhds
  refine ⟨n, Φ, J', hΦJ, hJ', hJ'0, ?_, htr,
    Φ.exists_pos_mapsTo_ball_and_hausdorffMeasure_preimage_inter_ne_top hr hd hZ⟩
  have hA : Tendsto (fun x ↦ p + Φ x) (𝓝 0) (𝓝 p) := by
    have h : Continuous fun x ↦ p + Φ x := by fun_prop
    exact h.tendsto' 0 p (by simp)
  filter_upwards [hA.eventually hJJ] with x hx v
  exact Φ.injective (by rw [hΦJ, hΦJ, hx, map_neg])
