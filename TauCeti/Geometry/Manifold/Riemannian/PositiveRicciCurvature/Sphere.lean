/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveRicciCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic

/-!
# Positive Ricci curvature of round spheres

For the round `n`-sphere `Sⁿ` of radius `r > 0`, the Ricci tensor is `(n - 1) r⁻² g`. Hence for
every `n ≥ 2` and `r > 0`, `Sⁿ` with the round metric of radius `r` has positive Ricci curvature;
for `n = 0` the tangent spaces are zero, so the positivity condition is vacuous; and for `n = 1`
the round circle does not have positive Ricci curvature, since its Ricci tensor vanishes in
dimension one.

## Main results

* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff`: for `n ≥ 1`, the round
  `n`-sphere of radius `r > 0` has positive Ricci curvature exactly when `2 ≤ n`.
* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius`: the round sphere of radius `r`
  has positive Ricci curvature when `2 ≤ n`.
* `TauCeti.not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_one`: the round circle does
  not have positive Ricci curvature; its Ricci tensor vanishes by
  `CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (Ricci curvature conventions).
-/

public section

open Bundle Metric Module
open Bundle.ContMDiffRiemannianMetric
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {r : ℝ}

/-- The round `n`-sphere of radius `r > 0`, for `n ≥ 1`, has positive Ricci curvature exactly
when `2 ≤ n`. -/
@[simp]
theorem hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff (hr : 0 < r) (hn : 1 ≤ n) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveRicciCurvature ↔ 2 ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hE : Nontrivial E :=
      Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
    let _ : Nontrivial E := hE
    have : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [finrank_euclideanSpace_fin, hn1]
    exact not_hasPositiveRicciCurvature_of_finrank_eq_one (I := 𝓡 n)
      (g := sphereRoundMetricOfRadius (E := E) (n := n) r hr) hdim hpos
  · intro h2
    refine (Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff
      (g := sphereRoundMetricOfRadius (E := E) (n := n) r hr)).mpr ?_
    intro x v hv
    let _ : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundMetricOfRadius (E := E) (n := n) r hr).toRiemannianMetric⟩
    simp only [ricciTensor_def]
    rw [ricciTensor_sphereRoundMetricOfRadius hr x v v]
    have hinner : 0 < (sphereRoundMetricOfRadius (E := E) (n := n) r hr).inner x v v :=
      (sphereRoundMetricOfRadius (E := E) (n := n) r hr).pos x v hv
    have hcoef : 0 < ((n : ℝ) - 1) / r ^ 2 := by
      apply div_pos
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h2
        linarith
      · positivity
    exact mul_pos hcoef hinner

/-- The round `n`-sphere of every radius has positive Ricci curvature when `2 ≤ n`. -/
theorem hasPositiveRicciCurvature_sphereRoundMetricOfRadius (hr : 0 < r) (hn : 2 ≤ n) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveRicciCurvature :=
  (hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff hr (by omega)).2 hn

/-- The round circle of radius `r > 0` does not have positive Ricci curvature. Its Ricci tensor
vanishes identically by `CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one`. -/
theorem not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_one (hr : 0 < r)
    [Fact (finrank ℝ E = 1 + 1)] :
    ¬ (sphereRoundMetricOfRadius (E := E) (n := 1) r hr).HasPositiveRicciCurvature :=
  fun h ↦ by
    have hiff := (hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff (n := 1) hr le_rfl).1 h
    norm_num at hiff

end TauCeti
