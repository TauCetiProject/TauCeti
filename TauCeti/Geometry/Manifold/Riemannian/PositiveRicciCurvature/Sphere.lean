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

* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff`: the round `n`-sphere of
  radius `r > 0` has positive Ricci curvature exactly when `n ≠ 1`.
* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius`: the round sphere of radius `r`
  has positive Ricci curvature when `2 ≤ n`.
* `TauCeti.not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_of_eq_one`: the round circle
  does not have positive Ricci curvature.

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

/-- The round `n`-sphere of radius `r > 0` has positive Ricci curvature exactly when `n ≠ 1`. -/
@[simp]
theorem hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff (hr : 0 < r) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveRicciCurvature ↔ n ≠ 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [show ((1 : ℕ) ≠ 1) ↔ False by simp]
    refine ⟨fun hpos ↦ ?_, False.elim⟩
    have hE : Nontrivial E :=
      Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 1 + 1)
    let _ : Nontrivial E := hE
    have : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      rw [finrank_euclideanSpace_fin]
    exact not_hasPositiveRicciCurvature_of_finrank_eq_one (I := 𝓡 1)
      (g := sphereRoundMetricOfRadius (E := E) (n := 1) r hr) hdim hpos
  · refine ⟨fun _ ↦ hn1, fun _ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hasPositiveRicciCurvature_of_finrank_eq_zero (I := 𝓡 0)
        (g := sphereRoundMetricOfRadius (E := E) (n := 0) r hr) (by simp)
    have h2 : 2 ≤ n := by omega
    refine (Bundle.ContMDiffRiemannianMetric.hasPositiveRicciCurvature_iff
      (g := sphereRoundMetricOfRadius (E := E) (n := n) r hr)).mpr ?_
    intro x v hv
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
  (hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff hr).2 (by omega)

/-- The round circle of radius `r > 0` does not have positive Ricci curvature. -/
theorem not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_of_eq_one (hr : 0 < r)
    (hn : n = 1) :
    ¬ (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveRicciCurvature := by
  subst hn
  rw [hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff]
  simp

end TauCeti
