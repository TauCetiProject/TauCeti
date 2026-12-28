/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveRicciCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Positive Ricci curvature of round spheres

For the round `n`-sphere `Sⁿ` of radius `r > 0`, the Ricci tensor is `(n - 1) r⁻² g`. Hence for
every `n ≥ 2` and `r > 0`, `Sⁿ` with the round metric of radius `r` has positive Ricci curvature;
for `n = 0` the tangent spaces are zero, so the positivity condition is vacuous; and for `n = 1`
the round circle has Ricci curvature zero and is a negative control. On a unit tangent vector of
the unit two-sphere, the Ricci curvature is `1`, and for every `n ≥ 1` and tangent vector of
unit length for the round metric it is `(n - 1) / r²`.

These results supply the round-sphere checks of StringOrientation S6.1. The Witten genus and
Stolz's conjecture in that section are not yet available, since they await the modular Witten
genus of S4.2.

## Main results

* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff`: for `n ≥ 1`, the round
  `n`-sphere of radius `r > 0` has positive Ricci curvature exactly when `2 ≤ n`.
* `TauCeti.hasPositiveRicciCurvature_sphereRoundMetricOfRadius`: the round sphere of radius `r`
  has positive Ricci curvature when `2 ≤ n`.
* `TauCeti.not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_one`: the round circle has
  Ricci curvature zero, hence does not have positive Ricci curvature.
* `TauCeti.ricciTensor_sphereRoundMetricOfRadius_unit`: on a unit tangent vector, the Ricci
  curvature of the round `n`-sphere of radius `r` is `(n - 1) / r²`.
* `TauCeti.ricciTensor_sphereRoundMetricOfRadius_two_one`: on the unit two-sphere, the Ricci
  curvature of a unit tangent vector is `1`.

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

/-- On a tangent vector of unit metric length, the Ricci curvature of the round `n`-sphere of
radius `r > 0` is `(n - 1) / r²`. -/
theorem ricciTensor_sphereRoundMetricOfRadius_unit (hr : 0 < r)
    (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p)
    (hv : (sphereRoundMetricOfRadius (E := E) (n := n) r hr).inner p v v = 1) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
      ⟨(sphereRoundMetricOfRadius (E := E) (n := n) r hr).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).ricciTensor p v v) =
    ((n : ℝ) - 1) / r ^ 2 := by
  let _ : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(sphereRoundMetricOfRadius (E := E) (n := n) r hr).toRiemannianMetric⟩
  rw [ricciTensor_sphereRoundMetricOfRadius hr p v v, hv, mul_one]

/-- The round `n`-sphere of radius `r > 0`, for `n ≥ 1`, has positive Ricci curvature exactly
when `2 ≤ n`. -/
theorem hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff (hr : 0 < r) (hn : 1 ≤ n) :
    (sphereRoundMetricOfRadius (E := E) (n := n) r hr).HasPositiveRicciCurvature ↔ 2 ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hE : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
    let _ : Nontrivial E := hE
    obtain ⟨p⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hnt : Nontrivial (TangentSpace (𝓡 n) p) := by
      exact Module.nontrivial_of_finrank_pos (R := ℝ) (by
        rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, hn1]
        norm_num)
    let _ : Nontrivial (TangentSpace (𝓡 n) p) := hnt
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 n) p)
    have hpos' := (hasPositiveRicciCurvature_iff
      (g := sphereRoundMetricOfRadius (E := E) (n := n) r hr)).mp hpos
    have hric := hpos' p v hv
    simp only [ricciTensor_def] at hric
    rw [ricciTensor_sphereRoundMetricOfRadius hr p v v] at hric
    have hpos_inner := (sphereRoundMetricOfRadius (E := E) (n := n) r hr).pos p v hv
    have hcoef_nonpos : ((n : ℝ) - 1) / r ^ 2 ≤ 0 := by
      rw [hn1]
      norm_num
    have hprod : ((n : ℝ) - 1) / r ^ 2 *
        (sphereRoundMetricOfRadius (E := E) (n := n) r hr).inner p v v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos hpos_inner.le
    linarith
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

/-- The round circle of radius `r > 0` has Ricci curvature zero, hence does not have positive
Ricci curvature. It is the negative control for positive Ricci curvature. -/
theorem not_hasPositiveRicciCurvature_sphereRoundMetricOfRadius_one (hr : 0 < r)
    [Fact (finrank ℝ E = 1 + 1)] :
    ¬ (sphereRoundMetricOfRadius (E := E) (n := 1) r hr).HasPositiveRicciCurvature :=
  fun h ↦ by
    have hiff := (hasPositiveRicciCurvature_sphereRoundMetricOfRadius_iff (n := 1) hr le_rfl).1 h
    norm_num at hiff

/-- On the unit two-sphere, a unit tangent vector has Ricci curvature `1`. -/
theorem ricciTensor_sphereRoundMetricOfRadius_two_one
    [Fact (finrank ℝ E = 2 + 1)] (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 2) p) (hv : ‖v‖ = 1) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 2) x) :=
      ⟨(sphereRoundMetricOfRadius (E := E) (n := 2) (1 : ℝ) one_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (sphere (0 : E) 1)).ricciTensor p v v) =
    1 := by
  have hv' : (sphereRoundMetricOfRadius (E := E) (n := 2) (1 : ℝ) one_pos).inner p v v = 1 := by
    rw [sphereRoundMetricOfRadius_inner]
    have hinner : inner ℝ v v = 1 := by
      rw [real_inner_self_eq_norm_sq v, hv]
      norm_num
    rw [hinner]
    norm_num
  have h := ricciTensor_sphereRoundMetricOfRadius_unit (E := E) (n := 2) (r := 1) one_pos p v hv'
  norm_num at h ⊢
  exact h

end TauCeti
