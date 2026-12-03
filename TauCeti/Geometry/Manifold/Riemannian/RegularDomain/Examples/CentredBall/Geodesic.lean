/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.CentredBall.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic.Basic

/-!
# Geodesics of a closed ball are chords

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, `c ∈ E` and
`R > 0`, and let `D(c, R) = {x | ‖x - c‖² ≤ R²}` be the closed ball with the metric pulled back
along its inclusion `j : D(c, R) → E` (`TauCeti.closedBallSublevelRiemannianBundle`). The geodesics
of `E` are the affine lines, so the geodesics of `D(c, R)` are the chords:

* `TauCeti.isGeodesicCurveOnFrom_closedBallSublevel_iff`: on a preconnected parameter set `s`
  containing `0`, a curve `γ` in `D(c, R)` is a geodesic with initial data `(p, v)` exactly when
  `j (γ t) = p + t • dj v` for `t ∈ s`;
* `TauCeti.not_isGeodesicCurveOnFrom_Ico_closedBallSublevel_of_inner_eq_zero`: from a point `p`
  of the boundary sphere with a nonzero tangent velocity `v`, `⟪p - c, dj v⟫ = 0`, there is no
  geodesic of `D(c, R)` on any `[0, ε)`, since `‖p + t • dj v - c‖² = R² + t² ‖dj v‖² > R²` for
  `t ≠ 0`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.2.1.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (c : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)

/-- **The geodesics of a closed ball are its chords.** On a preconnected parameter set `s` with
unique derivatives containing `0`, a curve `γ` in the closed ball `D(c, R)`, with the flat metric
pulled back along the inclusion `j`, is a geodesic with initial data `(p, v)` exactly when
`j (γ t) = p + t • dj v` for every `t ∈ s`. -/
theorem isGeodesicCurveOnFrom_closedBallSublevel_iff
    {γ : ℝ → {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hs' : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) {p : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}}
    {v : letI := closedBallSublevelChartedSpace c hR hn; TangentSpace (𝓡∂ (n + 1)) p} :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v ↔
      EqOn (fun t ↦ (γ t : E))
        (fun t ↦ (p : E) + t • NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) p v)) s :=
  (isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff (contMDiff_norm_sub_sq c)
    (isRegularValue_norm_sub_sq c (pow_ne_zero 2 hR.ne')) hn).symm.trans
      (Manifold.isGeodesicCurveOnFrom_iff_eqOn_add_smul hs hs' h0)

/-- **Tangent chords leave a closed ball.** From a point `p` of the boundary sphere `‖p - c‖ = R`
of the closed ball `D(c, R)`, with the flat metric pulled back along the inclusion `j`, and a
velocity `v` with `dj v ≠ 0` tangent to the sphere, `⟪p - c, dj v⟫ = 0`, there is no geodesic of
`D(c, R)` with initial data `(p, v)` on `[0, ε)`, for any `ε`. -/
theorem not_isGeodesicCurveOnFrom_Ico_closedBallSublevel_of_inner_eq_zero
    {p : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}} (hp : ‖(p : E) - c‖ = R)
    {v : letI := closedBallSublevelChartedSpace c hR hn; TangentSpace (𝓡∂ (n + 1)) p}
    (hv : letI := closedBallSublevelChartedSpace c hR hn
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) p v) ≠ 0)
    (hpv : letI := closedBallSublevelChartedSpace c hR hn
      ⟪(p : E) - c, NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) p v)⟫ = 0)
    (γ : ℝ → {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) (ε : ℝ) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    ¬ Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ico 0 ε) p v := by
  let := closedBallSublevelChartedSpace c hR hn
  have := isManifold_closedBallSublevel c hR hn
  let := closedBallSublevelRiemannianBundle c hR hn
  set w := NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
    (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) p v)
  intro h
  have hε : 0 < ε := h.zero_mem.2
  have hchord := (isGeodesicCurveOnFrom_closedBallSublevel_iff c hR hn (uniqueDiffOn_Ico _ _)
    isPreconnected_Ico h.zero_mem).1 h
  -- At `t = ε / 2` the chord is at squared distance `R² + t² ‖w‖² > R²` from `c`.
  have ht : ε / 2 ∈ Ico 0 ε := ⟨by positivity, by linarith⟩
  have hmem : ‖((γ (ε / 2) : E)) - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := (γ (ε / 2)).property
  have hγt : ((γ (ε / 2) : E)) = (p : E) + (ε / 2) • w := hchord ht
  have hdist (t : ℝ) : ‖(p : E) + t • w - c‖ ^ 2 = R ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
    rw [add_sub_right_comm, norm_add_sq_real, inner_smul_right, hpv, norm_smul, hp,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hv
  rw [hγt, hdist] at hmem
  nlinarith [mul_pos (half_pos hε) hw]

end TauCeti
