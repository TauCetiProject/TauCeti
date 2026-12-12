/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Approximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic

/-!
# Examples: approximating a constant loop of the flat circle by broken geodesics

The free loop space of a compact Riemannian manifold is approximated by closed broken geodesics:
a compact family `K` of free Moore loops is sampled at `n + 1` equally spaced times by `evₙ`, and
the closed broken geodesics `geoⁿ ∘ evₙ` through the samples are homotopic to the loops of `K`
once `n` is large (`TauCeti.Manifold.exists_cyclicDistanceCutBrokenGeodesic_comp_homotopic`).
This file evaluates that approximation on the constant loop `c` of duration `1` at the origin of
the flat circle `𝕋¹ = ℝ / ℤ` (`TauCeti.FlatTorus 1`), which has a radius `r > 0` at which every
tangent ball is a normal domain, since it is compact
(`TauCeti.Examples.FlatCircleLoop.exists_pos_forall_isNormalDomain_ball`).

* Every sample of `c` is the origin, and the broken geodesic through the samples is the constant
  loop of duration `0`, not `c` itself: the durations differ. So `geoⁿ ∘ evₙ` is not the identity
  on `K = {c}`, and the approximation is only up to homotopy
  (`TauCeti.Examples.FlatCircleLoop.sampleBrokenGeodesicLoop_constantLoop`).
* The homotopy of the approximation is the linear interpolation of the durations: it is
  stationary while it straightens the arcs, which are already constant, and then the duration
  decreases linearly from `1` to `0`
  (`TauCeti.Examples.FlatCircleLoop.sampleBrokenGeodesicLoopHomotopy_constantLoop`).
* For `K = {c}` a single sample suffices: the approximation holds with `n = 0`
  (`TauCeti.Examples.FlatCircleLoop.exists_homotopic_constantLoop_one_sample`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped Manifold NNReal

namespace TauCeti.Examples.FlatCircleLoop

open TauCeti.Manifold

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The flat circle has a radius `r > 0` at which the tangent ball at every point is a normal
domain, since it is compact. -/
theorem exists_pos_forall_isNormalDomain_ball :
    ∃ r : ℝ, 0 < r ∧ ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r) :=
  let ⟨r, hr, hW, _⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I := 𝓘(ℝ, ℝ¹)) (M := FlatTorus 1)
  ⟨r, hr, hW⟩

variable {r : ℝ} (hr : ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r))
  (n : ℕ)

/-- **The broken geodesic through the samples of the constant loop** of duration `1` of the flat
circle, for any number `n + 1` of samples, is the constant loop of duration `0`, and so differs
from the constant loop of duration `1`. -/
theorem sampleBrokenGeodesicLoop_constantLoop :
    sampleBrokenGeodesicLoop hr n ⟨(MooreLoopSpace.constOfLength (FlatTorus.mk 0) 1).toFreeLoop,
          constOfLength_toFreeLoop_mem_arcsWithin hr n _ _⟩ =
        MooreFreeLoopSpace.const (FlatTorus.mk 0) ∧
      sampleBrokenGeodesicLoop hr n ⟨(MooreLoopSpace.constOfLength (FlatTorus.mk 0) 1).toFreeLoop,
          constOfLength_toFreeLoop_mem_arcsWithin hr n _ _⟩ ≠
        (MooreLoopSpace.constOfLength (FlatTorus.mk 0) 1).toFreeLoop :=
  ⟨sampleBrokenGeodesicLoop_constOfLength hr n (FlatTorus.mk 0) 1,
    sampleBrokenGeodesicLoop_constOfLength_ne hr n (FlatTorus.mk 0) 1 one_ne_zero⟩

/-- **The homotopy of the approximation at the constant loop** of duration `1` of the flat circle
is the linear interpolation of durations: at time `s` it is the constant loop at the origin of
duration `min 1 (2 (1 - s))`. -/
theorem sampleBrokenGeodesicLoopHomotopy_constantLoop (s : unitInterval) :
    sampleBrokenGeodesicLoopHomotopy hr n
        (s, ⟨(MooreLoopSpace.constOfLength (FlatTorus.mk 0) 1).toFreeLoop,
          constOfLength_toFreeLoop_mem_arcsWithin hr n _ _⟩) =
      (MooreLoopSpace.constOfLength (FlatTorus.mk 0)
        (min 1 (2 * (1 - (s : ℝ)))).toNNReal).toFreeLoop := by
  rw [sampleBrokenGeodesicLoopHomotopy_constOfLength, mul_one]

/-- **A single sample suffices for the constant loop.** For `K = {c}`, with `c` the constant loop
of duration `1` of the flat circle, the conclusion of the compact-family approximation holds with
one sample, `n = 0`, and any cut-off `0 ≤ δ < r`: `ev₀` maps `K` into the distance cut `𝓛⁰`, and
`geo⁰ ∘ ev₀` is homotopic to the inclusion of `K` through loops based at the origin. -/
theorem exists_homotopic_constantLoop_one_sample {δ : Fin 1 → ℝ} (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∀ i, δ i < r) :
    ∃ (e : C(({(MooreLoopSpace.constOfLength (FlatTorus.mk 0) 1).toFreeLoop} :
          Set (MooreFreeLoopSpace (FlatTorus 1))),
        cyclicDistanceCut (X := FlatTorus 1) δ))
      (G : ((cyclicDistanceCutBrokenGeodesic hr hδ).comp e).Homotopy
        (ContinuousMap.subtypeVal _)),
      (∀ γ, (e γ : Fin 1 → FlatTorus 1) =
        (γ : MooreFreeLoopSpace (FlatTorus 1)).toMoorePath.sample 1) ∧
      ∀ p, (G p).basepoint = (p.2 : MooreFreeLoopSpace (FlatTorus 1)).basepoint :=
  exists_cyclicDistanceCutBrokenGeodesic_comp_homotopic_singleton_constOfLength hr 0
    (FlatTorus.mk 0) 1 hδ0 hδ

end TauCeti.Examples.FlatCircleLoop
