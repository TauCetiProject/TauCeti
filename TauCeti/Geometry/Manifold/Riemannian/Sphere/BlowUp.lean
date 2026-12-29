/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Riemannian.BlowUp
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic

/-!
# Small spheres in a star-shaped domain and their blow-up

Let `h` be a smooth Riemannian metric on an open subset `U` of a real inner product space `V` of
dimension `n + 1`, star-shaped about the origin, for instance the metric of a Riemannian manifold
read in normal coordinates. For `ρ ≠ 0` with the sphere of radius `|ρ|` inside `U`, the metric
`h.sphereMetric ρ` is the metric that `h` induces on that sphere, read on the unit sphere through
`u ↦ ρ • u`. In normal coordinates it is the metric of the geodesic sphere of radius `|ρ|`.

Magnifying the sphere of radius `t r` to the sphere of radius `r` is the blow-up of `h`
(`Bundle.ContMDiffRiemannianMetric.blowUp`): for `t ∈ (0, 1]` the sphere metric of radius `t r` of
`h` is `t²` times the sphere metric of radius `r` of the blow-up of `h` at scale `t`
(`Bundle.ContMDiffRiemannianMetric.rescale_sphereMetric_blowUp`). At scale `0` the blow-up is the
constant metric `h(0)`. If `h(0)` is the inner product of `V`, as for the metric of a Riemannian
manifold in normal coordinates on its tangent space, its sphere metric of radius `r` is the round
metric of radius `r` (`Bundle.ContMDiffRiemannianMetric.sphereMetric_blowUp_zero`). Since the
blow-up is continuous in the scale for every chart `Cᵏ` topology and pulling back along a fixed
immersion is continuous, the magnified small spheres converge to the round sphere of radius `r`
(`Bundle.ContMDiffRiemannianMetric.tendsto_sphereMetric_blowUp_chartCk`): `t⁻²` times the metric
of the sphere of radius `t r` tends to the round metric of radius `r` as `t → 0`, with coordinate
derivatives of every order. This is the rescaled comparison of small distance spheres about a point
with the round sphere, which the Gromov–Lawson surgery construction uses at the end of the bending
region.

## Main definitions

* `TauCeti.sphereSMulOpens`: the map `u ↦ ρ • u` from the unit sphere into `U`.
* `Bundle.ContMDiffRiemannianMetric.sphereMetric`: the metric induced by `h` on the sphere of
  radius `|ρ|`, read on the unit sphere.

## Main results

* `Bundle.ContMDiffRiemannianMetric.sphereMetric_inner`: the sphere metric of radius `ρ` pairs two
  tangent vectors of the unit sphere as `ρ² h(ρ • u)` pairs them in `V`.
* `Bundle.ContMDiffRiemannianMetric.rescale_sphereMetric_blowUp`: for `t > 0`, the sphere metric
  of radius `t r` is `t²` times the sphere metric of radius `r` of the blow-up at scale `t`.
* `Bundle.ContMDiffRiemannianMetric.sphereMetric_blowUp_zero`: if `h(0)` is the inner product,
  the sphere metric of radius `r` of the blow-up at scale `0` is the round metric of radius `r`.
* `Bundle.ContMDiffRiemannianMetric.continuous_sphereMetric_blowUp_chartCk` and
  `Bundle.ContMDiffRiemannianMetric.tendsto_sphereMetric_blowUp_chartCk`: these sphere metrics
  depend continuously on the scale, and tend to the round metric as the scale tends to `0`, in every
  chart `Cᵏ` topology.

## References

* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A.
-/

public section

open Bundle Filter Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] {U : Opens V} {ρ : ℝ}

/-- The map `u ↦ ρ • u` from the unit sphere of `V` into an open set `U` which contains the sphere
of radius `|ρ|`. -/
def sphereSMulOpens (U : Opens V) (ρ : ℝ) (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U) :
    sphere (0 : V) 1 → U :=
  fun u ↦ ⟨ρ • (u : V), hρ u⟩

@[simp]
theorem coe_sphereSMulOpens (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U)
    (u : sphere (0 : V) 1) : (sphereSMulOpens U ρ hρ u : V) = ρ • (u : V) :=
  (rfl)

theorem contMDiff_sphereSMulOpens {m : ℕ∞ω} (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U) :
    ContMDiff (𝓡 n) 𝓘(ℝ, V) m (sphereSMulOpens U ρ hρ) :=
  (ContMDiff.subtypeVal_comp_iff U _).1
    ((contDiff_const_smul ρ).contMDiff.comp contMDiff_coe_sphere)

/-- The differential of `u ↦ ρ • u` is `ρ` times the differential of the inclusion of the unit
sphere. -/
theorem mfderiv_sphereSMulOpens_apply (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U)
    (u : sphere (0 : V) 1) (ξ : TangentSpace (𝓡 n) u) :
    mfderiv (𝓡 n) 𝓘(ℝ, V) (sphereSMulOpens U ρ hρ) u ξ =
      ρ • mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) u ξ := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  -- `mvfderiv` is `mfderiv` read in `V`, and `Subtype.val ∘ sphereSMulOpens U ρ hρ` is `ρ • ·`.
  exact DFunLike.congr_fun (mvfderiv_const_smul_coe_sphere ρ u) ξ

theorem injective_mfderiv_sphereSMulOpens (hρ0 : ρ ≠ 0)
    (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U) (u : sphere (0 : V) 1) :
    Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) (sphereSMulOpens U ρ hρ) u) := by
  intro ξ ζ hξζ
  rw [mfderiv_sphereSMulOpens_apply, mfderiv_sphereSMulOpens_apply] at hξζ
  exact injective_mvfderiv_subtypeVal_sphere u (smul_right_injective V hρ0 hξζ)

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] {U : Opens V} {ρ r : ℝ}
  (h : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : U ↦ TangentSpace 𝓘(ℝ, V) x))

/-- The metric induced by a metric `h` on `U` on the sphere of radius `|ρ|`, read on the unit
sphere through `u ↦ ρ • u`: the pullback of `h` along this map. -/
def sphereMetric (ρ : ℝ) (hρ0 : ρ ≠ 0) (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : V) 1 ↦ TangentSpace (𝓡 n) x) :=
  h.pullback (sphereSMulOpens U ρ hρ) (contMDiff_sphereSMulOpens hρ)
    (injective_mfderiv_sphereSMulOpens hρ0 hρ)

/-- The sphere metric of radius `ρ` is the pullback of `h` along `u ↦ ρ • u`. -/
theorem sphereMetric_def (hρ0 : ρ ≠ 0) (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U) :
    h.sphereMetric (n := n) ρ hρ0 hρ =
      h.pullback (sphereSMulOpens U ρ hρ) (contMDiff_sphereSMulOpens hρ)
        (injective_mfderiv_sphereSMulOpens hρ0 hρ) :=
  (rfl)

/-- The sphere metric of radius `ρ` pairs two tangent vectors of the unit sphere at `u` as
`ρ² h(ρ • u)` pairs their images in `V`. -/
@[simp]
theorem sphereMetric_inner (hρ0 : ρ ≠ 0) (hρ : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U)
    (u : sphere (0 : V) 1) (ξ ζ : TangentSpace (𝓡 n) u) :
    (h.sphereMetric ρ hρ0 hρ).inner u ξ ζ =
      ρ ^ 2 * h.inner (sphereSMulOpens U ρ hρ u)
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) u ξ)
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) u ζ) := by
  have hs (B : V →L[ℝ] V →L[ℝ] ℝ) (a b : V) : B (ρ • a) (ρ • b) = ρ ^ 2 * B a b := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [sphereMetric_def, pullback_inner, mfderiv_sphereSMulOpens_apply,
    mfderiv_sphereSMulOpens_apply]
  -- `hs` is stated in `V`; the metric pairs the tangent space `TangentSpace 𝓘(ℝ, V) _ = V`.
  exact hs _ _ _

/-- **Magnifying a small sphere is blowing up the metric.** For `t ∈ (0, 1]`, the sphere metric of
radius `t r` of `h` is `t²` times the sphere metric of radius `r` of the blow-up of `h` at scale
`t`. -/
theorem rescale_sphereMetric_blowUp (hU : StarConvex ℝ 0 (U : Set V)) (t : Icc (0 : ℝ) 1)
    (ht : 0 < (t : ℝ)) (hr0 : r ≠ 0) (hr : ∀ u : sphere (0 : V) 1, r • (u : V) ∈ U)
    (htr : ∀ u : sphere (0 : V) 1, ((t : ℝ) * r) • (u : V) ∈ U) :
    ((h.blowUp hU t).sphereMetric (n := n) r hr0 hr).rescale (fun _ ↦ (t : ℝ) ^ 2)
        contMDiff_const (fun _ ↦ by positivity) =
      h.sphereMetric ((t : ℝ) * r) (mul_ne_zero ht.ne' hr0) htr := by
  ext u ξ ζ
  have hpt : hU.opensHomothety t (sphereSMulOpens U r hr u) =
      sphereSMulOpens U ((t : ℝ) * r) htr u :=
    Subtype.ext (by simp [smul_smul])
  rw [rescale_inner, sphereMetric_inner, blowUp_inner, hpt, sphereMetric_inner, ← mul_assoc,
    ← mul_pow]
  -- The two sides are the same pairing, read in `V` on the left and in the tangent space
  -- `TangentSpace 𝓘(ℝ, V) _ = V` on the right.
  rfl

/-- **The blow-up limit of small spheres is round.** If `h(0)` is the inner product of `V`, the
sphere metric of radius `r > 0` of the blow-up of `h` at scale `0`, the constant metric `h(0)`, is
the round metric of radius `r`. -/
theorem sphereMetric_blowUp_zero (hU : StarConvex ℝ 0 (U : Set V)) (hU0 : (0 : V) ∈ U)
    (h0 : ∀ ξ ζ : V, h.inner ⟨0, hU0⟩ ξ ζ = ⟪ξ, ζ⟫) (hr : 0 < r)
    (hrU : ∀ u : sphere (0 : V) 1, r • (u : V) ∈ U) :
    (h.blowUp hU 0).sphereMetric (n := n) r hr.ne' hrU = sphereRoundMetricOfRadius r hr := by
  ext u ξ ζ
  rw [sphereMetric_inner, blowUp_zero_inner, sphereRoundMetricOfRadius_inner,
    inner_tangentSpace_sphere]
  exact congrArg (r ^ 2 * ·) (h0 _ _)

/-- The sphere metrics of radius `r` of the blow-ups of `h` depend continuously on the scale, for
every chart `Cᵏ` topology. -/
theorem continuous_sphereMetric_blowUp_chartCk (hU : StarConvex ℝ 0 (U : Set V)) (hr0 : r ≠ 0)
    (hr : ∀ u : sphere (0 : V) 1, r • (u : V) ∈ U) (k : ℕ∞) :
    letI := chartCkTopology (I := 𝓡 n) (M := sphere (0 : V) 1) k
    Continuous fun t : Icc (0 : ℝ) 1 ↦ (h.blowUp hU t).sphereMetric (n := n) r hr0 hr := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  let _ := chartCkTopology (I := 𝓘(ℝ, V)) (M := U) k
  let _ := chartCkTopology (I := 𝓡 n) (M := sphere (0 : V) 1) k
  simp only [sphereMetric_def]
  exact (continuous_pullback_chartCk k (contMDiff_sphereSMulOpens hr)
    (injective_mfderiv_sphereSMulOpens hr0 hr)).comp (h.continuous_blowUp_chartCk hU k)

/-- **The rescaled comparison of small spheres with the round sphere.** If `h(0)` is the inner
product of `V`, the sphere metric of radius `r > 0` of the blow-up of `h` at scale `t`, which is
`t⁻²` times the metric of the sphere of radius `t r` for `t > 0`, tends to the round metric of
radius `r` as `t → 0`, in every chart `Cᵏ` topology. -/
theorem tendsto_sphereMetric_blowUp_chartCk (hU : StarConvex ℝ 0 (U : Set V)) (hU0 : (0 : V) ∈ U)
    (h0 : ∀ ξ ζ : V, h.inner ⟨0, hU0⟩ ξ ζ = ⟪ξ, ζ⟫) (hr : 0 < r)
    (hrU : ∀ u : sphere (0 : V) 1, r • (u : V) ∈ U) (k : ℕ∞) :
    letI := chartCkTopology (I := 𝓡 n) (M := sphere (0 : V) 1) k
    Tendsto (fun t : Icc (0 : ℝ) 1 ↦ (h.blowUp hU t).sphereMetric (n := n) r hr.ne' hrU) (𝓝 0)
      (𝓝 (sphereRoundMetricOfRadius r hr)) := by
  let _ := chartCkTopology (I := 𝓡 n) (M := sphere (0 : V) 1) k
  rw [← h.sphereMetric_blowUp_zero hU hU0 h0 hr hrU]
  exact (h.continuous_sphereMetric_blowUp_chartCk hU hr.ne' hrU k).tendsto 0

end Bundle.ContMDiffRiemannianMetric
