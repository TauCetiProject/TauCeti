/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.BlowUp
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Isotopy
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.BlowUp

/-!
# Small geodesic spheres are concordant to round spheres

Let `h` be a smooth metric on an open subset `U` of a real inner product space `V` of dimension
`n + 1 ≥ 3`, star-shaped about the origin, whose value at the origin is the inner product of `V`.
For small `ρ > 0` the metric `h.sphereMetric ρ` that `h` induces on the sphere of radius `ρ`, read
on the unit sphere, is concordant to the round metric of radius `ρ`
(`Bundle.ContMDiffRiemannianMetric.exists_pos_forall_concordant_sphereMetric`): there is a metric
of positive scalar curvature on the cylinder over the unit sphere which is `h.sphereMetric ρ + dt²`
for `t ≤ 0` and the round cylinder of radius `ρ` for `t ≥ 1`. For the metric of a Riemannian
manifold `M` of dimension `n + 1 ≥ 3` in normal coordinates at a point `p`, `h.sphereMetric ρ` is
the metric of the geodesic sphere of radius `ρ` about `p`
(`TauCeti.Manifold.IsNormalDomain.exists_pos_forall_concordant_sphereMetric`).

This is how the Gromov–Lawson construction for surgery on a point ends. Bending the metric near `p`
produces a metric which, far along the bent region, is the product `g_ρ + du²` of the metric `g_ρ`
of a small geodesic sphere with a line. A concordance from `g_ρ` to the round metric of radius `ρ`
continues it into the round cylinder of radius `ρ`, which is the neck along which connected sums
are glued.

The proof magnifies the sphere of radius `t r` to the sphere of radius `r`, for a fixed radius `r`
whose sphere lies in `U`. This is the blow-up of `h` at scale `t`, which is continuous in
`t ∈ [0, 1]` in the chart `C²` topology and at `t = 0` gives the round sphere of radius `r`
(`Bundle.ContMDiffRiemannianMetric.tendsto_sphereMetric_blowUp_chartCk`). The round sphere of
dimension `n ≥ 2` has positive scalar curvature, and positive scalar curvature is an open condition
in the chart `C²` topology on the closed manifold `Sⁿ`. So for `t` small the blow-ups along
`[0, t]` form a path of metrics of positive scalar curvature, an isotopy from the round sphere of
radius `r` to `t⁻²` times the metric of the sphere of radius `t r`. Isotopic metrics are
concordant (`JoinedIn.concordant`), and multiplying by `t²` gives the concordance for `ρ = t r`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.exists_pos_forall_concordant_sphereMetric`: small spheres of a
  metric on a star-shaped domain which is the inner product at the origin are concordant to round
  spheres of the same radius.
* `TauCeti.Manifold.IsNormalDomain.exists_pos_forall_concordant_sphereMetric`: small geodesic
  spheres of a Riemannian manifold of dimension at least `3` are concordant to round spheres of the
  same radius.

## References

* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A.
* J. Rosenberg, S. Stolz, *Metrics of positive scalar curvature and connections with surgery*,
  Surveys on surgery theory, Vol. 2, Ann. of Math. Stud. 149 (2001), 353–386, Section 3.
-/

public section

open Bundle Filter Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.MetricC2

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] {U : Opens V}
  (h : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : U ↦ TangentSpace 𝓘(ℝ, V) x))

/-- **Magnified small spheres are isotopic to the round sphere.** Let `h` be a metric on an open
set `U`, star-shaped about the origin, of a real inner product space of dimension `n + 1 ≥ 3`, and
suppose that `h` is the inner product at the origin. Let `r > 0` be a radius whose sphere lies in
`U`. Then for all small scales `t`, the sphere metric of radius `r` of the blow-up of `h` at scale
`t` is joined to the round metric of radius `r` by a path of metrics of positive scalar curvature,
continuous in the chart `C²` topology. -/
theorem exists_pos_forall_joinedIn_sphereMetric_blowUp (hU : StarConvex ℝ 0 (U : Set V))
    (hU0 : (0 : V) ∈ U) (h0 : ∀ ξ ζ : V, h.inner ⟨0, hU0⟩ ξ ζ = ⟪ξ, ζ⟫) (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) (hrU : ∀ u : sphere (0 : V) 1, r • (u : V) ∈ U) :
    ∃ t₀ > 0, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < t₀ →
      JoinedIn {g | g.HasPositiveScalarCurvature} (sphereRoundMetricOfRadius r hr)
        ((h.blowUp hU t).sphereMetric (n := n) r hr.ne' hrU) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  set P : Icc (0 : ℝ) 1 → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : V) 1 ↦ TangentSpace (𝓡 n) x) :=
    fun t ↦ (h.blowUp hU t).sphereMetric r hr.ne' hrU
  have hP : Continuous P := h.continuous_sphereMetric_blowUp_chartCk (n := n) hU hr.ne' hrU 2
  have hP0 : P 0 = sphereRoundMetricOfRadius r hr := h.sphereMetric_blowUp_zero hU hU0 h0 hr hrU
  -- Positive scalar curvature is open in the chart `C²` topology, and the round sphere has it.
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.1
    ((isOpen_setOf_hasPositiveScalarCurvature_chartC2.preimage hP).mem_nhds (by
      rw [mem_preimage, hP0]
      exact hasPositiveScalarCurvature_sphereRoundMetricOfRadius (E := V) hr hn))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  -- The blow-ups at the scales `s t`, `s ∈ [0, 1]`, form the path.
  refine JoinedIn.ofLine (f := fun s ↦ P (projIcc 0 1 zero_le_one (s * t)))
    (hP.comp (continuous_projIcc.comp (continuous_id.mul continuous_const))).continuousOn
    (by simpa using hP0) (by simp [P]) ?_
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have hst : s * t ≤ t := mul_le_of_le_one_left t.property.1 hs1
  have hmem : s * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs0 t.property.1, hst.trans t.property.2⟩
  refine hδP ?_
  rw [projIcc_of_mem _ hmem, mem_ball, Subtype.dist_eq, Icc.coe_zero, dist_zero_right,
    Real.norm_of_nonneg hmem.1]
  exact hst.trans_lt ht

/-- **Small spheres are concordant to round spheres.** Let `h` be a metric on an open set `U`,
star-shaped about the origin, of a real inner product space of dimension `n + 1 ≥ 3`, and suppose
that `h` is the inner product at the origin. Then for all small `ρ > 0` the metric which `h`
induces on the sphere of radius `ρ`, read on the unit sphere, is concordant to the round metric of
radius `ρ`. -/
theorem exists_pos_forall_concordant_sphereMetric (hU : StarConvex ℝ 0 (U : Set V))
    (hU0 : (0 : V) ∈ U) (h0 : ∀ ξ ζ : V, h.inner ⟨0, hU0⟩ ξ ζ = ⟪ξ, ζ⟫) (hn : 2 ≤ n) :
    ∃ ρ₀ > 0, ∀ ρ (hρ : 0 < ρ), ρ < ρ₀ → ∀ hρU : ∀ u : sphere (0 : V) 1, ρ • (u : V) ∈ U,
      Concordant (h.sphereMetric (n := n) ρ hρ.ne' hρU) (sphereRoundMetricOfRadius ρ hρ) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  -- A sphere of some radius `r > 0` lies in `U`.
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 U.isOpen 0 hU0
  have hr : 0 < ε / 2 := by positivity
  have hrU (u : sphere (0 : V) 1) : (ε / 2) • (u : V) ∈ U := hεU (by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hr.le]
    linarith)
  obtain ⟨t₀, ht₀, hpath⟩ := h.exists_pos_forall_joinedIn_sphereMetric_blowUp hU hU0 h0 hn hr hrU
  refine ⟨min t₀ 1 * (ε / 2), by positivity, fun ρ hρ hρρ₀ hρU ↦ ?_⟩
  -- The sphere of radius `ρ` is the sphere of radius `ε / 2` magnified at the scale `t`.
  set t := ρ / (ε / 2)
  have htr : t * (ε / 2) = ρ := div_mul_cancel₀ ρ hr.ne'
  have htt₀ : t < min t₀ 1 := (div_lt_iff₀ hr).2 hρρ₀
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, htt₀.le.trans (min_le_right _ _)⟩
  have hPt := h.rescale_sphereMetric_blowUp (n := n) hU ⟨t, ht⟩ (by positivity) hr.ne' hrU
    (by simpa only [htr] using hρU)
  have hround : (sphereRoundMetricOfRadius (E := V) (n := n) (ε / 2) hr).rescale
      (fun _ ↦ t ^ 2) contMDiff_const (fun _ ↦ by positivity) =
        sphereRoundMetricOfRadius ρ hρ := by
    ext u ξ ζ
    rw [rescale_inner, sphereRoundMetricOfRadius_inner, sphereRoundMetricOfRadius_inner,
      ← mul_assoc, ← mul_pow, htr]
  -- Multiply the concordance given by the isotopy by `t²`.
  have key := ((hpath ⟨t, ht⟩ (htt₀.trans_le (min_le_left _ _))).concordant.symm).rescale_const
    (c := t ^ 2) (by positivity)
  rw [hPt, hround] at key
  convert key using 2
  exact htr.symm

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold.IsNormalDomain

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {U : Set (TangentSpace I p)} {n : ℕ} [Fact (finrank ℝ (TangentSpace I p) = n + 1)]

/-- **Small geodesic spheres are concordant to round spheres.** Let `U` be a normal domain at a
point `p` of a Riemannian manifold of dimension `n + 1 ≥ 3`. For all small `ρ > 0`, the metric of
the geodesic sphere of radius `ρ` about `p`, read on the unit sphere of `T_p M` through
`u ↦ exp_p (ρ • u)`, is concordant to the round metric of radius `ρ`. -/
theorem exists_pos_forall_concordant_sphereMetric (hU : IsNormalDomain I M p U) (hn : 2 ≤ n) :
    ∃ ρ₀ > 0, ∀ ρ (hρ : 0 < ρ), ρ < ρ₀ →
      ∀ hρU : ∀ u : sphere (0 : TangentSpace I p) 1, ρ • (u : TangentSpace I p) ∈ hU.opens,
        ContMDiffRiemannianMetric.Concordant
          (hU.normalCoordinateMetric.sphereMetric (n := n) ρ hρ.ne' hρU)
          (sphereRoundMetricOfRadius ρ hρ) := by
  refine hU.normalCoordinateMetric.exists_pos_forall_concordant_sphereMetric hU.starConvex_opens
    hU.zero_mem_opens (fun ξ ζ ↦ ?_) hn
  have h := hU.blowUp_normalCoordinateMetric_zero_inner ⟨0, hU.zero_mem_opens⟩ ξ ζ
  rwa [ContMDiffRiemannianMetric.blowUp_zero_inner] at h

end TauCeti.Manifold.IsNormalDomain
