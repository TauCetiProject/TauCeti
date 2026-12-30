/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ExitTime.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic.Basic

/-!
# The exit time of a regular sublevel

Let `(N, g)` be a Hausdorff boundaryless Riemannian manifold and `D = {f ≤ a}` the sublevel at a
regular value `a` of a smooth `f : N → ℝ`, a Riemannian manifold with boundary for the pulled-back
metric. Its exit time `TauCeti.Manifold.exitTime` is defined intrinsically, with the geodesics of
`D` itself. This file computes it through the geodesic flow of `N`:

* `TauCeti.exitTime_scalarRegularSublevel_eq_iSup`: **the realisation formula**, with its pointwise
  form `TauCeti.exists_isGeodesicCurveOnFrom_scalarRegularSublevel_Icc_iff`. For `p ∈ D` and
  `v ∈ T_p D`, `τ(p, v)` is the supremum of the `T` such that `[0, T]` lies in the maximal interval
  of the geodesic of `N` with initial data `(j p, dj v)` and that geodesic maps `[0, T]` into `D`,
  where `j : D → N` is the inclusion. So `τ` is the time at which the ambient geodesic leaves `D`,
  or reaches the end of its maximal interval.
* `TauCeti.exitTime_scalarRegularSublevel_pos_of_lt` and
  `TauCeti.exitTime_scalarRegularSublevel_pos_of_isOutwardPointing_neg`: the exit time is positive
  at interior points `{f < a}` and for inward vectors at boundary points. Outward vectors have exit
  time `0` by `TauCeti.Manifold.exitTime_eq_zero_of_isOutwardPointing`, on any manifold modelled on
  the half-space.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Section 3.1.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {f : N → ℝ} {a : ℝ}

variable (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1)

/-- A geodesic of the regular sublevel `D = {f ≤ a}` on `[0, T]`, `T > 0`, with initial data
`(p, v)` exists exactly when `[0, T]` lies in the maximal interval of the geodesic of `N` with
initial data `(j p, dj v)` and that geodesic maps `[0, T]` into `D`, where `j : D → N` is the
inclusion. This is the pointwise form of the realisation formula
`TauCeti.exitTime_scalarRegularSublevel_eq_iSup`. -/
theorem exists_isGeodesicCurveOnFrom_scalarRegularSublevel_Icc_iff {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p} {T : ℝ} (hT : 0 < T) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    (∃ γ : ℝ → {x | f x ≤ a}, Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Icc 0 T) p v) ↔
      Icc 0 T ⊆ Manifold.geodesicInterval I N p
          (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v) ∧
        MapsTo (Manifold.maximalGeodesic I N p
          (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v))
          (Icc 0 T) {x | f x ≤ a} := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  set w := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v
  constructor
  · -- The image in `N` of a geodesic of `D` is a piece of the maximal geodesic of `N`.
    rintro ⟨γ, hγ⟩
    have hc := (isGeodesicCurveOnFrom_subtypeVal_comp_scalarRegularSublevel_iff hf hreg hn).2 hγ
    refine ⟨hc.subset_geodesicInterval_of_isPreconnected isPreconnected_Icc, fun t ht ↦ ?_⟩
    rw [mem_ofPred_eq, hc.eqOn_maximalGeodesic_of_isPreconnected isPreconnected_Icc ht]
    exact (γ t).property
  · -- Conversely the maximal geodesic of `N`, restricted to `[0, T]`, stays in `D`.
    rintro ⟨hsub, hmaps⟩
    obtain ⟨γ, -, hγ⟩ := exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo hf hreg hn
      ((Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N) p w).mono
        (uniqueDiffOn_Icc hT) hsub ⟨le_rfl, hT.le⟩) hmaps
    exact ⟨γ, hγ⟩

/-- **The realisation formula for the exit time.** On the regular sublevel `D = {f ≤ a}` of a
Hausdorff boundaryless Riemannian manifold `N`, with the pulled-back metric, the exit time of
`(p, v)` is the supremum of the `T` such that `[0, T]` lies in the maximal interval of the geodesic
of `N` with initial data `(j p, dj v)` and that geodesic maps `[0, T]` into `D`, where `j : D → N`
is the inclusion. In particular `τ` is computed from the geodesic flow of `N`: it is the time at
which the ambient geodesic leaves `D`, or reaches the end of its maximal interval. -/
theorem exitTime_scalarRegularSublevel_eq_iSup {p : {x | f x ≤ a}}
    (v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    Manifold.exitTime (𝓡∂ (n + 1))
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p v) =
      ⨆ (T : ℝ) (_ : Icc 0 T ⊆ Manifold.geodesicInterval I N p
          (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v) ∧
        MapsTo (Manifold.maximalGeodesic I N p
          (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) p v))
          (Icc 0 T) {x | f x ≤ a}), ENNReal.ofReal T := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  -- The two suprema run over the same `T > 0`, and `T ≤ 0` contributes `0` to either.
  rw [Manifold.exitTime_def]
  refine le_antisymm (iSup₂_le fun T hT ↦ ?_) (iSup₂_le fun T hT ↦ ?_) <;>
    rcases le_or_gt T 0 with hT0 | hT0
  · simp [ENNReal.ofReal_of_nonpos hT0]
  · exact le_iSup₂_of_le T
      ((exists_isGeodesicCurveOnFrom_scalarRegularSublevel_Icc_iff hf hreg hn hT0).1 hT) le_rfl
  · simp [ENNReal.ofReal_of_nonpos hT0]
  · exact le_iSup₂_of_le T
      ((exists_isGeodesicCurveOnFrom_scalarRegularSublevel_Icc_iff hf hreg hn hT0).2 hT) le_rfl

/-- **Geodesics from interior points do not exit at once.** At a point `p` of the interior
`{f < a}` of the regular sublevel `D = {f ≤ a}`, with the pulled-back metric, every tangent vector
has positive exit time. -/
theorem exitTime_scalarRegularSublevel_pos_of_lt {p : {x | f x ≤ a}} (hp : f p < a)
    (v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    0 < Manifold.exitTime (𝓡∂ (n + 1)) (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p v) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  obtain ⟨ε, hε, γ, hγ⟩ := exists_isGeodesicCurveOnFrom_Ioo_scalarRegularSublevel hf hreg hn hp v
  refine Manifold.exitTime_pos_iff.2 ⟨ε / 2, by positivity, γ,
    hγ.mono (uniqueDiffOn_Icc (by positivity)) (fun t ht ↦ ⟨?_, ?_⟩) ⟨le_rfl, by positivity⟩⟩ <;>
    linarith [ht.1, ht.2]

/-- **Inward geodesics do not exit at once.** At a point `p` of the boundary `f⁻¹(a)` of the
regular sublevel `D = {f ≤ a}`, with the pulled-back metric, an inward tangent vector `v` (that
is, `-v` points outward) has positive exit time. -/
theorem exitTime_scalarRegularSublevel_pos_of_isOutwardPointing_neg {p : {x | f x ≤ a}}
    {v : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace (𝓡∂ (n + 1)) p}
    (hv : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      IsOutwardPointing p (-v)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    0 < Manifold.exitTime (𝓡∂ (n + 1)) (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) p v) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  obtain ⟨ε, hε, γ, hγ⟩ :=
    exists_isGeodesicCurveOnFrom_Ico_scalarRegularSublevel_of_isOutwardPointing_neg hf hreg hn hv
  refine Manifold.exitTime_pos_iff.2 ⟨ε / 2, by positivity, γ,
    hγ.mono (uniqueDiffOn_Icc (by positivity)) (fun t ht ↦ ⟨ht.1, ?_⟩) ⟨le_rfl, by positivity⟩⟩
  linarith [ht.2]

end TauCeti
