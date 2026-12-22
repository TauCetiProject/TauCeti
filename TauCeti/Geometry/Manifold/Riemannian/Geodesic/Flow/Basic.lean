/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import TauCeti.Geometry.Manifold.IntegralCurve.SmoothFlow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

/-!
# The smooth geodesic flow

For a boundaryless model the geodesic spray of a smooth finite-dimensional Riemannian manifold
has a local family of integral curves through states near `z`. The family is jointly smooth
at the central pair `(z, 0)`.
Projecting to the manifold gives a geodesic for each nearby initial state on a common open time
neighbourhood.

On a `C²` manifold with a `C¹` metric, even with boundary, the geodesic flow has domain the
pairs `(z, t)` of a tangent vector `z ∈ T_x M` and a time `t` in its geodesic interval.
For a boundaryless Hausdorff manifold with a `C³` atlas and a `C²` metric, this domain is open
and both the flow and its base projection are jointly C¹ in the initial state and time.

## Main results

* `TauCeti.Manifold.exists_contMDiffAt_localGeodesicFlow`: the family of local spray trajectories
  is jointly smooth at `(z, 0)`. Its projections have the prescribed geodesic initial data.
* `TauCeti.Manifold.maximalIntegralCurveFlowDomain_geodesicSpray`: the domain of the
  geodesic flow consists of the pairs `(z, t)` with `t` in the maximal geodesic interval of `z`.
* `TauCeti.Manifold.isOpen_setOfPred_mem_geodesicInterval`: this domain is open in `TM × ℝ`.
* `TauCeti.Manifold.contMDiffOn_maximalIntegralCurve_geodesicSpray`: the maximal geodesic flow is
  smooth on its domain.
* `TauCeti.Manifold.contMDiffOn_maximalIntegralCurve_geodesicSpray_of_le` and
  `TauCeti.Manifold.contMDiffOn_maximalGeodesic_of_le`: a C^(n+2) atlas and a C^(n+1) metric
  give joint Cⁿ dependence for any positive finite order or smooth order.
* `TauCeti.Manifold.contMDiffOn_one_maximalIntegralCurve_geodesicSpray` and
  `TauCeti.Manifold.contMDiffOn_one_maximalGeodesic`: joint C¹ dependence already holds
  with a C³ atlas and C² metric.
* `TauCeti.Manifold.contMDiffOn_maximalGeodesic`: maximal geodesics depend smoothly on their
  initial data and on time.
* `TauCeti.Manifold.continuousAt_maximalGeodesic_comp`: maximal geodesics depend continuously on
  a parameter on which the initial state and the time depend continuously.
* `TauCeti.Manifold.contMDiffAt_maximalGeodesic_comp`: a curve of initial states gives a
  jointly Cⁿ geodesic variation at each point of the central maximal interval.
* `TangentBundle.exists_contMDiffOn_maximalGeodesic_of_isCompact`: nearby initial states
  share a smooth flow domain around any compact subset of a maximal geodesic interval.
* `TauCeti.Manifold.exists_contMDiffOn_maximalGeodesic_comp_of_isCompact`: a curve of initial
  states gives a geodesic variation on a common domain around a compact time subset.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 3, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Chapter 5.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The smooth local geodesic flow.**  Near every initial state `z : TM`, the integral curves
of the geodesic spray exist on a common open time neighbourhood and depend smoothly on the initial
state and time at `(z, 0)`.  Their base projections are geodesics with the position and velocity
encoded by each nearby initial state.
-/
theorem exists_contMDiffAt_localGeodesicFlow (z : TangentBundle I M) :
    ∃ U ∈ nhds z, ∃ s ∈ nhds (0 : ℝ), IsOpen s ∧
      ∃ Φ : TangentBundle I M → ℝ → TangentBundle I M,
        CMDiffAt ∞ (fun p : TangentBundle I M × ℝ ↦ Φ p.1 p.2) (z, 0) ∧
          ∀ w ∈ U, Φ w 0 = w ∧
            IsMIntegralCurveOn (Φ w) (geodesicSpray I M) s ∧
            (∀ t ∈ s, ∀ u, Φ w (t + u) = Φ (Φ w t) u) ∧
            IsGeodesicCurveOnFrom I (fun t ↦ (Φ w t).proj) s w.proj w.snd := by
  obtain ⟨U, hU, s, hs, hsopen, Φ, hΦsmooth, hΦ⟩ :=
    exists_contMDiffAt_localFlow (I := I.tangent) (V := univ)
      (v := geodesicSpray I M) z contMDiff_infty_geodesicSpray.contMDiffOn univ_mem
      BoundarylessManifold.isInteriorPoint
  refine ⟨U, hU, s, hs, hsopen, Φ, hΦsmooth, ?_⟩
  intro w hw
  obtain ⟨hΦ0, hΦcurve, hΦadd⟩ := hΦ w hw
  refine ⟨hΦ0, hΦcurve, hΦadd, ?_⟩
  exact hΦcurve.isGeodesicCurveOnFrom_proj hsopen.uniqueDiffOn (mem_of_mem_nhds hs) hΦ0

/-! ### The maximal geodesic flow -/

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The domain of the maximal flow of the geodesic spray consists of the pairs `(z, t)` for which
`t` lies in the maximal geodesic interval of the initial data encoded by `z`. -/
theorem maximalIntegralCurveFlowDomain_geodesicSpray :
    maximalIntegralCurveFlowDomain (geodesicSpray I M) =
      {q : TangentBundle I M × ℝ | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} := by
  ext ⟨z, t⟩
  rw [mem_maximalIntegralCurveFlowDomain]
  simp only [Set.mem_ofPred_eq]
  rw [← maximalIntegralCurveInterval_geodesicSpray]

variable [I.Boundaryless] [T2Space M]

section

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ∞} {m k : ℕ∞ω} [IsManifold I m M]
  [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]

/-- Joint Cⁿ dependence of the spray flow for a C^(n+1) metric on a C^(n+2) manifold. -/
theorem contMDiffOn_maximalIntegralCurve_geodesicSpray_of_le
    (hn : 1 ≤ n) (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent n
      (fun q : TangentBundle I M × ℝ ↦ maximalIntegralCurve (geodesicSpray I M) q.1 q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} := by
  let _ : IsManifold I (n + (1 : ℕ∞ω)) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + (1 : ℕ∞ω) ≤ n + 2).trans hm)
  let _ : IsManifold I (n : ℕ∞ω) M := IsManifold.of_le (n := m) (le_self_add.trans hm)
  let _ : ContMDiffVectorBundle (n : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [← maximalIntegralCurveFlowDomain_geodesicSpray]
  exact contMDiffOn_maximalIntegralCurve hn (contMDiff_geodesicSpray hm hk)

/-- Projecting the spray flow gives Cⁿ dependence on the initial state and time. -/
theorem contMDiffOn_maximalGeodesic_of_le
    (hn : 1 ≤ n) (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I n
      (fun q : TangentBundle I M × ℝ ↦ maximalGeodesic I M q.1.proj q.1.snd q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} := by
  let _ : IsManifold I (n + (1 : ℕ∞ω)) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + (1 : ℕ∞ω) ≤ n + 2).trans hm)
  exact ((Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (n := n)).comp_contMDiffOn
    (contMDiffOn_maximalIntegralCurve_geodesicSpray_of_le hn hm hk)).congr
    fun _ _ ↦ maximalGeodesic_def _ _ _

end

section

variable [IsManifold I 3 M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- **The domain of the geodesic flow is open**: the pairs `(z, t)` of a tangent vector and a
time of its maximal geodesic interval form an open subset of `TM × ℝ`. -/
theorem isOpen_setOfPred_mem_geodesicInterval :
    IsOpen {q : TangentBundle I M × ℝ | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} := by
  rw [← maximalIntegralCurveFlowDomain_geodesicSpray]
  exact isOpen_maximalIntegralCurveFlowDomain contMDiff_one_geodesicSpray

/-- **First-order dependence of the geodesic flow.** A C³ atlas and C² metric give a C¹
geodesic spray, hence joint C¹ regularity in the initial state and time. -/
theorem contMDiffOn_one_maximalIntegralCurve_geodesicSpray :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent 1
      (fun q : TangentBundle I M × ℝ ↦ maximalIntegralCurve (geodesicSpray I M) q.1 q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} :=
  contMDiffOn_maximalIntegralCurve_geodesicSpray_of_le
    (n := 1) (m := 3) (k := 2) le_rfl (by norm_num) (by norm_num)

/-- Projecting the geodesic flow gives joint C¹ dependence of the maximal geodesic on the
initial state and time. -/
theorem contMDiffOn_one_maximalGeodesic :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I 1
      (fun q : TangentBundle I M × ℝ ↦ maximalGeodesic I M q.1.proj q.1.snd q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} :=
  contMDiffOn_maximalGeodesic_of_le
    (n := 1) (m := 3) (k := 2) le_rfl (by norm_num) (by norm_num)

/-- **Continuous dependence of maximal geodesics on a parameter.**  Let an initial state `Z` and a
time `τ` depend on a parameter, continuously at `q`, with `τ q` in the maximal geodesic interval of
`Z q`. Then the point reached at time `τ` by the maximal geodesic with initial state `Z` is
continuous at `q`. -/
theorem continuousAt_maximalGeodesic_comp {P : Type*} [TopologicalSpace P]
    {Z : P → TangentBundle I M} {τ : P → ℝ} {q : P} (hZ : ContinuousAt Z q)
    (hτ : ContinuousAt τ q) (h : τ q ∈ geodesicInterval I M (Z q).proj (Z q).snd) :
    ContinuousAt (fun q' ↦ maximalGeodesic I M (Z q').proj (Z q').snd (τ q')) q :=
  (contMDiffOn_one_maximalGeodesic.continuousOn.continuousAt
    (isOpen_setOfPred_mem_geodesicInterval.mem_nhds (x := (Z q, τ q)) h)).comp
    (f := fun q' ↦ (Z q', τ q')) (hZ.prodMk hτ)

end

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The maximal geodesic flow is smooth.**  The maximal integral curves of the geodesic spray
depend smoothly, jointly in the initial tangent vector and in time, on the domain of the
geodesic flow. -/
theorem contMDiffOn_maximalIntegralCurve_geodesicSpray :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : TangentBundle I M × ℝ ↦ maximalIntegralCurve (geodesicSpray I M) q.1 q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} :=
  contMDiffOn_maximalIntegralCurve_geodesicSpray_of_le
    (n := ⊤) (m := ∞) (k := ∞) (by simp) (by simp) (by simp)

/-- **Smooth dependence of maximal geodesics on initial data.**  The maximal geodesic with initial
point `z.proj` and initial velocity `z.2`, evaluated at time `t`, is a smooth function of
`(z, t)` on the domain of the geodesic flow. -/
theorem contMDiffOn_maximalGeodesic :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : TangentBundle I M × ℝ ↦ maximalGeodesic I M q.1.proj q.1.snd q.2)
      {q | q.2 ∈ geodesicInterval I M q.1.proj q.1.snd} :=
  contMDiffOn_maximalGeodesic_of_le
    (n := ⊤) (m := ∞) (k := ∞) (by simp) (by simp) (by simp)

/-- A Cⁿ curve of initial states gives a jointly Cⁿ geodesic variation at each point
of the central maximal geodesic interval, for every finite order `n`. -/
theorem contMDiffAt_maximalGeodesic_comp
    {σ : ℝ → TangentBundle I M} {n : ℕ} (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n σ 0) {t : ℝ}
    (ht : t ∈ geodesicInterval I M (σ 0).proj (σ 0).snd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ maximalGeodesic I M (σ z.1).proj (σ z.1).snd z.2) (0, t) := by
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.fst ((0 : ℝ), t) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.snd ((0 : ℝ), t) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
  exact ((contMDiffOn_maximalGeodesic (I := I) (M := M)).contMDiffAt
    (isOpen_setOfPred_mem_geodesicInterval.mem_nhds ht)).of_le (by simp)
      |>.comp (0, t) ((hσ.comp (0, t) hfst).prodMk hsnd)

/-- Around a compact subset of a maximal geodesic interval there is one open time domain
valid for every nearby initial state, on which the geodesic flow is jointly smooth.
In particular a prescribed compact geodesic segment admits variations on a common time domain,
even when the metric is incomplete. -/
theorem _root_.TangentBundle.exists_contMDiffOn_maximalGeodesic_of_isCompact (z : TangentBundle I M)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ geodesicInterval I M z.proj z.snd) :
    ∃ (U : Set (TangentBundle I M)) (V : Set ℝ),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ K ⊆ V ∧
        (∀ w ∈ U, V ⊆ geodesicInterval I M w.proj w.snd) ∧
        ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
          (fun q : TangentBundle I M × ℝ ↦ maximalGeodesic I M q.1.proj q.1.snd q.2)
          (U ×ˢ V) := by
  obtain ⟨U, V, hU, hV, hz, hKV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z)) hK
    (isOpen_setOfPred_mem_geodesicInterval (I := I) (M := M))
    (by rintro ⟨w, t⟩ ⟨hw, ht⟩; rcases mem_singleton_iff.mp hw with rfl; exact hsub ht)
  exact ⟨U, V, hU, hV, hz (mem_singleton z), hKV,
    fun w hw t ht ↦ hUV (a := (w, t)) ⟨hw, ht⟩,
    contMDiffOn_maximalGeodesic.mono hUV⟩

/-- A Cⁿ curve of initial states gives a Cⁿ geodesic variation on one product neighbourhood of
any compact subset of the central maximal interval, including smooth regularity
`n = ∞`. Both the variation
parameter and the time domain are open, so derivatives at compact segment endpoints
are unrestricted. The initial-state curve is `C^n` throughout a neighbourhood of zero;
for `n = ∞`, regularity merely at zero would not suffice. -/
theorem exists_contMDiffOn_maximalGeodesic_comp_of_isCompact
    {σ : ℝ → TangentBundle I M} {n : ℕ∞}
    (hσ : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n σ q)
    {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ geodesicInterval I M (σ 0).proj (σ 0).snd) :
    ∃ (U V : Set ℝ), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ K ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n
        (fun z : ℝ × ℝ ↦ maximalGeodesic I M (σ z.1).proj (σ z.1).snd z.2) (U ×ˢ V) ∧
      ∀ q ∈ U, IsGeodesicCurveOn I (maximalGeodesic I M (σ q).proj (σ q).snd) V := by
  obtain ⟨A, V, hA, hV, hσA, hKV, hdom, hflow⟩ :=
    (σ 0).exists_contMDiffOn_maximalGeodesic_of_isCompact hK hsub
  obtain ⟨W, hW, hσW⟩ := eventually_iff_exists_mem.mp hσ
  let U := interior W ∩ interior (σ ⁻¹' A)
  have h0 : 0 ∈ U := ⟨mem_interior_iff_mem_nhds.2 hW,
    mem_interior_iff_mem_nhds.2 (hσ.self_of_nhds.continuousAt.preimage_mem_nhds (hA.mem_nhds hσA))⟩
  have hσU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n σ U :=
    fun q hq ↦ (hσW q (interior_subset hq.1)).contMDiffWithinAt
  have hUA : MapsTo σ U A := fun _ hq ↦ (interior_subset (s := σ ⁻¹' A)) hq.2
  refine ⟨U, V, isOpen_interior.inter isOpen_interior, hV, h0, hKV, ?_, ?_⟩
  · have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.fst :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.snd :=
      contMDiff_iff_contDiff.mpr contDiff_snd
    have hσfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent n
        (fun z : ℝ × ℝ ↦ σ z.1) (U ×ˢ V) :=
      hσU.comp hfst.contMDiffOn (fun _ h ↦ h.1)
    exact (hflow.of_le (by simp)).comp (hσfst.prodMk hsnd.contMDiffOn)
      (fun z hz ↦ ⟨hUA hz.1, hz.2⟩)
  · intro q hq
    exact (isGeodesicCurveOnFrom_maximalGeodesic (σ q).proj (σ q).snd).isGeodesicCurveOn.mono
      hV.uniqueDiffOn (hdom (σ q) (hUA hq))

end TauCeti.Manifold

end
