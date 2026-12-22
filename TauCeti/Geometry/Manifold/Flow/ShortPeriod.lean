/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Analysis.ODE.Yorke
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.SmoothDependence
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Short periodic orbits of vector fields are constant

Let `v` be a `C¹` vector field on a compact boundaryless manifold `M` modelled on a
finite-dimensional space. There is a time `T₀ > 0` such that every periodic integral curve of `v`
with a period `T ∈ (0, T₀]` is constant
(`TauCeti.exists_pos_forall_isMIntegralCurve_eq_const_of_periodic`). Rescaling time, for every
`ε ∈ (0, T₀]` the `1`-periodic solutions of the field `ε v` are constant
(`TauCeti.exists_pos_forall_mem_periodicSolutions_smul_eq_const`): they are the curves
`t ↦ γ (ε t)` for the `ε`-periodic integral curves `γ` of `v`. Applied to the Hamiltonian vector
field of `εH`, this says that a small multiple of an autonomous Hamiltonian on a closed manifold
has only constant `1`-periodic orbits, the first step in comparing Hamiltonian Floer homology of a
`C²`-small Morse function with its Morse homology.

The proof is local. Near a point `p`, read the field in the extended chart at `p`: it is `C¹`
there, hence `K`-Lipschitz near the image of `p`. The flow of `v` is continuous at `(p, 0)`, so
there are a neighbourhood `W` of `p` and a time `δ > 0` such that every trajectory starting in `W`
stays in this chart region up to time `δ`. A periodic trajectory of period `T ≤ δ` takes all its
values before time `T`, so it stays in the chart region for all time, where it is a periodic
solution of a Lipschitz equation. Yorke's theorem
(`TauCeti.exists_pos_forall_periodic_eq_const_of_lipschitzOnWith`) makes it constant once `K T` is
smaller than a constant depending only on the model space
(`TauCeti.exists_mem_nhds_forall_isMIntegralCurve_eq_const_of_periodic`). Finitely many such
neighbourhoods cover the compact manifold, and `T₀` is the least of their times.

The same covering argument applies to a compact subset `K` of a manifold that need not be compact:
periodic trajectories of small period starting in `K` are constant
(`TauCeti.exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact`), and so are the
`1`-periodic solutions of `ε v` starting in `K` for small `ε > 0`
(`TauCeti.exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact`). This is the form
used on a noncompact symplectic manifold, such as the completion of a Liouville domain, for a
Hamiltonian that is a small multiple of a fixed function only on a compact region.

## Main results

* `TauCeti.exists_mem_nhds_forall_isMIntegralCurve_eq_const_of_periodic`: near every point,
  periodic trajectories of small period are constant.
* `TauCeti.exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact`,
  `TauCeti.exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact`: the same through a
  compact set of an arbitrary boundaryless manifold.
* `TauCeti.exists_pos_forall_isMIntegralCurve_eq_const_of_periodic`: on a compact manifold,
  periodic trajectories of period at most some `T₀ > 0` are constant.
* `TauCeti.exists_pos_forall_mem_periodicSolutions_smul_eq_const`: on a compact manifold, for
  every small `ε > 0` the `1`-periodic solutions of `ε v` are constant.
* `TauCeti.exists_pos_forall_flowOf_eq_self_iff_of_isCompact`,
  `TauCeti.exists_pos_forall_flowOf_eq_self_iff`: on a compact set, where the flow is defined, or on
  a compact manifold, for every small `t ≠ 0` the time-`t` map of the flow fixes exactly the zeros
  of the field.

## References

* J. A. Yorke, *Periods of periodic solutions and the Lipschitz constant*, Proc. Amer. Math. Soc.
  22 (1969), 509–512.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the Hamiltonian `εH` of a Morse function `H`).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M] {v : (x : M) → TangentSpace I x}

/-- **Periodic trajectories of small period near a point are constant.** For a `C¹` vector field
`v` and a point `p`, there are a neighbourhood `W` of `p` and a time `δ > 0` such that every
`T`-periodic integral curve of `v` starting in `W`, with `0 < T ≤ δ`, is constant. -/
theorem exists_mem_nhds_forall_isMIntegralCurve_eq_const_of_periodic
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (p : M) :
    ∃ W ∈ 𝓝 p, ∃ δ > (0 : ℝ), ∀ γ : ℝ → M, IsMIntegralCurve γ v → γ 0 ∈ W →
      ∀ T, 0 < T → T ≤ δ → Periodic γ T → γ = fun _ ↦ γ 0 := by
  set φ := extChartAt I p
  -- The field read in the extended chart at `p` is `C¹`, hence Lipschitz, near `φ p`.
  set g : E → E := fun z ↦ tangentCoordChange I (φ.symm z) p (φ.symm z) (v (φ.symm z))
  have hgc : ContDiffAt ℝ 1 g (φ p) :=
    ((contMDiffAt_iff.mp (hv p)).2.contDiffAt (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)).snd
  obtain ⟨K, z, hz, hlip⟩ := hgc.exists_lipschitzOnWith
  set N := φ.source ∩ φ ⁻¹' z
  have hN : N ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p) ((continuousAt_extChartAt p).preimage_mem_nhds hz)
  -- The flow is continuous at `(p, 0)`, so trajectories from near `p` stay in `N` for a while.
  have hflow : ContinuousAt (fun q : M × ℝ ↦ maximalIntegralCurve v q.1 q.2) (p, 0) :=
    (contMDiffAt_maximalIntegralCurve (n := 0) (by simpa using hv p)).continuousAt
  have hp : maximalIntegralCurve v p 0 = p := by
    rw [← flowOf_apply]
    exact flowOf_zero v p
  obtain ⟨W, hW, U, hU, hWU⟩ :=
    mem_nhds_prod_iff.1 (hflow.preimage_mem_nhds (by simpa only [hp] using hN))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨c, hc, hYorke⟩ := exists_pos_forall_periodic_eq_const_of_lipschitzOnWith (E := E)
  refine ⟨W, hW, min (ε / 2) (c / (K + 1)), by positivity, fun γ hγ hγ0 T hT hTδ hper ↦ ?_⟩
  -- The trajectory stays in `N` up to time `T`, hence, being `T`-periodic, for all time.
  have hγN (t : ℝ) : γ t ∈ N := by
    obtain ⟨s, hs, hst⟩ : γ t ∈ γ '' Icc 0 (0 + T) := hper.image_Icc hT 0 ▸ mem_range_self t
    rw [zero_add] at hs
    have hsU : s ∈ U := hεU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (ε / 2) (c / (K + 1))])
    have h := hWU (mk_mem_prod hγ0 hsU)
    rwa [mem_preimage, ← flowOf_apply, flowOf_eq_of_isMIntegralCurve
      (fun _ ↦ hv.contMDiffAt) hγ, hst] at h
  -- Read in the chart, `γ` is a `T`-periodic solution of `x' = g(x)`, with `g` `K`-Lipschitz along
  -- it, so it is constant by Yorke's theorem; and the chart is injective on `N`.
  have hx (t : ℝ) : HasDerivAt (fun t ↦ φ (γ t)) (g (φ (γ t))) t := by
    have hgt : g (φ (γ t)) = tangentCoordChange I (γ t) p (γ t) (v (γ t)) := by
      simp only [g]
      rw [φ.left_inv (hγN t).1]
    rw [hgt]
    exact (hγ t).hasDerivAt_extChartAt_comp (hγN t).1
  have hKT : K * T < c := by
    have hT' : (K : ℝ) * T ≤ K * (c / (K + 1)) := by
      gcongr
      exact hTδ.trans (min_le_right _ _)
    refine hT'.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hconst := hYorke g _ K T (fun t ↦ by simp only [hper t]) hT hx
    (hlip.mono (range_subset_iff.2 fun t ↦ (hγN t).2)) hKT
  funext t
  exact φ.injOn (hγN t).1 (hγN 0).1 (congrFun hconst t)

/-- **Periodic trajectories of small period through a compact set are constant.** For a `C¹`
vector field `v` on a boundaryless manifold modelled on a finite-dimensional space and a compact
set `K`, there is `T₀ > 0` such that every `T`-periodic integral curve of `v` starting in `K`, with
`0 < T ≤ T₀`, is constant. -/
theorem exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ T₀ > (0 : ℝ), ∀ γ : ℝ → M, IsMIntegralCurve γ v → γ 0 ∈ K →
      ∀ T, 0 < T → T ≤ T₀ → Periodic γ T → γ = fun _ ↦ γ 0 := by
  choose W hW δ hδ hγ using exists_mem_nhds_forall_isMIntegralCurve_eq_const_of_periodic hv
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover W fun p _ ↦ hW p
  -- A time below each of the finitely many times `δ p`, `p ∈ s`.
  obtain ⟨T₀, hle, hT₀⟩ := ((eventually_all_finset s).2 fun p _ ↦
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδ p))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.exists
  refine ⟨T₀, hT₀, fun γ hγv hγK T hT hTT₀ hper ↦ ?_⟩
  obtain ⟨p, hps, hp⟩ := mem_iUnion₂.1 (hs hγK)
  exact hγ p γ hγv hp T hT (hTT₀.trans (hle p hps)) hper

/-- **Small multiples of a vector field have only constant `1`-periodic solutions through a
compact set.** For a `C¹` vector field `v` on a boundaryless manifold modelled on a
finite-dimensional space and a compact set `K`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀`
every `1`-periodic solution of the field `ε v` starting in `K` is constant. -/
theorem exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ γ ∈ periodicSolutions (fun _ ↦ ε • v) 1, γ 0 ∈ K → γ = fun _ ↦ γ 0 := by
  obtain ⟨T₀, hT₀, h⟩ := exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact hv hK
  refine ⟨T₀, hT₀, fun ε hε hεT₀ γ hγ hγK ↦ ?_⟩
  obtain ⟨hγv, hγper⟩ := mem_periodicSolutions_const_iff.1 hγ
  -- `t ↦ γ (t / ε)` is an `ε`-periodic integral curve of `v`.
  have hδ : IsMIntegralCurve (γ ∘ (· * ε⁻¹)) v := by
    simpa [smul_smul, inv_mul_cancel₀ hε.ne'] using hγv.comp_mul ε⁻¹
  have hper : Periodic (γ ∘ (· * ε⁻¹)) ε := fun t ↦ by
    simp [add_mul, mul_inv_cancel₀ hε.ne', hγper _]
  have hconst := h _ hδ (by simpa using hγK) ε hε hεT₀ hper
  funext t
  simpa [hε.ne'] using congrFun hconst (t * ε)

/-- **Short-time fixed points of the flow through a compact set are rest points.** For a `C¹`
vector field `v` on a boundaryless manifold modelled on a finite-dimensional space and a compact
set `K`, there is `T₀ > 0` such that for every time `t` with `0 < |t| ≤ T₀` the points `x` of `K`
at which the flow is defined at time `t` and returns to `x` are exactly the zeros of `v` in `K`.
The field need not be complete. -/
theorem exists_pos_forall_flowOf_eq_self_iff_of_isCompact
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ T₀ > (0 : ℝ), ∀ t, t ≠ 0 → |t| ≤ T₀ → ∀ x ∈ K,
      (t, x) ∈ flowDomain v ∧ flowOf v t x = x ↔ v x = 0 := by
  obtain ⟨T₀, hT₀, h⟩ := exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact hv hK
  refine ⟨T₀, hT₀, fun t ht htT₀ x hx ↦ ⟨fun ⟨hdom, hfix⟩ ↦ ?_,
    fun h0 ↦ ⟨mem_flowDomain_of_eq_zero h0 t, hv.contMDiffAt.flowOf_eq_self_of_eq_zero h0 t⟩⟩⟩
  -- The flow line through `x` returns to `x` at time `t ≠ 0`, so it is defined for all time and
  -- `|t|`-periodic.
  have hper := periodic_flowOf_of_flowOf_eq hv hdom hfix
  have hper' : Periodic (fun s ↦ flowOf v s x) |t| := by
    rcases abs_cases t with ⟨habs, -⟩ | ⟨habs, -⟩ <;> rw [habs]
    exacts [hper, hper.neg]
  have hγ : IsMIntegralCurve (fun s ↦ flowOf v s x) v := by
    have hγ := isMIntegralCurveOn_flowOf hv x
    rwa [show {s | (s, x) ∈ flowDomain v} = univ from
        eq_univ_of_forall (mem_flowDomain_of_flowOf_eq_of_ne_zero hdom hfix ht),
      ← isMIntegralCurve_iff_isMIntegralCurveOn] at hγ
  -- A periodic flow line of period at most `T₀` is constant, so `x` is a rest point.
  have hconst := h _ hγ (by rwa [flowOf_zero]) |t| (abs_pos.2 ht) htT₀ hper'
  rw [flowOf_zero] at hconst
  rw [hconst] at hγ
  exact isMIntegralCurve_const_iff.1 hγ

variable [CompactSpace M]

/-- **Periodic trajectories of small period are constant.** For a `C¹` vector field `v` on a
compact boundaryless manifold modelled on a finite-dimensional space, there is `T₀ > 0` such that
every `T`-periodic integral curve of `v` with `0 < T ≤ T₀` is constant. -/
theorem exists_pos_forall_isMIntegralCurve_eq_const_of_periodic
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ∃ T₀ > (0 : ℝ), ∀ γ : ℝ → M, IsMIntegralCurve γ v →
      ∀ T, 0 < T → T ≤ T₀ → Periodic γ T → γ = fun _ ↦ γ 0 := by
  obtain ⟨T₀, hT₀, h⟩ :=
    exists_pos_forall_isMIntegralCurve_eq_const_of_periodic_of_isCompact hv isCompact_univ
  exact ⟨T₀, hT₀, fun γ hγ ↦ h γ hγ (mem_univ _)⟩

/-- **Small multiples of a vector field have only constant `1`-periodic solutions.** For a `C¹`
vector field `v` on a compact boundaryless manifold modelled on a finite-dimensional space, there
is `ε₀ > 0` such that for `0 < ε ≤ ε₀` every `1`-periodic solution of the field `ε v` is constant.
-/
theorem exists_pos_forall_mem_periodicSolutions_smul_eq_const
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ γ ∈ periodicSolutions (fun _ ↦ ε • v) 1, γ = fun _ ↦ γ 0 := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact hv isCompact_univ
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ γ hγ ↦ h ε hε hεε₀ γ hγ (mem_univ _)⟩

/-- **Short-time fixed points of the flow are rest points.** For a `C¹` vector field `v` on a
compact boundaryless manifold modelled on a finite-dimensional space, there is `T₀ > 0` such that
for every time `t` with `0 < |t| ≤ T₀` the time-`t` map of the flow fixes exactly the zeros of
`v`. -/
theorem exists_pos_forall_flowOf_eq_self_iff
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ∃ T₀ > (0 : ℝ), ∀ t, t ≠ 0 → |t| ≤ T₀ → ∀ x, flowOf v t x = x ↔ v x = 0 := by
  obtain ⟨T₀, hT₀, h⟩ := exists_pos_forall_flowOf_eq_self_iff_of_isCompact hv isCompact_univ
  -- On a compact manifold the field is complete, so the flow is defined at every time.
  exact ⟨T₀, hT₀, fun t ht htT₀ x ↦ by
    rw [← h t ht htT₀ x (mem_univ x),
      and_iff_right ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain t x)]⟩

end TauCeti
