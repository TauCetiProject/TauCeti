/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Orbits of an unstable manifold entering a Morse box along a graph

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, `q` a critical point with a Morse chart `φ` in which `X` is linear, and `p` a
critical point of index `ind q + m + 1`. In the split coordinates `(u, v)` of `φ`, `u` contracting
and `v` expanding, a trajectory from `p` to `q` crosses the entrance face `‖u‖ = ε` of the box of
radius `ε` at a point `y₁` with `v = 0`. This file describes the orbits of `W^u(p)` near that
trajectory as they enter the box.

* By the transversality of `W^u(p)` and `W^s(q)`, near `y₁` the orbits of `W^u(p)` enter the box
  along the graphs `v ↦ (g (s, v), v)` of the entrance face of one map `g`, Lipschitz jointly in a
  parameter `s ∈ ℝ^m` and in `v` (`IsMorseSmale.exists_entranceFace_graph_prod`). The parameter
  plays the role of the trajectories from `p` to `q` near the one through `y₁`, which form a
  family of dimension `m`, and the point `(g (s, v), v)` determines `(s, v)`. For `m = 0` there
  is a single Lipschitz graph `v ↦ (g v, v)` (`IsMorseSmale.exists_entranceFace_graph`).
* A point of `W^u(p)` near `q` whose orbit passes near `y₁` lies off `W^u(q)`, and its orbit enters
  the box on a graph through the entry point of its orbit on the level of `y₁`, since an orbit
  crosses the entrance face once (`fst_ne_zero_and_splitEntryTime_mem_graph`).
* Conversely, flowing the point of the graph of `s` over `σ v` for the time `-log σ` gives points
  of `W^u(p)` with split coordinates `(σ g (s, σ v), v)`, which tend to `q` as `(σ, s, v)` tends to
  `0`, while their orbits pass through points tending to `y₁`
  (`exists_tendsto_toChart_symm_graph_prod`, and `exists_tendsto_toChart_symm_graph` for a single
  graph).

These are the inputs of the local collars of the compactified unstable manifolds of `p` at the
half-trajectories that run along a trajectory from `p` to `q` and stop at `q`: such a
half-trajectory is read by the end point of the half-trajectories near it, and the graphs describe
which end points occur.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_entranceFace_graph_prod`: the trace of `W^u(p)` on the entrance face near
  `y₁` is a family of Lipschitz graphs over the expanding factor, parametrized by `ℝ^m`.
* `IsMorseSmale.exists_entranceFace_graph`: for `ind p = ind q + 1`, it is a single Lipschitz
  graph.
* `fst_ne_zero_and_splitEntryTime_mem_graph`: the orbits of nearby points of `W^u(p)` enter the
  box on a graph through the entry point of the orbit on the level of `y₁`.
* `exists_tendsto_toChart_symm_graph_prod`, `exists_tendsto_toChart_symm_graph`: points of `W^u(p)`
  with prescribed split coordinates, approaching `q` along the trajectories near the one through
  `y₁`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and their fundamental chains).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

/-- **The trace of an unstable manifold on the entrance face of a Morse box, in every index
difference.** Let `q` be a critical point with a Morse chart `φ` in which `X` is linear, `p` a
critical point of index `ind q + m + 1`, and `y₁` a point of a trajectory from `p` to `q` on the
entrance face `‖u‖ = ε, v = 0` of the box of radius `ε`, in the split coordinates `(u, v)` of `φ`.
Near `y₁` the orbits of `W^u(p)` enter the box along the graphs `v ↦ (g (s, v), v)` of the
entrance face, for one map `g` Lipschitz on a closed ball of `ℝ^m` times the expanding factor: the
parameter `s` plays the role of the trajectories from `p` to `q` near the one through `y₁`. The
points of these graphs lie on `W^u(p)`, the point `(g (s, v), v)` determines `(s, v)`, and the entry
point of the orbit of every point of `W^u(p)` near `y₁` on the level of `y₁` lies on one of the
graphs. -/
theorem IsMorseSmale.exists_entranceFace_graph_prod (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q y₁ : M} {m : ℕ}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + m + 1)
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hy₁φ : y₁ ∈ φ.toChart.source)
    (hy₁s : (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0)
    (hy₁f : ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε)
    (hnear₁ : ∀ᶠ w in 𝓝 y₁, w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0)) :
    ∃ δ > 0, ∃ (K : NNReal) (g : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) →
        ({i // φ.weight i = 1} → ℝ)),
      LipschitzOnWith K g (Metric.closedBall 0 δ) ∧
      φ.splitCoord (φ.coord (φ.toChart y₁)) = WithLp.toLp 2 (g 0, 0) ∧
      (∀ s ∈ Metric.closedBall 0 δ, ‖g s‖ = ε ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g s, s.2)))) ∈
          hX.flow.unstableSet p) ∧
      (∀ s ∈ Metric.closedBall 0 δ, ∀ s' ∈ Metric.closedBall 0 δ, g s = g s' → s.2 = s'.2 →
        s = s') ∧
      ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.unstableSet p → f w = f y₁ → ∃ s ∈ Metric.closedBall 0 δ,
        splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
          (φ.splitCoord (φ.coord (φ.toChart w))) = WithLp.toLp 2 (g s, s.2) := by
  set Φ : M → WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun w ↦ φ.splitCoord (φ.coord (φ.toChart w))
  -- The level cut of `W^u(p)` through `y₁`, a disc of dimension `ind p - 1`, whose expanding
  -- component is onto.
  obtain ⟨F₁, ι₁, ψ', hι₁0, hι₁, hι₁s, hψ, hψs, hdim₁, hinj₁, hexh₁⟩ :=
    h.exists_unstableSet_level_param_of_ne hf (by rintro rfl; omega) φ hy₁ hy₁φ
      (hnear₁.mono fun w hw ↦ hw.2.2.2.2.1)
  -- A parameter on the disc completing its expanding component to an isomorphism.
  obtain ⟨c, hc⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := EuclideanSpace ℝ (Fin m)) hψs
    (by rw [finrank_euclideanSpace_fin, φ.finrank_snd_splitCoord]; omega)
  have hψ₀ : Φ (ι₁ 0) = WithLp.toLp 2 ((Φ y₁).fst, 0) := by
    rw [hι₁0]
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hy₁s))
  -- Near `0`, the disc stays in the box near the entrance face and on `W^u(p)`, and the model
  -- orbits through distinct points of it are distinct.
  obtain ⟨U', hU'0, -, hU'inj⟩ := φ.exists_mem_nhds_eq_of_splitQuadraticFlow_eq hι₁
    (hι₁0 ▸ hy₁φ) (hι₁0 ▸ hι₁s) hinj₁ (U := univ) univ_mem
  set U₁ : Set F₁ := {z | (ι₁ z ∈ φ.toChart.source ∧ 0 < ‖(Φ (ι₁ z)).fst‖ ∧
    ‖(Φ (ι₁ z)).fst‖ < 2 * ε ∧ ‖(Φ (ι₁ z)).snd‖ < ε ∧
    (ι₁ z ∈ hX.flow.stableSet q ↔ (Φ (ι₁ z)).snd = 0)) ∧ ι₁ z ∈ hX.flow.unstableSet p ∧ z ∈ U'}
  have hU₁ : U₁ ∈ 𝓝 0 := by
    have h₁ := hι₁.tendsto.eventually (p := fun w ↦ w ∈ φ.toChart.source ∧
      0 < ‖(Φ w).fst‖ ∧ ‖(Φ w).fst‖ < 2 * ε ∧ ‖(Φ w).snd‖ < ε ∧
      (w ∈ hX.flow.stableSet q ↔ (Φ w).snd = 0)) (by rw [hι₁0]; exact hnear₁)
    filter_upwards [h₁, hι₁s, hU'0] with z hz hz' hz'' using ⟨hz, hz'.1, hz''⟩
  obtain ⟨δ, hδ, K, g, hg, hg₀, hgpts, hgexh⟩ :=
    exists_splitQuadraticFlow_splitEntryTime_eq_graph_prod hψ c.hasStrictFDerivAt hc hψ₀
      (map_zero c) hy₁f hε hU₁
  refine ⟨δ, hδ, K, g, hg, ?_, fun s hs ↦ ?_, fun s hs s' hs' hgs hs₂ ↦ ?_, ?_⟩
  · rw [hg₀]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simpa using hy₁s))
  · -- A point of a graph is the entry point of the orbit of a point of `W^u(p)`.
    obtain ⟨hgs, z, ⟨⟨hzs, -, hzf, hzn, -⟩, hzu, -⟩, -, hz⟩ := hgpts s hs
    refine ⟨hgs, ?_⟩
    have h' : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g s, s.2)))) =
        hX.flow (splitEntryTime ε (Φ (ι₁ z))) (ι₁ z) := by
      rw [← hz]
      exact (hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hzs hzf hzn).symm
    rw [h']
    exact (Flow.apply_mem_unstableSet_iff _ _).2 hzu
  · -- Equal points of the graphs are the entry points of one model orbit through the disc.
    obtain ⟨-, z, ⟨-, -, hzU'⟩, hzc, hz⟩ := hgpts s hs
    obtain ⟨-, z', ⟨-, -, hz'U'⟩, hz'c, hz'⟩ := hgpts s' hs'
    have hzz' : z = z' := hU'inj z hzU' z' hz'U' _ _ (by rw [hz, hz', hgs, hs₂])
    exact Prod.ext (by rw [← hzc, ← hz'c, hzz']) hs₂
  · -- Points of the level cut near `y₁` come from small parameters, whose entry points lie on the
    -- graph of their parameter, near the broken entrance point.
    have hEn : Tendsto (fun z ↦ ‖(splitQuadraticFlow (splitEntryTime ε (Φ (ι₁ z)))
        (Φ (ι₁ z))).snd‖) (𝓝 0) (𝓝 0) := by
      have hfst : ∀ᶠ z in 𝓝 (0 : F₁), (Φ (ι₁ z)).fst ≠ 0 := by
        filter_upwards [hU₁] with z hz using norm_pos_iff.1 hz.1.2.1
      have hlim : Tendsto (fun z ↦ ‖(Φ (ι₁ z)).fst‖ * ‖(Φ (ι₁ z)).snd‖ / ε) (𝓝 0)
          (𝓝 (‖(Φ (ι₁ 0)).fst‖ * ‖(Φ (ι₁ 0)).snd‖ / ε)) :=
        ((((WithLp.continuous_fst 2 _ _).norm.tendsto _).comp hψ.continuousAt.tendsto).mul
          (((WithLp.continuous_snd 2 _ _).norm.tendsto _).comp
            hψ.continuousAt.tendsto)).div_const ε
      rw [hψ₀] at hlim
      simp only [WithLp.toLp_snd, norm_zero, mul_zero, zero_div] at hlim
      exact hlim.congr' (hfst.mono fun z hz ↦
        (norm_snd_splitQuadraticFlow_splitEntryTime hε hz).symm)
    have hball : ∀ᶠ z in 𝓝 (0 : F₁), (c z, (splitQuadraticFlow (splitEntryTime ε (Φ (ι₁ z)))
        (Φ (ι₁ z))).snd) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m) ×
          ({i // ¬φ.weight i = 1} → ℝ)) δ := by
      have hcz : Tendsto (fun z ↦ ‖c z‖) (𝓝 (0 : F₁)) (𝓝 0) := by
        simpa using (c.continuous.norm.tendsto (0 : F₁))
      filter_upwards [hcz.eventually (ge_mem_nhds hδ), hEn.eventually (ge_mem_nhds hδ)]
        with z h₁ h₂
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le h₁ h₂
    filter_upwards [hexh₁ _ (hgexh.and hball)] with w hw hwu hwf
    obtain ⟨z, ⟨hzg, hzb⟩, rfl⟩ := hw hwu hwf
    exact ⟨_, hzb, WithLp.ofLp_injective 2 (Prod.ext hzg rfl)⟩

/-- **The trace of an unstable manifold on the entrance face of a Morse box.** Let `q` be a
critical point with a Morse chart `φ` in which `X` is linear, `p` a critical point of index
`ind q + 1`, and `y₁` a point of a trajectory from `p` to `q` on the entrance face `‖u‖ = ε, v = 0`
of the box of radius `ε`, in the split coordinates `(u, v)` of `φ`. Near `y₁` the orbits of
`W^u(p)` enter the box along a graph `v ↦ (g v, v)` of the entrance face over a ball of the
expanding factor: the points of the graph lie on `W^u(p)`, and the entry point of the orbit of every
point of `W^u(p)` near `y₁` on the level of `y₁` lies on the graph. -/
theorem IsMorseSmale.exists_entranceFace_graph (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q y₁ : M}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hy₁φ : y₁ ∈ φ.toChart.source)
    (hy₁s : (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0)
    (hy₁f : ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε)
    (hnear₁ : ∀ᶠ w in 𝓝 y₁, w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0)) :
    ∃ δ > 0, ∃ (K : NNReal) (g : ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)),
      LipschitzOnWith K g (Metric.closedBall 0 δ) ∧
      φ.splitCoord (φ.coord (φ.toChart y₁)) = WithLp.toLp 2 (g 0, 0) ∧
      (∀ v ∈ Metric.closedBall 0 δ, ‖g v‖ = ε ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v)))) ∈
          hX.flow.unstableSet p) ∧
      ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.unstableSet p → f w = f y₁ →
        (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
          (φ.splitCoord (φ.coord (φ.toChart w)))).fst =
        g (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
          (φ.splitCoord (φ.coord (φ.toChart w)))).snd := by
  obtain ⟨δ, hδ, K, g, hg, hg₀, hgpts, -, hexh⟩ :=
    h.exists_entranceFace_graph_prod hf (m := 0) (by rw [hpq]) φ hφ hε hε₂ hy₁ hy₁φ hy₁s hy₁f
      hnear₁
  -- The parameter space `ℝ⁰` is a point, so the graphs are a single graph over `v ↦ (0, v)`.
  have hmem (v : ({i // ¬φ.weight i = 1} → ℝ)) (hv : v ∈ Metric.closedBall 0 δ) :
      ((0, v) : EuclideanSpace ℝ (Fin 0) × ({i // ¬φ.weight i = 1} → ℝ)) ∈
        Metric.closedBall 0 δ := by
    simpa [Prod.norm_def] using hv
  refine ⟨δ, hδ, K, fun v ↦ g (0, v), fun v hv v' hv' ↦ ?_, hg₀, fun v hv ↦ hgpts _ (hmem v hv),
    hexh.mono fun w hw hwu hwf ↦ ?_⟩
  · simpa [Prod.edist_eq] using hg (hmem v hv) (hmem v' hv')
  · obtain ⟨s, -, hs⟩ := hw hwu hwf
    rw [hs, WithLp.toLp_fst, WithLp.toLp_snd]
    exact congrArg g (Prod.ext (Subsingleton.elim _ _) rfl)

variable (hX) in
/-- **The orbit of a point near the centre enters a Morse box on the trace of an unstable
manifold.** Let `φ` be a Morse chart at `q` in which `X` is linear, and `e` a point of `W^u(p)`,
`p ≠ q`, in a small cube around `q` and below the level of a point `y₁` of the entrance face. If
the point `w₁` of the orbit of `e` on the level of `y₁` lies near the entrance face, where the
entry points of the orbits of `W^u(p)` lie on the graph of `g`, then `e` lies off the unstable set
of `q`, and its orbit enters the box on the graph of `g`: the model entry point of `e` and that of
`w₁` are the point where their common orbit crosses the entrance face. -/
theorem fst_ne_zero_and_splitEntryTime_mem_graph {p q y₁ e : M} (hpq : p ≠ q)
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε r θ ρ : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hrε : r < ε) (hr : Module.finrank ℝ E * r ^ 2 < ε ^ 2)
    (hθε : 2 * θ ≤ ε) (hθ : Module.finrank ℝ E * (2 * θ) ^ 2 < ε ^ 2) (hrρ : r < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {g : ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    (he : e ∈ hX.flow.unstableSet p) (heφ : e ∈ φ.toChart.source)
    (hef : ‖(φ.splitCoord (φ.coord (φ.toChart e))).fst‖ < r)
    (hes : ‖(φ.splitCoord (φ.coord (φ.toChart e))).snd‖ < r)
    (hey : f e < f y₁) (hy₁p : f y₁ < f p)
    (hw₁ : hX.upperLevelPoint (f y₁) e ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e)))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e)))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e)))).snd‖ < θ ∧
      (hX.upperLevelPoint (f y₁) e ∈ hX.flow.unstableSet p →
        f (hX.upperLevelPoint (f y₁) e) = f y₁ →
        (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e)))))
          (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e))))).fst =
        g (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e)))))
          (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint (f y₁) e))))).snd)) :
    (φ.splitCoord (φ.coord (φ.toChart e))).fst ≠ 0 ∧
      (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart e))))
        (φ.splitCoord (φ.coord (φ.toChart e)))).fst =
      g (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart e))))
        (φ.splitCoord (φ.coord (φ.toChart e)))).snd := by
  set Φ : M → WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun w ↦ φ.splitCoord (φ.coord (φ.toChart w))
  set w₁ := hX.upperLevelPoint (f y₁) e
  obtain ⟨hw₁φ, hw₁f0, hw₁f, hw₁s, hgraph⟩ := hw₁
  -- Off the unstable set of `q`: `W^u(p)` and `W^u(q)` are disjoint.
  have hcoord : ‖φ.coord (φ.toChart e)‖ < ρ := by
    rw [← φ.max_norm_fst_norm_snd_splitCoord]
    exact max_lt (hef.trans hrρ) (hes.trans hrρ)
  have hfst : (Φ e).fst ≠ 0 := fun h0 ↦
    disjoint_left.1 (Flow.disjoint_unstableSet hpq) he ((hloc e heφ hcoord).2 h0)
  refine ⟨hfst, ?_⟩
  -- The point `w₁` of the orbit on the level of `y₁`, and the two model entry points.
  obtain ⟨t₀, ht₀⟩ := hX.exists_flow_upperLevelPoint_eq (f y₁) e
  have hw₁u : w₁ ∈ hX.flow.unstableSet p := (Flow.apply_mem_unstableSet_iff _ t₀).1 (ht₀ ▸ he)
  have hw₁v : f w₁ = f y₁ := hX.apply_upperLevelPoint_of_mem_unstableSet he hy₁p hey
  have hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hε₂ z (by linarith)
  have hθ0 : 0 < θ := (norm_nonneg _).trans_lt hw₁s
  have hE₁ := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hw₁φ hw₁f (by linarith)
  have hEe := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ heφ (by linarith) (by linarith)
  set E₁ := splitQuadraticFlow (splitEntryTime ε (Φ w₁)) (Φ w₁) with hE₁def
  set Ee := splitQuadraticFlow (splitEntryTime ε (Φ e)) (Φ e) with hEedef
  -- Both lie on the entrance face, with small expanding coordinate.
  have hE₁s : ‖E₁.snd‖ ≤ 2 * θ := by
    rw [hE₁def, norm_snd_splitQuadraticFlow_splitEntryTime hε (norm_pos_iff.1 hw₁f0),
      div_le_iff₀ hε]
    nlinarith [norm_nonneg (Φ w₁).fst, norm_nonneg (Φ w₁).snd]
  have hEes : ‖Ee.snd‖ ≤ r := by
    rw [hEedef, norm_snd_splitQuadraticFlow_splitEntryTime hε hfst, div_le_iff₀ hε]
    nlinarith [norm_nonneg (Φ e).fst, norm_nonneg (Φ e).snd]
  -- `f` strictly decreases along the orbit, which passes through no critical point.
  have hw₁c : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f w₁ ≠ 0 := fun h0 ↦ by
    have := hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h0 hw₁u
    rw [this] at hw₁v
    exact hy₁p.ne' hw₁v
  have hanti : StrictAnti fun t ↦ f (hX.flow t
      (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm E₁)))) := by
    rw [← hE₁]
    intro s t hst
    simp only [← Flow.map_add]
    exact hX.strictAnti_flow_of_mfderiv_ne_zero hw₁c (by linarith)
  have hflow : hX.flow (splitEntryTime ε (Φ e) + t₀ - splitEntryTime ε (Φ w₁))
      (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm E₁))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm Ee)) := by
    rw [← hE₁, ← hEe, ← Flow.map_add, ← ht₀, ← Flow.map_add]
    congr 1
    ring
  have heq : E₁ = Ee := hX.eq_of_flow_eq_of_norm_fst_eq φ hφ hε₁
    (norm_fst_splitQuadraticFlow_splitEntryTime hε (norm_pos_iff.1 hw₁f0))
    (hE₁s.trans hθε) (norm_fst_splitQuadraticFlow_splitEntryTime hε hfst) (hEes.trans hrε.le)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE₁s 2)
      (Nat.cast_nonneg _)).trans_lt hθ)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEes 2)
      (Nat.cast_nonneg _)).trans_lt hr) hanti hflow
  rw [← heq]
  exact hgraph hw₁u hw₁v


variable (hX) in
/-- **Points of an unstable manifold approaching the centre of a Morse box, for a family of
graphs.** Let the orbits of `W^u(p)` enter the box of radius `ε` of a Morse chart at `q` along the
graphs `v ↦ (g (s, v), v)` of a map `g`, continuous at `0`, through the point `y₁` of the graph of
`s = 0` over `0`. For `σ > 0`, `s` and `v` small, flowing the point of the graph of `s` over `σ v`
for the time `-log σ` gives the point `e (σ, s, v)` of `W^u(p)` with split coordinates
`(σ g (s, σ v), v)`. As `(σ, s, v)` tends to `0` with `σ > 0`, these points tend to `q`, while their
orbits, at the time `log σ`, pass through points tending to `y₁`. -/
theorem exists_tendsto_toChart_symm_graph_prod {P : Type*} [NormedAddCommGroup P] {p q y₁ : M}
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (hδ : 0 < δ)
    {g : P × ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    (hg : ContinuousWithinAt g (Metric.closedBall 0 δ) 0)
    (hgpts : ∀ s ∈ Metric.closedBall 0 δ, ‖g s‖ = ε ∧
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g s, s.2)))) ∈
        hX.flow.unstableSet p)
    (hy₁φ : y₁ ∈ φ.toChart.source)
    (hy₁ : φ.splitCoord (φ.coord (φ.toChart y₁)) = WithLp.toLp 2 (g 0, 0)) :
    ∃ e : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) → M, (∀ s, e s ∈ hX.flow.unstableSet p) ∧
      Tendsto e (𝓝[{s | 0 < s.1}] 0) (𝓝 q) ∧
      Tendsto (fun s ↦ hX.flow (Real.log s.1) (e s)) (𝓝[{s | 0 < s.1}] 0) (𝓝 y₁) ∧
      ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, e s ∈ φ.toChart.source ∧
        φ.splitCoord (φ.coord (φ.toChart (e s))) =
          WithLp.toLp 2 (s.1 • g (s.2.1, s.1 • s.2.2), s.2.2) ∧
        ‖g (s.2.1, s.1 • s.2.2)‖ = ε := by
  set Ψ : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) → M :=
    fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) with hΨdef
  -- The point of the graph of `s` over `σ v`, as a function of `(σ, s, v)`.
  set G : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) → P × ({i // ¬φ.weight i = 1} → ℝ) :=
    fun s ↦ (s.2.1, s.1 • s.2.2) with hGdef
  have hG : Continuous G := continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)
  set C : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) → Prop :=
    fun s ↦ 0 < s.1 ∧ s.1 ≤ 1 ∧ ‖G s‖ ≤ δ ∧ ‖s.2.2‖ ≤ ε
  have hC : ∀ᶠ s in 𝓝[{s | 0 < s.1}] (0 : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ))), C s := by
    have h1 : Tendsto (fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ s.1) (𝓝 0) (𝓝 0) :=
      continuous_fst.tendsto' _ _ rfl
    have h2 : Tendsto (fun s ↦ ‖G s‖) (𝓝 0) (𝓝 0) :=
      hG.norm.tendsto' _ _ (by simp [hGdef])
    have h3 : Tendsto (fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ ‖s.2.2‖) (𝓝 0) (𝓝 0) :=
      continuous_snd.snd.norm.tendsto' _ _ (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually (ge_mem_nhds one_pos)),
      nhdsWithin_le_nhds (h2.eventually (ge_mem_nhds hδ)),
      nhdsWithin_le_nhds (h3.eventually (ge_mem_nhds hε))] with s hs h₁ h₂ h₃
    exact ⟨hs, h₁, h₂, h₃⟩
  -- The flow from the graph of `s` over `σ v` for the time `-log σ`, in the model.
  have hflow (s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ))) (hs : C s) :
      hX.flow (-Real.log s.1) (Ψ (WithLp.toLp 2 (g (G s), s.1 • s.2.2))) =
        Ψ (WithLp.toLp 2 (s.1 • g (G s), s.2.2)) :=
    hX.flow_neg_log_toChart_symm_splitCoord_symm φ hφ hε₁ hs.1 hs.2.1
      (hgpts _ (mem_closedBall_zero_iff.2 hs.2.2.1)).1.le hs.2.2.2
  -- The target point and its split coordinates.
  have htgt (s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ))) (hs : C s) :
      φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (s.1 • g (G s), s.2.2))) ∈
        φ.toChart.target := by
    obtain ⟨hσ, hσ₁, hv, hu⟩ := hs
    refine φ.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁ ?_ hu
    have hgv := (hgpts _ (mem_closedBall_zero_iff.2 hv)).1
    simp only [WithLp.fst, norm_smul, Real.norm_of_nonneg hσ.le, hgv]
    exact mul_le_of_le_one_left hε.le hσ₁
  -- The point `y₁` is the point of the graph of `0` over `0`, so it lies on `W^u(p)`.
  have hy₁Ψ :
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g 0, 0)))) = y₁ := by
    rw [← hy₁]; exact φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy₁φ
  have hy₁u : y₁ ∈ hX.flow.unstableSet p :=
    hy₁Ψ ▸ (hgpts 0 (Metric.mem_closedBall_self hδ.le)).2
  classical
  refine ⟨fun s ↦ if C s then Ψ (WithLp.toLp 2 (s.1 • g (G s), s.2.2)) else y₁,
    fun s ↦ ?_, ?_, ?_, hC.mono fun s hs ↦ ?_⟩
  · by_cases hs : C s
    · simp only [hs, ↓reduceIte]
      rw [← hflow s hs]
      exact (Flow.apply_mem_unstableSet_iff _ _).2
        (hgpts _ (mem_closedBall_zero_iff.2 hs.2.2.1)).2
    · simpa only [hs, ↓reduceIte] using hy₁u
  · -- The split coordinates tend to `0`, the coordinates of `q`.
    have hΦq : φ.splitCoord (φ.coord (φ.toChart q)) = 0 := by simp [φ.apply_self]
    have hΨ0 : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm 0)) = q := by
      rw [← hΦq]
      exact φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart φ.mem_source
    have hA : Tendsto (fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ s.1 • g (G s))
        (𝓝[{s | 0 < s.1}] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s ↦ s.1 * ε) (hC.mono fun s hs ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg hs.1.le,
          (hgpts _ (mem_closedBall_zero_iff.2 hs.2.2.1)).1]
      · have := (continuous_fst.mul continuous_const).tendsto'
          (0 : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ))) (0 : ℝ) (by simp)
          (f := fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ s.1 * ε)
        exact this.mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ s.2.2)
        (𝓝[{s | 0 < s.1}] 0) (𝓝 0) :=
      (continuous_snd.snd.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    have hY := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hA.prodMk_nhds hB)
    have h0 : WithLp.toLp 2 ((0, 0) : ({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) =
        0 := by
      rw [Prod.mk_zero_zero, WithLp.toLp_zero]
    rw [h0] at hY
    have hΨc := φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm (z := 0)
      (φ.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁
        (by rw [WithLp.zero_fst, norm_zero]; exact hε.le)
        (by rw [WithLp.zero_snd, norm_zero]; exact hε.le))
    have hlim := hΨc.tendsto.comp hY
    rw [hΨ0] at hlim
    refine hlim.congr' (hC.mono fun s hs ↦ ?_)
    simp only [Function.comp_apply, hs, ↓reduceIte, hΨdef]
  · -- Flowed back by `log σ`, the points are the points of the graph of `s` over `σ v`.
    have hv : Tendsto G (𝓝[{s | 0 < s.1}] 0) (𝓝[Metric.closedBall 0 δ] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hG.tendsto' _ _ (by simp [hGdef])).mono_left
        nhdsWithin_le_nhds, hC.mono fun s hs ↦ ?_⟩
      exact mem_closedBall_zero_iff.2 hs.2.2.1
    have hgc := hg.tendsto.comp hv
    have hv₂ : Tendsto (fun s : ℝ × (P × ({i // ¬φ.weight i = 1} → ℝ)) ↦ s.1 • s.2.2)
        (𝓝[{s | 0 < s.1}] 0) (𝓝 0) :=
      ((continuous_fst.smul continuous_snd.snd).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have hY := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hgc.prodMk_nhds hv₂)
    have hΨc := φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
      (z := WithLp.toLp 2 (g 0, 0)) (by rw [← hy₁]; simpa using φ.toChart.map_source hy₁φ)
    have hlim := hΨc.tendsto.comp hY
    rw [hy₁Ψ] at hlim
    refine hlim.congr' (hC.mono fun s hs ↦ ?_)
    simp only [Function.comp_apply, hs, ↓reduceIte]
    rw [← hflow s hs, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  · simp only [hs, ↓reduceIte]
    exact ⟨φ.toChart.map_target (htgt s hs),
      φ.splitCoord_coord_toChart_toChart_symm_coord_symm_splitCoord_symm (htgt s hs),
      (hgpts _ (mem_closedBall_zero_iff.2 hs.2.2.1)).1⟩

variable (hX) in
/-- **Points of an unstable manifold approaching the centre of a Morse box.** Let the orbits of
`W^u(p)` enter the box of radius `ε` of a Morse chart at `q` along the graph of `g`, continuous
at `0`, through the point `y₁` of the graph over `0`. For `σ > 0` and `v` small, flowing the
point of the graph over `σ v` for the time `-log σ` gives the point `e (σ, v)` of `W^u(p)` with
split coordinates `(σ g (σ v), v)`. As `(σ, v)` tends to `0` with `σ > 0`, these points tend to
`q`, while their orbits, at the time `log σ`, pass through points tending to `y₁`. -/
theorem exists_tendsto_toChart_symm_graph {p q y₁ : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (hδ : 0 < δ)
    {g : ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    (hg : ContinuousWithinAt g (Metric.closedBall 0 δ) 0)
    (hgpts : ∀ v ∈ Metric.closedBall 0 δ, ‖g v‖ = ε ∧
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v)))) ∈
        hX.flow.unstableSet p)
    (hy₁φ : y₁ ∈ φ.toChart.source)
    (hy₁ : φ.splitCoord (φ.coord (φ.toChart y₁)) = WithLp.toLp 2 (g 0, 0)) :
    ∃ e : ℝ × ({i // ¬φ.weight i = 1} → ℝ) → M, (∀ s, e s ∈ hX.flow.unstableSet p) ∧
      Tendsto e (𝓝[{s | 0 < s.1}] 0) (𝓝 q) ∧
      Tendsto (fun s ↦ hX.flow (Real.log s.1) (e s)) (𝓝[{s | 0 < s.1}] 0) (𝓝 y₁) ∧
      ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, e s ∈ φ.toChart.source ∧
        φ.splitCoord (φ.coord (φ.toChart (e s))) = WithLp.toLp 2 (s.1 • g (s.1 • s.2), s.2) ∧
        ‖g (s.1 • s.2)‖ = ε := by
  -- The single graph is the family over the one-point parameter space `Unit`.
  set ι : ℝ × ({i // ¬φ.weight i = 1} → ℝ) → ℝ × (Unit × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun s ↦ (s.1, ((), s.2))
  have hmem (v : Unit × ({i // ¬φ.weight i = 1} → ℝ)) :
      v ∈ Metric.closedBall 0 δ ↔ v.2 ∈ Metric.closedBall 0 δ := by
    simp [Prod.norm_def]
  have hg' : ContinuousWithinAt (fun s : Unit × ({i // ¬φ.weight i = 1} → ℝ) ↦ g s.2)
      (Metric.closedBall 0 δ) 0 :=
    ContinuousWithinAt.comp (f := Prod.snd) (x := 0) hg continuous_snd.continuousWithinAt
      fun v hv ↦ (hmem v).1 hv
  obtain ⟨e, heu, heq, hey, hes⟩ := hX.exists_tendsto_toChart_symm_graph_prod φ hφ hε hε₁ hδ hg'
    (fun s hs ↦ hgpts s.2 ((hmem s).1 hs)) hy₁φ hy₁
  have hι : Tendsto ι (𝓝[{s | 0 < s.1}] 0) (𝓝[{s | 0 < s.1}] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.prodMk (continuous_const.prodMk
      continuous_snd)).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ hs⟩
  exact ⟨e ∘ ι, fun s ↦ heu _, heq.comp hι, hey.comp hι, hι.eventually hes⟩


end IsAdaptedPseudoGradient

end TauCeti
