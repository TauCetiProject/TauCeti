/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.LeavingCoordinate
public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Gluing
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Topology.Closure
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The integral Morse boundary squares to zero

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `𝔬 : TauCeti.MorseOrientation f X` orientations of the unstable
manifolds. This file proves that the integral Morse boundary
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary` squares to zero, with coefficients in every
ring (`IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`).

By `IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_iff` this amounts to showing
that, between critical points `p` and `r`, the signs of the broken index-two trajectories
(`TauCeti.IsAdaptedPseudoGradient.brokenTrajectorySign`) sum to zero
(`IsMorseSmale.finsum_mem_brokenTrajectorySign_eq_zero`). When `ind p = ind r + 2`, record the
trajectories from `p` to `r` by their points on two levels `c₁ > c₂` separating the intermediate
critical values, as in `TauCeti.IsAdaptedPseudoGradient.morseTrajectoryPairs`. The closure of the
unbroken pairs is a compact space locally modelled on the half-line, whose endpoints are the broken
pairs (`TauCeti.Geometry.Manifold.Morse.Boundary.Differential`).

* **The compactified space is oriented.** The unbroken pairs are a copy of the level slice
  `W^u(p) ∩ W^s(r) ∩ {f = c₁}`, oriented by local coordinates
  (`IsMorseSmale.exists_isOrientingCoordinates`); pulled back to the pairs, these coordinates are
  completed at each broken pair by a coordinate read off the leaving coordinate `h` of
  `TauCeti.Geometry.Manifold.Morse.Boundary.Broken.LeavingCoordinate`. Near a broken pair of sign
  `ε`, the function `ε h` orders the arcs as their orientation does, and `h` is positive on the
  arcs and vanishes at the broken pair, so that `ε log h → -ε ∞` there and
  `TauCeti.exists_orientingCoordinate_of_tendsto_atBot` applies: the coordinate has a local
  minimum at a broken pair of sign `1` and a local maximum at a broken pair of sign `-1`
  (`IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`).
* **The oriented count.** A compact oriented space locally modelled on the half-line has as many
  endpoints where its orientation points out as where it points in
  (`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`).
  So the broken trajectories of sign `-1` are as many as those of sign `1`
  (`ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one` in the
  namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`).

The count holds within each class of a locally constant labelling of the compactified space
(`IsMorseSmale.finsum_mem_sep_brokenTrajectorySign_eq_zero_of_isLocallyConstant`), since the
oriented count holds on each of its fibres. Labelling by the homotopy classes of the paths of the
trajectories gives `∂² = 0` with local coefficients, in
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Differential`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `finsum_mem_sep_brokenTrajectorySign_eq_zero_of_isLocallyConstant`: for two separating levels,
  the signs of the broken index-two trajectories in each class of a locally constant labelling of
  the compactified space sum to zero.
* `exists_isOrientingCoordinates_closure_morseTrajectoryPairs`: the compactified space of
  index-two trajectories is oriented by coordinates with a local minimum at the broken pairs of
  sign `1` and a local maximum at those of sign `-1`.
* `ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one`:
  the broken index-two trajectories of sign `-1` are as many as those of sign `1`.
* `finsum_mem_brokenTrajectorySign_eq_zero`: the signs of the broken index-two trajectories between
  two critical points sum to zero.
* `signedMorseBoundary_comp_signedMorseBoundary`: the integral Morse boundary squares to zero, with
  coefficients in every ring.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the compactified spaces of index-two
  trajectories and the proof of `∂² = 0` over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the boundary points of a compact oriented one-manifold have signs adding up to zero).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X)

section Ends

variable {p r : criticalPoints 𝓘(ℝ, E) f}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {c₁ c₂ : ℝ}
  (hr₂ : f r < c₂) (h₂₁ : c₂ < c₁) (h₁p : c₁ < f p)
  (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Ioo (f r) (f p) → f x ∈ Ioo c₂ c₁)
include h hf hind hr₂ h₂₁ h₁p hgap

/-- A pair of the compactified space of index-two trajectories is unbroken exactly when its first
point lies on a trajectory from `p` to `r`. -/
private theorem mem_morseTrajectoryPairs_iff {w : M × M}
    (hw : w ∈ closure (hX.morseTrajectoryPairs p r c₁ c₂)) :
    w ∈ hX.morseTrajectoryPairs p r c₁ c₂ ↔
      w.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁} := by
  refine ⟨fun hwP ↦ ?_, fun hw₁ ↦ ?_⟩
  · obtain ⟨hwS, hwc, -⟩ := hX.mem_morseTrajectoryPairs.1 hwP
    exact ⟨hwS, hwc⟩
  rcases h.closure_morseTrajectoryPairs_subset hf hind hr₂ h₂₁ h₁p hgap hw with hwP | hwB
  · exact hwP
  -- A broken pair has its first point on the stable manifold of an intermediate critical point.
  obtain ⟨q, -, -, hqr, hy, -, -, -⟩ := hX.mem_morseBrokenTrajectoryPairs.1 hwB
  exact absurd hw₁.1.2 ((Flow.disjoint_stableSet (ne_of_manifoldMorseIndex_eq_add_one hqr))
    |>.notMem_of_mem_left hy.2)

/-- The unbroken pairs are recorded injectively by their first points. -/
private theorem injOn_fst :
    InjOn (fun w : closure (hX.morseTrajectoryPairs p r c₁ c₂) ↦ (w : M × M).1)
      {w | (w : M × M).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}} := by
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_morseTrajectoryPairs hr₂ (h₂₁.trans h₁p)
  intro w hw w' hw' hww'
  have hwP := (mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap w.property).2 hw
  have hw'P := (mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap w'.property).2 hw'
  have := Φ.injective (a₁ := ⟨w, hwP⟩) (a₂ := ⟨w', hw'P⟩) (Subtype.ext (by simpa [hΦ] using hww'))
  exact Subtype.ext (congrArg Subtype.val this :)

/-- The unbroken pairs are open in the compactified space. -/
private theorem isOpen_setOf_fst_mem :
    IsOpen {w : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (w : M × M).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}} := by
  convert h.isOpen_preimage_val_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap using 1
  ext w
  exact (mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap w.property).symm

omit hr₂ h₁p hgap in
/-- **The leaving coordinate at a broken pair.** Let `G z` be functions increasing along the
orientation of the level slice `S = W^u(p) ∩ W^s(r) ∩ {f = c₁}` at each of its points `z`, and `x`
the pair recording a broken trajectory `c` of sign `ε`. Some function `h₀`, a leaving coordinate
at `x`, tends to `0` at `x`, and at the unbroken pairs `v` near `x` it is positive and continuous at
`v.1`, and `ε h₀` orders `S` near `v.1` as `G v.1` does. -/
private theorem exists_leavingCoordinate {G : M → M → ℝ}
    (hG : ∀ z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁},
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ (hC : Surjective (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z))
        (e : Basis (Fin 1) ℝ
          (LinearMap.ker (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z).toLinearMap)),
        e.orientation = hX.trajectorySpaceOrientation (𝔬.chart p) (𝔬.chart r) (𝔬.orientation p)
          (𝔬.orientation r) (by omega) z hC →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (hX.unstableFrame (𝔬.chart p) z (e 0)))
    {c : criticalPoints 𝓘(ℝ, E) f × M × M} (hc : c ∈ hX.morseBrokenTrajectorySet p r) {x : M × M}
    (hxc : x = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2)) :
    ∃ h₀ : M → ℝ, Tendsto (fun v : M × M ↦ h₀ v.1) (𝓝 x) (𝓝 0) ∧
      ∀ᶠ v in 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x, 0 < h₀ v.1 ∧ ContinuousAt h₀ v.1 ∧
        ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}] v.1,
          ((hX.brokenTrajectorySign 𝔬 p r c : ℝ) * h₀ v.1 < hX.brokenTrajectorySign 𝔬 p r c * h₀ y ↔
            G v.1 v.1 < G v.1 y) ∧
          ((hX.brokenTrajectorySign 𝔬 p r c : ℝ) * h₀ y < hX.brokenTrajectorySign 𝔬 p r c * h₀ v.1 ↔
            G v.1 y < G v.1 v.1) := by
  obtain ⟨hpq, hqr, hz₁, hz₂⟩ := hX.mem_morseBrokenTrajectorySet.1 hc
  rw [mem_morseTrajectorySlice] at hz₁ hz₂
  have hqr' : (c.1 : M) ≠ r := ne_of_manifoldMorseIndex_eq_add_one hqr
  have hφq := 𝔬.coord_mfderiv_chart c.1
  -- The broken pair `x`, with its components on trajectories through `c.1`.
  have hx₁ : x.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet c.1 := by
    rw [hxc, levelPoint_def, levelPoint_def]
    exact hX.flow.isInvariant_unstableSet_inter_stableSet _ _ _ ⟨hz₁.1, hz₁.2.1⟩
  have hx₂ : x.2 ∈ hX.flow.unstableSet c.1 ∩ hX.flow.stableSet r := by
    rw [hxc, levelPoint_def, levelPoint_def]
    exact hX.flow.isInvariant_unstableSet_inter_stableSet _ _ _ ⟨hz₂.1, hz₂.2.1⟩
  have hε : hX.brokenTrajectorySign 𝔬 p r c =
      hX.trajectorySign (𝔬.chart p) (𝔬.chart c.1) (𝔬.orientation p) (𝔬.orientation c.1) hpq x.1 *
        hX.trajectorySign (𝔬.chart c.1) (𝔬.chart r) (𝔬.orientation c.1) (𝔬.orientation r) hqr
          x.2 := by
    rw [brokenTrajectorySign_of_morseIndex_eq_add_one hpq hqr, hxc, levelPoint_def, levelPoint_def,
      trajectorySign_flow (𝔬.coord_mfderiv_chart p) hφq h hf ⟨hz₁.1, hz₁.2.1⟩,
      trajectorySign_flow hφq (𝔬.coord_mfderiv_chart r) h hf ⟨hz₂.1, hz₂.2.1⟩]
  -- Times of linear flow in the chart of `c.1`, and a linear form positive on the direction in
  -- which the second component leaves `c.1`.
  obtain ⟨a, ha⟩ := (eventually_mem_linearForwardTimes hφq hx₁.2).exists
  obtain ⟨b, hb⟩ := exists_eventually_mem_linearBackwardTimes hφq hf hx₂.1
  replace hb := hb.self_of_nhds hx₂.1
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ)
    (negativeCoord_toChart_flow_neg_ne_zero hφq hf hx₂.1 (fun h' ↦
      (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hqr' hx₂).2.ne (by rw [h'])) hb)
  have hcont {y : M} (hy : hX.flow a y ∈ (𝔬.chart c.1).toChart.source) :
      ContinuousAt (fun y ↦ ℓ.toLinearMap
        ((𝔬.chart c.1).negativeCoord ((𝔬.chart c.1).toChart (hX.flow a y)))) y :=
    (ℓ.toLinearMap ∘ₗ (𝔬.chart c.1).negativeCoord).continuous_of_finiteDimensional.continuousAt.comp
      ((hX.contMDiffAt_toChart_comp_flow hy).continuousAt)
  have hsrc : ∀ᶠ v in 𝓝 x, hX.flow a v.1 ∈ (𝔬.chart c.1).toChart.source :=
    (continuous_fst.tendsto _).eventually (eventually_flow_mem_source_of_mem_linearForwardTimes ha)
  refine ⟨fun y ↦ ℓ.toLinearMap ((𝔬.chart c.1).negativeCoord ((𝔬.chart c.1).toChart
    (hX.flow a y))), ?_, ?_⟩
  · -- The leaving coordinate vanishes at `x.1`, which lies on the stable manifold of `c.1`.
    have h0 := ((hcont ((hX.mem_linearForwardTimes _).1 ha).1).comp
      (f := Prod.fst) continuous_fst.continuousAt).tendsto
    simpa [Function.comp_def, negativeCoord_toChart_flow_eq_zero_of_mem_stableSet hφq hx₁.2 ha]
      using h0
  have hord := eventually_eventually_mul_lt_iff_and_of_mvfderiv_pos
    (𝔬.coord_mfderiv_chart p) hφq (𝔬.coord_mfderiv_chart r) h hf hpq hqr h₂₁ hx₁ hx₂ ha hb
    ℓ.toLinearMap (by simp [hℓ]) (𝔬.orientation p) (𝔬.orientation c.1) (𝔬.orientation r) hG
  rw [← hε] at hord
  filter_upwards [hord, eventually_pos_negativeCoord_toChart_flow_of_tendsto_morseTrajectoryPairs
    hφq hf h₂₁ hx₁.2 hx₂ hqr' ha hb ℓ.toLinearMap (by simp [hℓ]) (w := id) nhdsWithin_le_nhds
    self_mem_nhdsWithin, nhdsWithin_le_nhds hsrc] with v hv hpos hsrc
  exact ⟨hpos, hcont hsrc, hv⟩

omit hr₂ h₁p hgap in
/-- **A function tending to `-∞` at a broken pair.** Let `G z` be functions increasing along the
orientation of the level slice `S = W^u(p) ∩ W^s(r) ∩ {f = c₁}` at each of its points `z`, and `x`
the pair recording a broken trajectory `c` of sign `ε`. Some function `κ`, the logarithm of a
leaving coordinate, tends to `-∞` along the unbroken pairs `v` tending to `x`, and near `x` it is
continuous at `v.1` and `ε κ` orders `S` near `v.1` as `G v.1` does. -/
private theorem exists_tendsto_atBot_and_eventually_mul_lt_iff {G : M → M → ℝ}
    (hG : ∀ z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁},
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ (hC : Surjective (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z))
        (e : Basis (Fin 1) ℝ
          (LinearMap.ker (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z).toLinearMap)),
        e.orientation = hX.trajectorySpaceOrientation (𝔬.chart p) (𝔬.chart r) (𝔬.orientation p)
          (𝔬.orientation r) (by omega) z hC →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (hX.unstableFrame (𝔬.chart p) z (e 0)))
    {c : criticalPoints 𝓘(ℝ, E) f × M × M} (hc : c ∈ hX.morseBrokenTrajectorySet p r) {x : M × M}
    (hxc : x = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2)) :
    ∃ κ : M → ℝ, Tendsto (fun v : M × M ↦ κ v.1) (𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x) atBot ∧
      ∀ᶠ v in 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x, ContinuousAt κ v.1 ∧
        ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}] v.1,
          ((hX.brokenTrajectorySign 𝔬 p r c : ℝ) * κ v.1 < hX.brokenTrajectorySign 𝔬 p r c * κ y ↔
            G v.1 v.1 < G v.1 y) ∧
          ((hX.brokenTrajectorySign 𝔬 p r c : ℝ) * κ y < hX.brokenTrajectorySign 𝔬 p r c * κ v.1 ↔
            G v.1 y < G v.1 v.1) := by
  obtain ⟨h₀, h0, hev⟩ := exists_leavingCoordinate h hf 𝔬 hind h₂₁ hG hc hxc
  have hεpm := h.brokenTrajectorySign_eq_one_or_eq_neg_one hf (𝔬 := 𝔬) hc
  refine ⟨fun y ↦ Real.log (h₀ y), Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, hev.mono fun _ h ↦ h.1⟩), ?_⟩
  filter_upwards [hev] with v ⟨hpos, hcont, hord⟩
  refine ⟨hcont.log hpos.ne', ?_⟩
  -- Near `v.1` the leaving coordinate stays positive, and its logarithm orders as it does.
  filter_upwards [hord, nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hpos))] with y hy hpos'
  rcases hεpm with h' | h' <;>
    simpa [h', Real.log_lt_log_iff hpos hpos', Real.log_lt_log_iff hpos' hpos] using hy

/-- Near a point of the compactified space of index-two trajectories, the other points are unbroken
pairs. -/
private theorem tendsto_val_nhdsNE (x : closure (hX.morseTrajectoryPairs p r c₁ c₂)) :
    Tendsto (↑) (𝓝[≠] x) (𝓝[hX.morseTrajectoryPairs p r c₁ c₂] (x : M × M)) := by
  have hval := tendsto_subtype_val_nhdsNE x
  -- The punctured neighbourhoods of `x` lie in the closure; near `x` it adds no point but `x`.
  refine ((tendsto_nhdsWithin_iff (s := closure _ \ {(x : M × M)})).2
    ⟨hval.mono_right nhdsWithin_le_nhds,
      (hval.eventually self_mem_nhdsWithin).mono fun w hw ↦ ⟨w.property, hw⟩⟩).mono_right ?_
  rw [sdiff_eq, nhdsWithin_inter']
  refine (inf_le_inf_right _ (nhdsWithin_closure_le_nhdsWithin_insert
    (h.finite_closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap) _)).trans ?_
  rw [← nhdsWithin_inter']
  exact nhdsWithin_mono _ fun w hw ↦ hw.1.resolve_left hw.2

/-- **A coordinate at a broken end.** Let `G z` be functions increasing along the orientation of
the level slice `S = W^u(p) ∩ W^s(r) ∩ {f = c₁}` at each of its points `z`, whose pullbacks to the
unbroken pairs are coordinates near each of them. At the pair `x` recording a broken trajectory `c`,
some coordinate `ψ`, continuous and injective near `x`, orders the compactified space near every
other nearby pair `z` as `G z.1` does, and has a local minimum at `x` if the sign of `c` is `1` and
a local maximum if it is `-1`. -/
private theorem exists_coordinate_of_mem_morseBrokenTrajectorySet {G : M → M → ℝ}
    (hG : ∀ z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁},
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ (hC : Surjective (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z))
        (e : Basis (Fin 1) ℝ
          (LinearMap.ker (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart r) z).toLinearMap)),
        e.orientation = hX.trajectorySpaceOrientation (𝔬.chart p) (𝔬.chart r) (𝔬.orientation p)
          (𝔬.orientation r) (by omega) z hC →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (hX.unstableFrame (𝔬.chart p) z (e 0)))
    {Uref : closure (hX.morseTrajectoryPairs p r c₁ c₂) →
      Set (closure (hX.morseTrajectoryPairs p r c₁ c₂))}
    (hUref : ∀ z ∈ {w : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
        (w : M × M).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}},
      IsOpen (Uref z) ∧ z ∈ Uref z ∧
        ContinuousOn (fun w : closure (hX.morseTrajectoryPairs p r c₁ c₂) ↦
          G (z : M × M).1 (w : M × M).1) (Uref z) ∧
        InjOn (fun w : closure (hX.morseTrajectoryPairs p r c₁ c₂) ↦
          G (z : M × M).1 (w : M × M).1) (Uref z))
    {c : criticalPoints 𝓘(ℝ, E) f × M × M} (hc : c ∈ hX.morseBrokenTrajectorySet p r)
    (x : closure (hX.morseTrajectoryPairs p r c₁ c₂))
    (hxc : (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2)) :
    ∃ (V : Set (closure (hX.morseTrajectoryPairs p r c₁ c₂)))
      (ψ : closure (hX.morseTrajectoryPairs p r c₁ c₂) → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x →
        (z : M × M).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁} ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × M).1 (z : M × M).1 < G (z : M × M).1 (w : M × M).1)) ∧
      (hX.brokenTrajectorySign 𝔬 p r c = 1 → IsLocalMin ψ x) ∧
      (hX.brokenTrajectorySign 𝔬 p r c = -1 → IsLocalMax ψ x) := by
  have hxB : (x : M × M) ∈ hX.morseBrokenTrajectoryPairs p r c₁ c₂ := by
    rw [hxc, ← hX.image_levelPoint_morseBrokenTrajectorySet p r hr₂ h₁p hgap]
    exact mem_image_of_mem _ hc
  have hxS : x ∉ {w : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (w : M × M).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}} := fun hx ↦
    (hX.disjoint_morseTrajectoryPairs_morseBrokenTrajectoryPairs p r c₁ c₂).notMem_of_mem_left
      ((mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap x.property).2 hx) hxB
  have hεpm := h.brokenTrajectorySign_eq_one_or_eq_neg_one hf (𝔬 := 𝔬) hc
  have hπc : Continuous fun w : closure (hX.morseTrajectoryPairs p r c₁ c₂) ↦ (w : M × M).1 :=
    continuous_fst.comp continuous_subtypeVal
  have hval := tendsto_val_nhdsNE h hf hind hr₂ h₂₁ h₁p hgap x
  obtain ⟨κ, hlim, hev⟩ := exists_tendsto_atBot_and_eventually_mul_lt_iff h hf 𝔬 hind h₂₁ hG hc
    hxc
  obtain ⟨N, hN, δ, hδ, e, he⟩ :=
    h.exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs hf x hxB
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ := exists_orientingCoordinate_of_tendsto_atBot
    (isOpen_setOf_fst_mem h hf hind hr₂ h₂₁ h₁p hgap) hxS hUref hN hδ e he
    (κ := fun w ↦ κ (w : M × M).1) (ε := (hX.brokenTrajectorySign 𝔬 p r c : ℝ)) (s := 1)
    (by rcases hεpm with h' | h' <;> simp [h']) (.inl rfl) (hnear := by
      -- Near `x`, the other points are unbroken pairs, near whose first points `ε κ` orders `S`.
      filter_upwards [eventually_nhdsWithin_iff.1 (hval.eventually
        (Filter.Eventually.and self_mem_nhdsWithin hev))]
        with w hw hwx
      obtain ⟨hwP, hwc, hwo⟩ := hw hwx
      have hwS := (mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap w.property).1 hwP
      exact ⟨hwS, ContinuousAt.comp (g := κ) hwc hπc.continuousAt,
        (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt,
          (isOpen_setOf_fst_mem h hf hind hr₂ h₂₁ h₁p hgap).mem_nhds hwS⟩).eventually hwo⟩)
    ((hlim.comp hval).congr fun _ ↦ (one_mul _).symm)
  exact ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, fun h' ↦ hmin (by simp [h']),
    fun h' ↦ hmax (by simp [h'])⟩

/-- **The compactified space of index-two trajectories is oriented.** The closure of the unbroken
pairs is oriented by coordinates (`TauCeti.IsOrientingCoordinates`) extending the orientation of
the level slice `W^u(p) ∩ W^s(r) ∩ {f = c₁}` given by `𝔬`. At the pair recording a broken
trajectory, the coordinate has a local minimum when the sign of the broken trajectory is `1` and a
local maximum when it is `-1`. -/
theorem exists_isOrientingCoordinates_closure_morseTrajectoryPairs :
    ∃ (U : closure (hX.morseTrajectoryPairs p r c₁ c₂) →
        Set (closure (hX.morseTrajectoryPairs p r c₁ c₂)))
      (φ : closure (hX.morseTrajectoryPairs p r c₁ c₂) →
        closure (hX.morseTrajectoryPairs p r c₁ c₂) → ℝ),
      IsOrientingCoordinates U φ ∧ ∀ x : closure (hX.morseTrajectoryPairs p r c₁ c₂),
        ∀ c ∈ hX.morseBrokenTrajectorySet p r,
        (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2) →
        (hX.brokenTrajectorySign 𝔬 p r c = 1 → IsLocalMin (φ x) x) ∧
        (hX.brokenTrajectorySign 𝔬 p r c = -1 → IsLocalMax (φ x) x) := by
  -- The orienting coordinates of the level slice, extended by `0` off it.
  obtain ⟨US, g, hg, hgp⟩ := exists_isOrientingCoordinates (𝔬.coord_mfderiv_chart p)
    (𝔬.coord_mfderiv_chart r) h hf (𝔬.orientation p) (𝔬.orientation r) (by omega) c₁
  classical
  set G : M → M → ℝ := fun z ↦
    if hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁} then g ⟨z, hz⟩
    else fun _ ↦ 0 with hG_def
  have hG (z : M) (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}) :
      G z = g ⟨z, hz⟩ := by
    simp only [hG_def, hz, ↓reduceDIte]
  have hgG : IsOrientingCoordinates US fun x z ↦ G x z := by
    convert hg using 3 with x z
    rw [hG x x.property]
  -- Read on the pairs, and completed by the coordinates at the broken pairs.
  obtain ⟨Uref, hUref, hcoh⟩ := exists_pullback_orientingCoordinates
    (Y := closure (hX.morseTrajectoryPairs p r c₁ c₂)) (π := fun w ↦ (w : M × M).1) hgG
    (fun x z hz ↦ by rw [hG x x.property]; exact (hgp x z hz).1.continuousAt)
    (continuous_fst.comp continuous_subtypeVal) (isOpen_setOf_fst_mem h hf hind hr₂ h₂₁ h₁p hgap)
    (injOn_fst h hf hind hr₂ h₂₁ h₁p hgap)
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_of_forall_notMem hUref hcoh
    (fun x ψ ↦ ∀ c ∈ hX.morseBrokenTrajectorySet p r,
      (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2) →
      (hX.brokenTrajectorySign 𝔬 p r c = 1 → IsLocalMin ψ x) ∧
      (hX.brokenTrajectorySign 𝔬 p r c = -1 → IsLocalMax ψ x)) fun x hx ↦ by
      -- A point off the unbroken pairs records a broken trajectory `c`.
      have hxB : (x : M × M) ∈ hX.morseBrokenTrajectoryPairs p r c₁ c₂ := by
        rw [← h.closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap]
        exact ⟨x.property, fun hxP ↦
          hx ((mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap x.property).1 hxP)⟩
      rw [← hX.image_levelPoint_morseBrokenTrajectorySet p r hr₂ h₁p hgap] at hxB
      obtain ⟨c, hc, hcx⟩ := hxB
      obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
        exists_coordinate_of_mem_morseBrokenTrajectorySet h hf 𝔬 hind hr₂ h₂₁ h₁p hgap (G := G)
          (fun z hz ↦ by
            have hz' := hgp ⟨z, hz⟩ ⟨z, hz⟩ (hg.mem _)
            rw [hG z hz]
            exact ⟨hz'.1.mdifferentiableAt (by simp), fun hC e he ↦ hz'.2 hC e he.symm⟩)
          (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hc x
          hcx.symm
      refine ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, fun c' hc' hc'x ↦ ?_⟩
      obtain rfl : c' = c :=
        hX.injOn_levelPoint_morseBrokenTrajectorySet p r c₁ c₂ hc' hc (hc'x.symm.trans hcx.symm)
      exact ⟨hmin, hmax⟩
  -- The pairs recording broken trajectories are not unbroken.
  refine ⟨U, φ, hφ, fun x c hc hxc ↦ hQ x (fun hxS ↦ ?_) c hc hxc⟩
  refine (hX.disjoint_morseTrajectoryPairs_morseBrokenTrajectoryPairs p r c₁ c₂).notMem_of_mem_left
    ((mem_morseTrajectoryPairs_iff h hf hind hr₂ h₂₁ h₁p hgap x.property).2 hxS) ?_
  rw [hxc, ← hX.image_levelPoint_morseBrokenTrajectorySet p r hr₂ h₁p hgap]
  exact mem_image_of_mem _ hc

/-- Counting the endpoints of the compactified space of index-two trajectories with a property is
counting the broken trajectories they record with a corresponding property. -/
private theorem ncard_setOf_notMem_and_eq_ncard_sep
    {Pr : closure (hX.morseTrajectoryPairs p r c₁ c₂) → Prop}
    {Ps : criticalPoints 𝓘(ℝ, E) f × M × M → Prop}
    (hiff : ∀ x : closure (hX.morseTrajectoryPairs p r c₁ c₂),
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂ →
      ∀ c ∈ hX.morseBrokenTrajectorySet p r,
      (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2) → (Pr x ↔ Ps c)) :
    {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
        (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂ ∧ Pr x}.ncard =
      {c ∈ hX.morseBrokenTrajectorySet p r | Ps c}.ncard := by
  have hB : Subtype.val '' {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂} =
      (fun c : criticalPoints 𝓘(ℝ, E) f × M × M ↦
        (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2)) '' hX.morseBrokenTrajectorySet p r := by
    rw [hX.image_levelPoint_morseBrokenTrajectorySet p r hr₂ h₁p hgap,
      ← h.closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap]
    ext m
    simp [and_comm]
  exact ncard_sep_eq Subtype.val_injective (hX.injOn_levelPoint_morseBrokenTrajectorySet p r c₁ c₂)
    hB hiff

/-- **The oriented count on two levels, in each class of a locally constant labelling.** Let `g`
be a locally constant function on the compactified space of index-two trajectories, and `ℓ` a
labelling of the broken trajectories that `g` reads off at the pairs recording them. Within each
class of `ℓ`, the broken index-two trajectories of sign `-1`, recorded by pairs where the
orientation of the compactified space points out, are as many as those of sign `1`, where it points
in. -/
private theorem ncard_sep_brokenTrajectorySign_and_eq_of_levels {α : Type*}
    {g : closure (hX.morseTrajectoryPairs p r c₁ c₂) → α} (hg : IsLocallyConstant g)
    {ℓ : criticalPoints 𝓘(ℝ, E) f × M × M → α}
    (hℓ : ∀ c ∈ hX.morseBrokenTrajectorySet p r, ∀ x : closure (hX.morseTrajectoryPairs p r c₁ c₂),
      (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2) → g x = ℓ c) (a : α) :
    {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = -1 ∧ ℓ c = a}.ncard =
      {c ∈ hX.morseBrokenTrajectorySet p r |
        hX.brokenTrajectorySign 𝔬 p r c = 1 ∧ ℓ c = a}.ncard := by
  have : CompactSpace (closure (hX.morseTrajectoryPairs p r c₁ c₂)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hdiff := h.closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap
  -- The local models of the compactified space, whose endpoints are the broken pairs.
  have hBm : ∀ x ∈ {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂},
      ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hε⟩ : closure (hX.morseTrajectoryPairs p r c₁ c₂)) = x := fun x hx ↦
    h.exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs hf x
      (hdiff ▸ ⟨x.property, hx⟩)
  have hXm : ∀ x ∉ {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂},
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := fun x hx ↦
    h.exists_nhds_homeomorph_of_mem_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap x.property
      (not_not.1 hx)
  obtain ⟨U, φ, hφ, hQ⟩ :=
    exists_isOrientingCoordinates_closure_morseTrajectoryPairs h hf 𝔬 hind hr₂ h₂₁ h₁p hgap
  have hexact := fun x hx ↦
    hφ.isLocalMax_iff_not_isLocalMin_of_forall_exists_homeomorph_Ico (Module.finrank_self ℝ) hBm
      hXm (x := x) hx
  have hsign := fun c (hc : c ∈ hX.morseBrokenTrajectorySet p r) ↦
    h.brokenTrajectorySign_eq_one_or_eq_neg_one hf (𝔬 := 𝔬) hc
  rw [← ncard_setOf_notMem_and_eq_ncard_sep h hf hind hr₂ h₂₁ h₁p hgap
      (Pr := fun x ↦ IsLocalMax (φ x) x ∧ g x = a) fun x hx c hc hxc ↦ ?_,
    ← ncard_setOf_notMem_and_eq_ncard_sep h hf hind hr₂ h₂₁ h₁p hgap
      (Pr := fun x ↦ IsLocalMin (φ x) x ∧ g x = a) fun x hx c hc hxc ↦ ?_]
  · exact
      ncard_setOf_isLocalMax_and_eq_eq_ncard_setOf_isLocalMin_and_eq_of_forall_exists_homeomorph_Ico
        (Module.finrank_self ℝ) hBm hXm hφ hg a
  · obtain ⟨hmin, hmax⟩ := hQ x c hc hxc
    rw [hℓ c hc x hxc]
    refine and_congr_left' ?_
    rcases hsign c hc with h' | h'
    · exact iff_of_true (hmin h') h'
    · exact iff_of_false ((hexact x hx).1 (hmax h')) (by rw [h']; decide)
  · obtain ⟨hmin, hmax⟩ := hQ x c hc hxc
    rw [hℓ c hc x hxc]
    refine and_congr_left' ?_
    rcases hsign c hc with h' | h'
    · exact iff_of_false ((hexact x hx).not.2 (not_not.2 (hmin h'))) (by rw [h']; decide)
    · exact iff_of_true (hmax h') h'

/-- **The oriented count on two levels.** The broken index-two trajectories of sign `-1`, recorded
by pairs where the orientation of the compactified space points out, are as many as those of
sign `1`, where it points in. -/
private theorem
    ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one_of_levels :
    {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = -1}.ncard =
      {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = 1}.ncard := by
  simpa using ncard_sep_brokenTrajectorySign_and_eq_of_levels h hf 𝔬 hind hr₂ h₂₁ h₁p hgap
    (g := fun _ ↦ ()) (IsLocallyConstant.const ()) (ℓ := fun _ ↦ ()) (fun _ _ _ _ ↦ rfl) ()

/-- **Broken index-two trajectories cancel with signs in each class of a locally constant
labelling.** Let `ind p = ind r + 2`, and let the levels `f r < c₂ < c₁ < f p` separate every
critical value strictly between `f r` and `f p` from `f r` and `f p`. Let `g` be a locally constant
function on the compactified space of trajectories from `p` to `r` recorded on these levels, the
closure of `TauCeti.IsAdaptedPseudoGradient.morseTrajectoryPairs`, and `ℓ` a labelling of the broken
trajectories that `g` reads off at the pairs recording them. Then the signs of the broken
trajectories with any given label sum to zero. With a constant labelling this is
`finsum_mem_brokenTrajectorySign_eq_zero`; labelling a broken trajectory by the homotopy class of
its path gives `∂² = 0` with local coefficients. -/
theorem finsum_mem_sep_brokenTrajectorySign_eq_zero_of_isLocallyConstant {α : Type*}
    {g : closure (hX.morseTrajectoryPairs p r c₁ c₂) → α} (hg : IsLocallyConstant g)
    {ℓ : criticalPoints 𝓘(ℝ, E) f × M × M → α}
    (hℓ : ∀ c ∈ hX.morseBrokenTrajectorySet p r, ∀ x : closure (hX.morseTrajectoryPairs p r c₁ c₂),
      (x : M × M) = (hX.levelPoint c₁ c.2.1, hX.levelPoint c₂ c.2.2) → g x = ℓ c) (a : α) :
    ∑ᶠ c ∈ {c ∈ hX.morseBrokenTrajectorySet p r | ℓ c = a}, hX.brokenTrajectorySign 𝔬 p r c =
      0 := by
  have hsep (s : ℤ) : {c ∈ {c ∈ hX.morseBrokenTrajectorySet p r | ℓ c = a} |
      hX.brokenTrajectorySign 𝔬 p r c = s} =
      {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = s ∧ ℓ c = a} := by
    ext c
    simp only [mem_ofPred_eq]
    tauto
  rw [finsum_mem_eq_ncard_sub_ncard ((h.finite_morseBrokenTrajectorySet hf p r).subset
      (sep_subset _ _)) fun c hc ↦ h.brokenTrajectorySign_eq_one_or_eq_neg_one hf hc.1,
    hsep, hsep, ncard_sep_brokenTrajectorySign_and_eq_of_levels h hf 𝔬 hind hr₂ h₂₁ h₁p hgap hg hℓ,
    sub_self]

end Ends

/-! ### The signed counts of broken trajectories vanish -/

include h hf

/-- **Broken index-two trajectories cancel with signs.** Let `X` be a Morse–Smale pseudo-gradient
adapted to a Morse function on a compact boundaryless manifold, with orientation data `𝔬`. Between
any two critical points `p` and `r`, the broken index-two trajectories of sign `-1` are as many as
those of sign `1`. When `ind p = ind r + 2` they are the endpoints of the compactified space of
trajectories from `p` to `r`, oriented by `𝔬`; the sign of a broken trajectory says whether the
orientation points into this space or out of it there, and the two kinds of endpoints are equally
many. -/
theorem ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one
    (p r : criticalPoints 𝓘(ℝ, E) f) :
    {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = -1}.ncard =
      {c ∈ hX.morseBrokenTrajectorySet p r | hX.brokenTrajectorySign 𝔬 p r c = 1}.ncard := by
  rcases (hX.morseBrokenTrajectorySet p r).eq_empty_or_nonempty with h0 | ⟨⟨q, z₁, z₂⟩, hx⟩
  · simp [h0]
  -- A broken trajectory forces `ind p = ind r + 2` and `f r < f p`.
  obtain ⟨hpq, hqr, hz₁, hz₂⟩ := hX.mem_morseBrokenTrajectorySet.1 hx
  have hlt : f r < f p :=
    (hX.value_lt_of_mem_morseTrajectorySlice (ne_of_manifoldMorseIndex_eq_add_one hqr) hz₂).trans
      (hX.value_lt_of_mem_morseTrajectorySlice (ne_of_manifoldMorseIndex_eq_add_one hpq) hz₁)
  obtain ⟨c₁, c₂, hr₂, h₂₁, h₁p, hgap⟩ := hf.exists_lt_lt_forall_mem_Ioo hlt
  exact
    ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one_of_levels
      h hf 𝔬 (by omega) hr₂ h₂₁ h₁p hgap

/-- **The signs of the broken index-two trajectories sum to zero.** Between any two critical points
of a Morse function with a Morse–Smale adapted pseudo-gradient, the signs of the broken index-two
trajectories, for any orientations of the unstable manifolds, sum to zero. -/
theorem finsum_mem_brokenTrajectorySign_eq_zero (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ x ∈ hX.morseBrokenTrajectorySet p r, hX.brokenTrajectorySign 𝔬 p r x = 0 := by
  rw [finsum_mem_eq_ncard_sub_ncard (h.finite_morseBrokenTrajectorySet hf p r)
    fun x hx ↦ h.brokenTrajectorySign_eq_one_or_eq_neg_one hf hx,
    h.ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one hf 𝔬 p r,
    sub_self]

/-- **The integral Morse boundary squares to zero.** For a Morse function on a compact
boundaryless manifold, a Morse–Smale adapted pseudo-gradient and any orientations of the unstable
manifolds, the Morse boundary with coefficients in any ring `R` satisfies `∂ ∘ ∂ = 0`. -/
theorem signedMorseBoundary_comp_signedMorseBoundary {R : Type*} [Ring R] :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 :=
  (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_iff hf).2 fun p r ↦ by
    rw [h.finsum_mem_brokenTrajectorySign_eq_zero hf 𝔬 p r, Int.cast_zero]

/-- **The integral Morse boundary squares to zero**, applied to a chain. -/
@[simp]
theorem signedMorseBoundary_signedMorseBoundary {R : Type*} [Ring R]
    (c : criticalPoints 𝓘(ℝ, E) f →₀ R) :
    hX.signedMorseBoundary 𝔬 hf R (hX.signedMorseBoundary 𝔬 hf R c) = 0 :=
  LinearMap.congr_fun (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) c

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
