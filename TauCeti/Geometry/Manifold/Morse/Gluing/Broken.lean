/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.BoxCrossing
public import TauCeti.Geometry.Manifold.Morse.Gluing.TransverseDisc
public import TauCeti.Geometry.Manifold.Morse.Stable.Gluing
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Analysis.Calculus.Morse.Gluing.Centre
import TauCeti.Analysis.Normed.Group.Lipschitz
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Data.Set.Function
import TauCeti.Analysis.Normed.Lp.ProdLp.Congr

/-!
# Gluing at a broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient field
adapted to `f` satisfying the Morse–Smale condition, and `p`, `q`, `r` critical points with
`p ≠ q` and `q ≠ r`, with no condition on their Morse indices. A broken trajectory from `p` to `r`
through `q` enters a Morse box at `q` along the stable set of `q` and leaves it along its unstable
set. This file sets up such a box and shows that every once-broken trajectory is a limit of
unbroken ones: the Morse–Smale condition gives a disc in `W^u(p)` through the entrance point and a
disc in `W^s(r)` through the exit point, transverse to the stable and unstable sets of `q` and of
the dimensions of the expanding and contracting coordinates there
(`IsMorseSmale.exists_hasStrictFDerivAt_mem_unstableSet_of_eventually_mem_stableSet_iff` and
`IsMorseSmale.exists_hasStrictFDerivAt_mem_stableSet_of_eventually_mem_unstableSet_iff`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`), and the model gluing
(`TauCeti.exists_homeomorph_closure_splitGluingPairs_of_hasStrictFDerivAt`) joins them by
trajectories from `p` to `r` converging to the broken one. These discs are in general only part of
`W^u(p)` and `W^s(r)`, so these trajectories need not contain every nearby one.

**Any transverse set.** The outgoing disc need not lie in a stable manifold. For any set `Z`
flattened near a point `y ≠ q` of `W^u(q)` by a chart of the maximal atlas and transverse to
`W^u(q)` at `y`, the flow carries `Z` to the exit face along the orbit of `y`, still flattened and
transverse there (`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_preimage_flow`), and the
same gluing produces points of `W^u(p) ∩ Z` converging to `y`, on orbits which follow the
trajectory from `p` to `q`. With `Z` the stable manifold of a second pseudo-gradient, this glues
the broken configurations of a Morse–Smale pair.

The Morse box at the break, with the transverse set carried to its exit point
(`exists_morseBox_of_broken_of_isSliceChart`), the local description of the
split coordinates near its entrance and exit points (`eventually_of_morseBox`, with its halves
`eventually_of_morseBox_entranceFace` and `eventually_of_morseBox_exitFace`) and the continuity of
reading gluing pairs back on `M` (`continuousAt_toChart_symm_of_mem_insert_splitGluingPairs`), in
the namespace `TauCeti.IsAdaptedPseudoGradient`, are also the setting of the half-open gluing
charts of `TauCeti.Geometry.Manifold.Morse.Gluing.Transverse`. So are the Morse chart with a box
at a critical point (`exists_morseChart_box`) and the crossing of the entrance face of every small
box by a trajectory into the critical point (`eventually_exists_flow_mem_entranceFace`), which
serve the case of a transverse set through the critical point.

**Round faces.** The Morse box at a break (`exists_morseBox_of_broken`) is a cube for the sup norms
of the two split coordinates. Read with Euclidean norms on the two factors instead, its faces are
round spheres, which a strictly differentiable family of exit directions can sweep out with
injective derivative; the trajectories cross them as well
(`exists_euclideanMorseBox_of_broken`). This is the first box of the gluing at a twice-broken
trajectory, in `TauCeti.Geometry.Manifold.Morse.Gluing.Corner`.

**Through the critical point.** The point `y` may also be `q` itself, for a set `Z` through `q`
transverse to `W^u(q)` there. Its orbit is then constant and never reaches the exit face; instead,
`Z` is read in the Morse box as a Lipschitz graph through the centre, and the orbits from a disc
of `W^u(p)` at the entrance face that meet it at a late time are the fixed points of a contraction
(`TauCeti.eventually_exists_splitQuadraticFlow_snd_eq`). They converge to `q` as that time grows.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_morseBox_of_broken`: a Morse box at a broken trajectory.
* `exists_euclideanMorseBox_of_broken`: the same box with round faces, its split coordinates read
  with Euclidean norms.
* `exists_morseBox_of_broken_of_isSliceChart`: a Morse box at a broken configuration ending in a
  transverse set, with that set carried by the flow to the exit point.
* `IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart`: points of `W^u(p) ∩ Z`
  accumulate at each point `y` of `W^u(q)`, `q` included, where a flattened set `Z` meets
  `W^u(q)` transversally, along orbits following a given trajectory from `p` to `q`.
* `IsMorseSmale.exists_mem_unstableSet_inter_stableSet_flow_mem`: for any indices, a trajectory
  from `p` to `r` passes through any given neighbourhoods of a point of a trajectory from `p` to
  `q` and of a point of a trajectory from `q` to `r`.
* `IsMorseSmale.mem_closure_of_mem_unstableSet_inter_stableSet`: for any indices, every broken
  trajectory recorded on two levels is a limit of unbroken ones.
* `exists_isSliceChart_preimage_flow`, `exists_isSliceChart_preimage_flow_of_stableSet`: the flow
  carries a set transverse to an unstable, respectively stable, manifold to sets transverse to it.
* `exists_graph_snd_of_isSliceChart`, `exists_graph_fst_of_isSliceChart`: in a Morse box, a set
  transverse to the stable, respectively unstable, manifold contains near a point of it a
  Lipschitz graph over the expanding, respectively contracting, factor.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The norms of the two split coordinates of a Morse chart are continuous at the points of the
chart. -/
private theorem MorseChart.continuousAt_norm_fst_and_norm_snd {q y : M} (φ : MorseChart E f q)
    (hy : y ∈ φ.toChart.source) :
    ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖) y ∧
      ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) y :=
  ⟨(WithLp.continuous_fst 2 _ _).norm.continuousAt.comp
      (φ.continuousAt_splitCoord_coord_toChart hy),
    (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
      (φ.continuousAt_splitCoord_coord_toChart hy)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Near a face of a Morse box.** Let `a` and `b` be the norms of the two split coordinates of a
Morse chart `φ`, in either order, and let `P` hold at the points of the chart in the cube of
radius `ρ > 2 ε`. At a point `y` of the chart where `a = ε` and `b = 0`, eventually
`0 < a < 2 ε`, `b < ε` and `P` holds, and the product `a b` tends to `0`. -/
private theorem MorseChart.eventually_of_boxFace {q y : M} (φ : MorseChart E f q) {ε ρ : ℝ}
    (hε : 0 < ε) (hερ : 2 * ε < ρ) {a b : M → ℝ} {P : M → Prop}
    (hab : ∀ w, max (a w) (b w) = ‖φ.coord (φ.toChart w)‖)
    (hP : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ → P w)
    (hy : y ∈ φ.toChart.source) (ha : Tendsto a (𝓝 y) (𝓝 ε)) (hb : Tendsto b (𝓝 y) (𝓝 0)) :
    (∀ᶠ w in 𝓝 y, w ∈ φ.toChart.source ∧ 0 < a w ∧ a w < 2 * ε ∧ b w < ε ∧ P w) ∧
      Tendsto (fun w ↦ a w * b w) (𝓝 y) (𝓝 0) := by
  refine ⟨?_, by simpa only [mul_zero] using ha.mul hb⟩
  filter_upwards [φ.toChart.open_source.mem_nhds hy, ha.eventually (lt_mem_nhds hε),
    ha.eventually (gt_mem_nhds (by linarith : ε < 2 * ε)), hb.eventually (gt_mem_nhds hε)]
    with w h₁ h₂ h₃ h₄
  refine ⟨h₁, h₂, h₃, h₄, hP w h₁ ?_⟩
  rw [← hab]
  exact max_lt (by linarith) (by linarith)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The coordinates `z` of a Morse chart `φ`, read as the pair `(u, v)` of their split coordinates
with Euclidean norms on the two factors and the `L²` norm on the pair: the sup norm of `z` is at
most this norm. -/
private theorem MorseChart.norm_le_norm_toLp_splitCoord {q : M} (φ : MorseChart E f q)
    (z : Fin (Module.finrank ℝ E) → ℝ) :
    ‖z‖ ≤ ‖(WithLp.toLp 2 (WithLp.toLp 2 (φ.splitCoord z).fst,
      WithLp.toLp 2 (φ.splitCoord z).snd) :
        WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
          EuclideanSpace ℝ {i // ¬φ.weight i = 1}))‖ := by
  set x : WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1}) :=
    WithLp.toLp 2 (WithLp.toLp 2 (φ.splitCoord z).fst, WithLp.toLp 2 (φ.splitCoord z).snd)
  -- Each factor of `x` has Euclidean norm at least the sup norm of the split coordinate.
  have h₁ : ‖(φ.splitCoord z).fst‖ ≤ ‖x.fst‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      simpa [x] using PiLp.norm_apply_le (WithLp.toLp 2 (φ.splitCoord z).fst) i
  have h₂ : ‖(φ.splitCoord z).snd‖ ≤ ‖x.snd‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      simpa [x] using PiLp.norm_apply_le (WithLp.toLp 2 (φ.splitCoord z).snd) i
  rw [← φ.max_norm_fst_norm_snd_splitCoord z]
  exact max_le (h₁.trans (WithLp.norm_fst_le (x := x))) (h₂.trans (WithLp.norm_snd_le (x := x)))

namespace IsAdaptedPseudoGradient

/-- **A Morse chart with a box at a critical point.** At the critical point `q` there are a Morse
chart `φ` in which `X` is linear and a radius `ρ > 0` such that the coordinates of sup norm less
than `ρ` are coordinates of points of the chart, and on the cube of radius `ρ` the stable and
unstable sets of `q` are the coordinate planes. -/
theorem exists_morseChart_box (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q : M} (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) :
    ∃ (φ : MorseChart E f q) (ρ : ℝ),
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < ρ ∧ (∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
        (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) := by
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hq
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart q hq
  have hφ' := φ.coord_mfderiv_neg hφ hnd
  -- The local descriptions of the stable and unstable sets.
  obtain ⟨ρs, hρs, hs⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  obtain ⟨ρu, hρu, hu⟩ := (hX.neg hf).exists_forall_mem_stableSet_iff (φ.neg hnd) hφ'
  simp only [MorseChart.neg_toChart, MorseChart.neg_coord, MorseChart.neg_weight, Pi.neg_apply,
    Left.neg_neg_iff, ← hX.unstableSet_eq_stableSet_neg hf] at hu
  obtain ⟨rT, hrT, hT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  refine ⟨φ, min (min ρs ρu) rT, hφ, by positivity,
    fun z hz ↦ hT z (hz.trans_le (min_le_right _ _)), fun w hw hwρ ↦ ⟨?_, ?_⟩⟩
  · exact (hs w hw (hwρ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).trans
      (by simp [funext_iff, φ.weight_ne_one_iff])
  · exact (hu w hw (hwρ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).trans
      (by simp [funext_iff, φ.weight_eq_one_iff])

/-- **A trajectory enters every small box.** Let `φ` be a Morse chart at `q` in which `X` is linear,
`a₁` a point of a trajectory from `p ≠ q` to `q`, and `L` an injective linear map on the coordinates
of `φ`, such as the identity, which reads them with the sup norm. For every small `ε > 0`, the
trajectory crosses the sphere `‖L z‖ = ε` of the coordinates `z` of `φ`. -/
private theorem eventually_exists_flow_norm_coord_eq (hX : IsAdaptedPseudoGradient f X)
    {p q a₁ : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] F) (hL : Function.Injective L)
    (hpq : p ≠ q) (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ T, hX.flow T a₁ ∈ φ.toChart.source ∧
      ‖L (φ.coord (φ.toChart (hX.flow T a₁)))‖ = ε := by
  obtain ⟨ρ, hρ, hc⟩ := hX.exists_forall_coord_flow_eq_exp_smul φ hφ
  -- A point `b` of the trajectory in the cube of radius `ρ`, where the flow contracts linearly.
  obtain ⟨t, hb, hbρ⟩ :=
    ((Flow.mem_stableSet.1 ha₁.2).eventually (φ.eventually_mem_source_norm_coord_lt hρ)).exists
  set b := hX.flow t a₁
  have hbm : b ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q :=
    hX.flow.isInvariant_unstableSet_inter_stableSet p q t ha₁
  -- Its coordinates are nonzero, since it is not the critical point.
  have hz : 0 < ‖L (φ.coord (φ.toChart b))‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have hbq := (φ.toChart_eq_zero_iff hb).1 (by simpa using hL (h.trans (map_zero L).symm))
    have := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq hbm
    rw [hbq] at this
    exact this.1.ne rfl
  -- Flow `b` to the sphere of radius `ε ≤ ‖L b‖`.
  filter_upwards [Ioc_mem_nhdsGT hz] with ε hε
  have hs : 0 ≤ Real.log (‖L (φ.coord (φ.toChart b))‖ / ε) :=
    Real.log_nonneg ((one_le_div hε.1).2 hε.2)
  obtain ⟨hy, hyc⟩ := hc b hbm.2 hb hbρ _ hs
  refine ⟨Real.log (‖L (φ.coord (φ.toChart b))‖ / ε) + t, by rwa [Flow.map_add], ?_⟩
  rw [Flow.map_add, hyc, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_neg, Real.exp_log (div_pos hz hε.1)]
  field_simp

/-- **A trajectory enters every small Morse box through its entrance face.** Let `φ` be a Morse
chart at `q` in which `X` is linear and on whose cube of radius `ρ` the stable set of `q` is the
plane where the expanding split coordinate `v` vanishes, and let `a₁` be a point of a trajectory
from `p ≠ q` to `q`. For every small `ε > 0`, the trajectory crosses the entrance face
`‖u‖ = ε, v = 0` of the box of radius `ε`. -/
theorem eventually_exists_flow_mem_entranceFace (hX : IsAdaptedPseudoGradient f X)
    {p q a₁ : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0))
    (hpq : p ≠ q) (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ T, hX.flow T a₁ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart (hX.flow T a₁)))).snd = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (hX.flow T a₁)))).fst‖ = ε := by
  filter_upwards [hX.eventually_exists_flow_norm_coord_eq φ hφ LinearMap.id Function.injective_id
    hpq ha₁, nhdsWithin_le_nhds (gt_mem_nhds hρ)] with ε ⟨T, hT, hTε⟩ hερ
  rw [LinearMap.id_apply] at hTε
  -- The crossing point lies on the stable plane, so its contracting coordinate has norm `ε`.
  have hs := (hloc _ hT (hTε ▸ hερ)).1
    (hX.flow.isInvariant_unstableSet_inter_stableSet p q T ha₁).2
  exact ⟨T, hT, hs, (φ.norm_fst_splitCoord_eq_norm_of_snd_eq_zero hs).trans hTε⟩

/-- **Crossing the spheres of a Morse chart around a break.** Let `φ` be a Morse chart at `q` in
which `X` is linear and on whose cube of radius `ρ` the stable and unstable sets of `q` are the
coordinate planes, and let `L` be a linear map on the coordinates of `φ` with `‖z‖ ≤ ‖L z‖`. For a
trajectory from `p ≠ q` to `q` through `a₁` and one from `q` to `r ≠ q` through `a₂`, there is a
radius `ε` with `2 ε < ρ` such that the first trajectory crosses the sphere `‖L z‖ = ε` on the
stable plane and the second one on the unstable plane. -/
private theorem exists_flow_mem_sphere_of_broken (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q r a₁ a₂ : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] F) (hLn : ∀ z, ‖z‖ ≤ ‖L z‖) (hpq : p ≠ q)
    (hqr : q ≠ r)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ ε T₁ T₂ : ℝ, 0 < ε ∧ 2 * ε < ρ ∧ hX.flow T₁ a₁ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart (hX.flow T₁ a₁)))).snd = 0 ∧
      ‖L (φ.coord (φ.toChart (hX.flow T₁ a₁)))‖ = ε ∧ hX.flow T₂ a₂ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart (hX.flow T₂ a₂)))).fst = 0 ∧
      ‖L (φ.coord (φ.toChart (hX.flow T₂ a₂)))‖ = ε := by
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX.mfderiv_eq_zero_of_mem_stableSet ha₁.2)
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun z hz ↦
    norm_le_zero_iff.1 ((hLn z).trans (by rw [hz, norm_zero]))
  -- Both trajectories cross every small sphere around `q`; the second one backwards, as a
  -- trajectory of `-X` from `r` to `q`.
  have h₁ := hX.eventually_exists_flow_norm_coord_eq φ hφ L hL hpq ha₁
  have h₂ := (hX.neg hf).eventually_exists_flow_norm_coord_eq (φ.neg hnd)
    (φ.coord_mfderiv_neg hφ hnd) L hL hqr.symm (a₁ := a₂)
    ⟨by rw [← hX.stableSet_eq_unstableSet_neg hf]; exact ha₂.2,
      by rw [← hX.unstableSet_eq_stableSet_neg hf]; exact ha₂.1⟩
  simp only [MorseChart.neg_toChart, MorseChart.neg_coord, hX.neg_flow hf,
    Flow.reverse_apply] at h₂
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hρ))]
      with ε hε hερ
    exact ⟨hε, by linarith⟩
  obtain ⟨ε, ⟨T₁, hy₁, hn₁⟩, ⟨T₂, hy₂, hn₂⟩, hε, hερ⟩ := (h₁.and (h₂.and hsmall)).exists
  -- The crossing points lie in the cube of radius `ρ`, where the stable and unstable sets of `q`
  -- are the coordinate planes.
  have hs := (hloc _ hy₁ ((hLn _).trans_lt (by rw [hn₁]; linarith))).1.1
    (hX.flow.isInvariant_unstableSet_inter_stableSet p q T₁ ha₁).2
  have hu := (hloc _ hy₂ ((hLn _).trans_lt (by rw [hn₂]; linarith))).2.1
    (hX.flow.isInvariant_unstableSet_inter_stableSet q r (-T₂) ha₂).1
  exact ⟨ε, T₁, -T₂, hε, hερ, hy₁, hs, hn₁, hy₂, hu, hn₂⟩

/-- **A Morse box at the middle of a broken trajectory.** For a trajectory from `p` to `q` through
`a₁` and one from `q` to `r` through `a₂`, there are a Morse chart `φ` at `q` in which `X` is
linear and a radius `ε` such that the cube of radius `2 ε` lies in the chart, the stable and
unstable sets of `q` are the coordinate planes on a cube of radius larger than `2 ε`, and the two
trajectories cross the entrance and exit faces of the box at points `y₁` and `y₂` of the
coordinate planes, on the sphere of radius `ε` of the coordinates. -/
theorem exists_morseBox_of_broken (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q r a₁ a₂ : M}
    (hpq : p ≠ q) (hqr : q ≠ r) (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ (φ : MorseChart E f q) (ε ρ T₁ T₂ : ℝ) (y₁ y₂ : M),
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < ε ∧ 2 * ε < ρ ∧ (∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
        (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
      hX.flow T₁ a₁ = y₁ ∧ hX.flow T₂ a₂ = y₂ ∧ y₁ ∈ φ.toChart.source ∧ y₂ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε ∧
      (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₂))).snd‖ = ε ∧
      ‖φ.coord (φ.toChart y₁)‖ = ε ∧ ‖φ.coord (φ.toChart y₂)‖ = ε := by
  obtain ⟨φ, ρ, hφ, hρ, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (hX.mfderiv_eq_zero_of_mem_stableSet ha₁.2)
  obtain ⟨ε, T₁, T₂, hε, hερ, hy₁, hy₁s, hn₁, hy₂, hy₂u, hn₂⟩ :=
    hX.exists_flow_mem_sphere_of_broken hf φ hφ hρ hloc LinearMap.id (fun _ ↦ le_rfl) hpq hqr
      ha₁ ha₂
  rw [LinearMap.id_apply] at hn₁ hn₂
  exact ⟨φ, ε, ρ, T₁, T₂, _, _, hφ, hε, hερ, fun z hz ↦ hT z (by linarith), hloc, rfl, rfl, hy₁,
    hy₂, hy₁s, (φ.norm_fst_splitCoord_eq_norm_of_snd_eq_zero hy₁s).trans hn₁, hy₂u,
    (φ.norm_snd_splitCoord_eq_norm_of_fst_eq_zero hy₂u).trans hn₂, hn₁, hn₂⟩

/-- **A Morse box with round faces at the middle of a broken trajectory.** A Morse box as in
`TauCeti.IsAdaptedPseudoGradient.exists_morseBox_of_broken`, with the two split coordinates of its
Morse chart `φ` read with Euclidean norms instead of sup norms: the trajectory from `p` to `q`
through `a₁` crosses the entrance face `‖u‖₂ = ε, v = 0` at `y₁`, and the trajectory from `q` to
`r` through `a₂` crosses the exit face `u = 0, ‖v‖₂ = ε` at `y₂`. These faces are round spheres in
the split coordinates, and both points lie in the cube of radius `ε`. -/
theorem exists_euclideanMorseBox_of_broken (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q r a₁ a₂ : M}
    (hpq : p ≠ q) (hqr : q ≠ r) (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ (φ : MorseChart E f q) (ε ρ T₁ T₂ : ℝ) (y₁ y₂ : M),
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < ε ∧ 2 * ε < ρ ∧ (∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
        (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
      hX.flow T₁ a₁ = y₁ ∧ hX.flow T₂ a₂ = y₂ ∧ y₁ ∈ φ.toChart.source ∧ y₂ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0 ∧
      ‖(WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart y₁))).fst :
        EuclideanSpace ℝ {i // φ.weight i = 1})‖ = ε ∧
      (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0 ∧
      ‖(WithLp.toLp 2 (φ.splitCoord (φ.coord (φ.toChart y₂))).snd :
        EuclideanSpace ℝ {i // ¬φ.weight i = 1})‖ = ε ∧
      ‖φ.coord (φ.toChart y₁)‖ ≤ ε ∧ ‖φ.coord (φ.toChart y₂)‖ ≤ ε := by
  obtain ⟨φ, ρ, hφ, hρ, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (hX.mfderiv_eq_zero_of_mem_stableSet ha₁.2)
  -- The split coordinates read with Euclidean norms on the two factors.
  let L := (φ.splitCoord.trans
    ((EuclideanSpace.equiv _ ℝ).withLpProdCongr 2 (EuclideanSpace.equiv _ ℝ)).symm.toLinearEquiv)
  have hL (z) : L z = WithLp.toLp 2 (WithLp.toLp 2 (φ.splitCoord z).fst,
      WithLp.toLp 2 (φ.splitCoord z).snd) := by
    simp [L, PiLp.continuousLinearEquiv_symm_apply]
  obtain ⟨ε, T₁, T₂, hε, hερ, hy₁, hy₁s, hn₁, hy₂, hy₂u, hn₂⟩ :=
    hX.exists_flow_mem_sphere_of_broken hf φ hφ hρ hloc L.toLinearMap
      (fun z ↦ (hL z).symm ▸ φ.norm_le_norm_toLp_splitCoord z) hpq hqr ha₁ ha₂
  have hle₁ := φ.norm_le_norm_toLp_splitCoord (φ.coord (φ.toChart (hX.flow T₁ a₁)))
  have hle₂ := φ.norm_le_norm_toLp_splitCoord (φ.coord (φ.toChart (hX.flow T₂ a₂)))
  rw [LinearEquiv.coe_toLinearMap, hL] at hn₁ hn₂
  rw [hn₁] at hle₁
  rw [hn₂] at hle₂
  -- On the coordinate planes the `L²` norm of the pair is the Euclidean norm of one factor.
  rw [hy₁s, WithLp.toLp_zero, WithLp.norm_toLp_fst] at hn₁
  rw [hy₂u, WithLp.toLp_zero, WithLp.norm_toLp_snd] at hn₂
  exact ⟨φ, ε, ρ, T₁, T₂, _, _, hφ, hε, hερ, fun z hz ↦ hT z (by linarith), hloc, rfl, rfl, hy₁,
    hy₂, hy₁s, hn₁, hy₂u, hn₂, hle₁, hle₂⟩

/-- **A Morse box near its entrance point.** Let `φ` be a Morse chart at `q` in which, on the cube
of radius `ρ > 2 ε`, the stable set of `q` is the plane `v = 0`, and let `y₁` be a point of the
entrance face `‖u‖ = ε, v = 0` of the box of radius `ε`, in the split coordinates `(u, v)` of `φ`.
Near `y₁`, `0 < ‖u‖ < 2 ε`, `‖v‖ < ε` and the stable set of `q` is the plane `v = 0`. The product
`‖u‖ ‖v‖` tends to `0` at `y₁`. -/
theorem eventually_of_morseBox_entranceFace (hX : IsAdaptedPseudoGradient f X) {q y₁ : M}
    (φ : MorseChart E f q) {ε ρ : ℝ} (hε : 0 < ε) (hερ : 2 * ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0))
    (hy₁φ : y₁ ∈ φ.toChart.source) (hy₁s : (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0)
    (hy₁ε : ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε) :
    (∀ᶠ w in 𝓝 y₁, w ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0)) ∧
    Tendsto (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) (𝓝 y₁) (𝓝 0) := by
  obtain ⟨hfst, hsnd⟩ := φ.continuousAt_norm_fst_and_norm_snd hy₁φ
  have hy₁fst := hfst.tendsto
  have hy₁snd := hsnd.tendsto
  rw [hy₁ε] at hy₁fst
  rw [hy₁s, norm_zero] at hy₁snd
  -- On the cube of radius `2 ε` the plane `v = 0` is the stable set.
  exact φ.eventually_of_boxFace hε hερ (fun _ ↦ φ.max_norm_fst_norm_snd_splitCoord _) hloc hy₁φ
    hy₁fst hy₁snd

/-- **A Morse box near its exit point.** Let `φ` be a Morse chart at `q` in which, on the cube of
radius `ρ > 2 ε`, the unstable set of `q` is the plane `u = 0`, and let `y₂` be a point of the exit
face `u = 0, ‖v‖ = ε` of the box of radius `ε`, in the split coordinates `(u, v)` of `φ`. Near
`y₂`, `0 < ‖v‖ < 2 ε`, `‖u‖ < ε` and the unstable set of `q` is the plane `u = 0`. The product
`‖u‖ ‖v‖` tends to `0` at `y₂`. -/
theorem eventually_of_morseBox_exitFace (hX : IsAdaptedPseudoGradient f X) {q y₂ : M}
    (φ : MorseChart E f q) {ε ρ : ℝ} (hε : 0 < ε) (hερ : 2 * ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    (hy₂φ : y₂ ∈ φ.toChart.source) (hy₂u : (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0)
    (hy₂ε : ‖(φ.splitCoord (φ.coord (φ.toChart y₂))).snd‖ = ε) :
    (∀ᶠ w in 𝓝 y₂, w ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < ε ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
    Tendsto (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) (𝓝 y₂) (𝓝 0) := by
  obtain ⟨hfst, hsnd⟩ := φ.continuousAt_norm_fst_and_norm_snd hy₂φ
  have hy₂fst := hfst.tendsto
  have hy₂snd := hsnd.tendsto
  rw [hy₂u, norm_zero] at hy₂fst
  rw [hy₂ε] at hy₂snd
  -- On the cube of radius `2 ε` the plane `u = 0` is the unstable set.
  obtain ⟨h, hκ⟩ := φ.eventually_of_boxFace hε hερ
    (fun _ ↦ (max_comm _ _).trans (φ.max_norm_fst_norm_snd_splitCoord _)) hloc hy₂φ hy₂snd hy₂fst
  exact ⟨h, by simpa only [mul_comm] using hκ⟩

/-- **A Morse box near its entrance and exit points.** Let `φ` be a Morse chart at `q` in which,
on the cube of radius `ρ > 2 ε`, the stable and unstable sets of `q` are the coordinate planes, and
let `y₁` be a point of the entrance face `‖u‖ = ε, v = 0` and `y₂` a point of the exit face
`u = 0, ‖v‖ = ε` of the box of radius `ε`, in the split coordinates `(u, v)` of `φ`. Near `y₁`,
`0 < ‖u‖ < 2 ε`, `‖v‖ < ε` and the stable set of `q` is the plane `v = 0`; symmetrically near `y₂`.
The product `‖u‖ ‖v‖` tends to `0` at both points. -/
theorem eventually_of_morseBox (hX : IsAdaptedPseudoGradient f X) {q y₁ y₂ : M}
    (φ : MorseChart E f q) {ε ρ : ℝ} (hε : 0 < ε) (hερ : 2 * ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    (hy₁φ : y₁ ∈ φ.toChart.source) (hy₂φ : y₂ ∈ φ.toChart.source)
    (hy₁s : (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0)
    (hy₁ε : ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε)
    (hy₂u : (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0)
    (hy₂ε : ‖(φ.splitCoord (φ.coord (φ.toChart y₂))).snd‖ = ε) :
    (∀ᶠ w in 𝓝 y₁, w ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0)) ∧
    (∀ᶠ w in 𝓝 y₂, w ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < ε ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
    Tendsto (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) (𝓝 y₁) (𝓝 0) ∧
    Tendsto (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) (𝓝 y₂) (𝓝 0) := by
  obtain ⟨h₁, hκ₁⟩ := hX.eventually_of_morseBox_entranceFace φ hε hερ
    (fun w hw hwρ ↦ (hloc w hw hwρ).1) hy₁φ hy₁s hy₁ε
  obtain ⟨h₂, hκ₂⟩ := hX.eventually_of_morseBox_exitFace φ hε hερ
    (fun w hw hwρ ↦ (hloc w hw hwρ).2) hy₂φ hy₂u hy₂ε
  exact ⟨h₁, h₂, hκ₁, hκ₂⟩

/-- **The flow through a gluing pair of a Morse box.** Let `φ` be a Morse chart at `q` in which
`X` is linear and which contains the cube of radius `2 ε`, and let `z` be a gluing pair of the box
of radius `ε` whose entrance point is the model entry point of a point `w` near the entrance face,
and whose exit point is the model exit point of a point `w'` near the exit face. Then `w` flows
to the point with the coordinates of the entrance point at its entry time, that point flows to the
point with the coordinates of the exit point at its exit time, and `w'` reaches the latter at its
own exit time. -/
theorem flow_eq_of_mem_splitGluingPairs (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε r₀ : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ}
    {k : ({i // φ.weight i = 1} → ℝ) → {i // ¬φ.weight i = 1} → ℝ}
    {z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) ×
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : z ∈ splitGluingPairs ε r₀ g k) {w w' : M} (hw : w ∈ φ.toChart.source)
    (hwf : ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε)
    (hws : ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε)
    (hwz : splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
      (φ.splitCoord (φ.coord (φ.toChart w))) = z.1)
    (hw' : w' ∈ φ.toChart.source) (hw'f : ‖(φ.splitCoord (φ.coord (φ.toChart w'))).fst‖ < ε)
    (hw's : ‖(φ.splitCoord (φ.coord (φ.toChart w'))).snd‖ < 2 * ε)
    (hw'z : splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w'))))
      (φ.splitCoord (φ.coord (φ.toChart w'))) = z.2) :
    hX.flow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w)))) w =
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.1)) ∧
      hX.flow (splitExitTime ε z.1) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.1))) =
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.2)) ∧
      hX.flow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w')))) w' =
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.2)) := by
  have h₁ := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hw hwf hws
  have h₂ := hX.flow_splitExitTime_of_norm_lt φ hφ hε hε₂ hw' hw'f hw's
  rw [hwz] at h₁
  rw [hw'z] at h₂
  obtain ⟨hsrc, -, -, hpass, -⟩ := mem_splitGluingPairs.1 hz
  refine ⟨h₁, ?_, h₂⟩
  rw [hpass]; exact hX.flow_splitExitTime φ hφ (fun z hz ↦ hε₂ z (by linarith)) hsrc

/-- **Gluing pairs of a Morse box lie on orbits from their entrance disc to their exit disc.**
Let `φ` be a Morse chart at `q` in which `X` is linear and which contains the cube of radius
`2 ε`, and let `z` be a gluing pair of the box of radius `ε` whose entrance point is the model entry
point of a point `w` near the entrance face, and whose exit point is the model exit point of a
point `w'` near the exit face. Then the orbit of `w` passes through `w'`. -/
private theorem exists_flow_eq_of_mem_splitGluingPairs (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε r₀ : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ}
    {k : ({i // φ.weight i = 1} → ℝ) → {i // ¬φ.weight i = 1} → ℝ}
    {z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) ×
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : z ∈ splitGluingPairs ε r₀ g k) {w w' : M} (hw : w ∈ φ.toChart.source)
    (hwf : ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε)
    (hws : ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε)
    (hwz : splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
      (φ.splitCoord (φ.coord (φ.toChart w))) = z.1)
    (hw' : w' ∈ φ.toChart.source) (hw'f : ‖(φ.splitCoord (φ.coord (φ.toChart w'))).fst‖ < ε)
    (hw's : ‖(φ.splitCoord (φ.coord (φ.toChart w'))).snd‖ < 2 * ε)
    (hw'z : splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w'))))
      (φ.splitCoord (φ.coord (φ.toChart w'))) = z.2) :
    ∃ τ : ℝ, hX.flow τ w = w' := by
  obtain ⟨h₁, h₃, h₂⟩ := hX.flow_eq_of_mem_splitGluingPairs φ hφ hε hε₂ hz hw hwf hws hwz hw'
    hw'f hw's hw'z
  -- Enter the box, cross it, and leave it backwards from `w'`.
  refine ⟨-splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w'))) +
    (splitExitTime ε z.1 + splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w)))), ?_⟩
  rw [Flow.map_add, Flow.map_add, h₁, h₃, ← h₂, Flow.map_neg_apply_map]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- If a Morse chart contains the cube of radius `ε`, reading pairs of split coordinates back on
`M` is continuous at the gluing pairs of the box of radius `ε`, and at the pair of coordinates of
two points of the chart. -/
theorem continuousAt_toChart_symm_of_mem_insert_splitGluingPairs {q y₁ y₂ : M}
    (φ : MorseChart E f q) {ε r₀ : ℝ} (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    (hy₁φ : y₁ ∈ φ.toChart.source) (hy₂φ : y₂ ∈ φ.toChart.source)
    {g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ}
    {k : ({i // φ.weight i = 1} → ℝ) → {i // ¬φ.weight i = 1} → ℝ}
    {z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) ×
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : z ∈ insert (φ.splitCoord (φ.coord (φ.toChart y₁)), φ.splitCoord (φ.coord (φ.toChart y₂)))
      (splitGluingPairs ε r₀ g k)) :
    ContinuousAt (fun z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) ×
        WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) ↦
      (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.1)),
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z.2)))) z := by
  have hbox₀ : ∀ w ∈ φ.toChart.source,
      φ.coord.symm (φ.splitCoord.symm (φ.splitCoord (φ.coord (φ.toChart w)))) ∈
        φ.toChart.target := fun w hw ↦ by
    simpa using φ.toChart.map_source hw
  obtain ⟨hb₁, hb₂⟩ : φ.coord.symm (φ.splitCoord.symm z.1) ∈ φ.toChart.target ∧
      φ.coord.symm (φ.splitCoord.symm z.2) ∈ φ.toChart.target := by
    rcases hz with rfl | hz
    · exact ⟨hbox₀ y₁ hy₁φ, hbox₀ y₂ hy₂φ⟩
    · obtain ⟨hsrc, -, -, hpass, -⟩ := mem_splitGluingPairs.1 hz
      have htgt := (splitPassage ε).map_source hsrc
      rw [← hpass] at htgt
      exact ⟨MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁
          (mem_splitPassage_source.1 hsrc).1.le (mem_splitPassage_source.1 hsrc).2.2,
        MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁
          (mem_splitPassage_target.1 htgt).2.2 (mem_splitPassage_target.1 htgt).1.le⟩
  exact ((φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm hb₁).comp
    continuous_fst.continuousAt).prodMk
    ((φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm hb₂).comp
      continuous_snd.continuousAt)

/-- **The flow carries a set transverse to an unstable manifold along it.** Let `Z` be a set
through a point `y` of `W^u(q)`, flattened near `y` by a chart of the maximal atlas and transverse
to `W^u(q)` at `y`. For every time `T`, the set `flow T '' Z`, written as the preimage of `Z`
under `flow (-T)`, is flattened near `flow T y` by a chart of the maximal atlas and is transverse
to `W^u(q)` there. -/
theorem exists_isSliceChart_preimage_flow (hX : IsAdaptedPseudoGradient f X) {q y : M}
    {Z : Set M} {L : Submodule ℝ E} {φZ : OpenPartialHomeomorph M E}
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (L : Set E) Z)
    (hyφZ : y ∈ φZ.source)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) y) = ⊤) (T : ℝ) :
    ∃ φ' : OpenPartialHomeomorph M E, φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ' (L : Set E) (hX.flow (-T) ⁻¹' Z) ∧ hX.flow T y ∈ φ'.source ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-T) ⁻¹' Z) (hX.flow T y)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) (hX.flow T y)) = ⊤ := by
  set G := hX.flowDiffeomorph T
  have hGy : G y = hX.flow T y := hX.flowDiffeomorph_apply T y
  refine ⟨G.symm.toHomeomorph.transOpenPartialHomeomorph φZ,
    G.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hφZ,
    isSliceChart_iff.2 fun w hw ↦ ?_, ?_, ?_⟩
  · simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
      Diffeomorph.coe_toHomeomorph, G, hX.flowDiffeomorph_symm_apply] at hw
    simp only [mem_preimage, Homeomorph.transOpenPartialHomeomorph_apply, comp_apply,
      Diffeomorph.coe_toHomeomorph, G, hX.flowDiffeomorph_symm_apply]
    exact isSliceChart_iff.1 hZ _ hw
  · simpa [G, ← Flow.map_add] using hyφZ
  -- The derivative of the time-`T` map is surjective, so it carries transversality along.
  have hG : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) G y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y) :=
    (G.mdifferentiable (by simp) y).hasMFDerivAt
  have h := hG.span_mtangentConeAt_image_sup_eq_top
    (fun v ↦ ⟨_, G.mfderiv_apply_mfderiv_symm_apply (by simp) y v⟩) htr
  rw [hGy] at h
  refine top_unique (h.symm.le.trans (sup_le_sup (Submodule.span_mono (mtangentConeAt_mono ?_ _))
    (Submodule.span_mono (mtangentConeAt_mono ?_ _))))
  · rintro _ ⟨z, hz, rfl⟩
    simpa [G, ← Flow.map_add] using hz
  · rintro _ ⟨z, hz, rfl⟩
    simpa [G] using (Flow.apply_mem_unstableSet_iff _ _).2 hz

/-- **The flow carries a set transverse to a stable manifold along it.** Let `A` be a set through a
point `a` of `W^s(q)`, flattened near `a` by a chart of the maximal atlas and transverse to
`W^s(q)` at `a`. For every time `t`, the set `flow t '' A`, written as the preimage of `A` under
`flow (-t)`, is flattened near `flow t a` by a chart of the maximal atlas and is transverse to
`W^s(q)` there. This is `exists_isSliceChart_preimage_flow` for the reversed field `-X`. -/
theorem exists_isSliceChart_preimage_flow_of_stableSet (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q a : M} {A : Set M} {L : Submodule ℝ E}
    {φA : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (L : Set E) A) (haφA : a ∈ φA.source)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤) (t : ℝ) :
    ∃ φ' : OpenPartialHomeomorph M E, φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ' (L : Set E) (hX.flow (-t) ⁻¹' A) ∧ hX.flow t a ∈ φ'.source ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-t) ⁻¹' A) (hX.flow t a)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) (hX.flow t a)) = ⊤ := by
  rw [hX.stableSet_eq_unstableSet_neg hf] at htr ⊢
  have hset : (hX.neg hf).flow (-(-t)) ⁻¹' A = hX.flow (-t) ⁻¹' A := by
    ext w
    rw [mem_preimage, mem_preimage, hX.neg_flow hf, neg_neg, Flow.reverse_apply]
  have hpt : (hX.neg hf).flow (-t) a = hX.flow t a := by
    rw [hX.neg_flow hf, Flow.reverse_apply, neg_neg]
  rw [← hset, ← hpt]
  exact (hX.neg hf).exists_isSliceChart_preimage_flow hφA hA haφA htr (-t)

/-- **A Morse box at a broken configuration into a transverse set.** Let `a₁` be a point of a
trajectory from `p` to a critical point `q ≠ p`, and `y ≠ q` a point of `W^u(q)`. Let `Z` be a set
through `y`, flattened near `y` by a chart of the maximal atlas and transverse to `W^u(q)` at `y`.
Then `y` lies on a trajectory from `q` to a critical point `r ≠ q`, and there is a Morse box at
`q`, in a Morse chart in which `X` is linear and the stable and unstable sets of `q` are the
coordinate planes, with entrance point `y₁` on the trajectory through `a₁` and exit point
`y₂ = flow T₂ y`. The image `flow (-T₂) ⁻¹' Z` of `Z` under the flow passes through `y₂`, is
flattened near `y₂` by a chart of the maximal atlas, and is transverse to `W^u(q)` there. -/
theorem exists_morseBox_of_broken_of_isSliceChart (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q a₁ y : M} {Z : Set M} (hpq : p ≠ q)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hy : y ∈ hX.flow.unstableSet q)
    (hyq : y ≠ q) {L : Submodule ℝ E} {φZ : OpenPartialHomeomorph M E}
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (L : Set E) Z)
    (hyφZ : y ∈ φZ.source) (hyZ : y ∈ Z)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) y) = ⊤) :
    ∃ (r : M) (φ : MorseChart E f q) (ε ρ T₁ T₂ : ℝ) (y₁ y₂ : M) (φ' : OpenPartialHomeomorph M E),
      q ≠ r ∧
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < ε ∧ 2 * ε < ρ ∧ (∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
        (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
      hX.flow T₁ a₁ = y₁ ∧ hX.flow T₂ y = y₂ ∧ y₁ ∈ φ.toChart.source ∧ y₂ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε ∧
      (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₂))).snd‖ = ε ∧
      y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧
      y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r ∧
      φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ' (L : Set E) (hX.flow (-T₂) ⁻¹' Z) ∧ y₂ ∈ φ'.source ∧
      y₂ ∈ hX.flow (-T₂) ⁻¹' Z ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-T₂) ⁻¹' Z) y₂) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) y₂) = ⊤ := by
  obtain ⟨r, -, hyr⟩ := hX.exists_mem_stableSet y
  have hqr : q ≠ r := by
    rintro rfl
    exact hyq (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hy, hyr⟩)
  obtain ⟨φ, ε, ρ, T₁, T₂, y₁, y₂, hφ, hε, hερ, hε₂, hloc, hT₁, hT₂, hy₁φ, hy₂φ, hy₁s, hy₁ε,
    hy₂u, hy₂ε, -, -⟩ := hX.exists_morseBox_of_broken hf hpq hqr ha₁ ⟨hy, hyr⟩
  obtain ⟨φ', hφ', hZ', hy₂φ', htr'⟩ := hX.exists_isSliceChart_preimage_flow hφZ hZ hyφZ htr T₂
  rw [hT₂] at hy₂φ' htr'
  refine ⟨r, φ, ε, ρ, T₁, T₂, y₁, y₂, φ', hqr, hφ, hε, hερ, hε₂, hloc, hT₁, hT₂, hy₁φ, hy₂φ,
    hy₁s, hy₁ε, hy₂u, hy₂ε, hT₁ ▸ hX.flow.isInvariant_unstableSet_inter_stableSet p q T₁ ha₁,
    hT₂ ▸ hX.flow.isInvariant_unstableSet_inter_stableSet q r T₂ ⟨hy, hyr⟩, hφ', hZ', hy₂φ', ?_,
    htr'⟩
  rw [mem_preimage, ← hT₂, Flow.map_neg_apply_map]
  exact hyZ

/-- **A transverse disc crosses the entrance face of a Morse box in a Lipschitz graph.** Let `φ`
be a Morse chart at `q` in which `X` is linear and whose cube of radius `2 ε` lies in the chart,
and `y₁` a point of the chart on the entrance face `‖u‖ = ε, v = 0`. Let `ψ` be a disc through the
split coordinates of `y₁`, strictly differentiable at `0` with derivative a section of the
expanding coordinate `v`, whose points near `0` lie in a set `S`. For every neighbourhood `N₁` of
`y₁` there is a Lipschitz graph `v ↦ (g v, v)` in the entrance face over a closed ball, each of
whose points is reached by the flow from a point of `S ∩ N₁`. -/
private theorem exists_lipschitzOnWith_entranceFace_graph (hX : IsAdaptedPseudoGradient f X)
    {q y₁ : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hy₁φ : y₁ ∈ φ.toChart.source) (hy₁s : (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0)
    (hy₁f : ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε) {S : Set M}
    {ψ : ({i // ¬φ.weight i = 1} → ℝ) →
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    {ψ' : ({i // ¬φ.weight i = 1} → ℝ) →L[ℝ]
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hψ : HasStrictFDerivAt ψ ψ' 0)
    (hψ' : WithLp.sndL 2 ℝ ({i // φ.weight i = 1} → ℝ) ({i // ¬φ.weight i = 1} → ℝ) ∘L ψ' =
      ContinuousLinearMap.id ℝ _)
    (hψ₀ : ψ 0 = φ.splitCoord (φ.coord (φ.toChart y₁)))
    (hψs : ∀ᶠ z in 𝓝 0, φ.coord.symm (φ.splitCoord.symm (ψ z)) ∈ φ.toChart.target ∧
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (ψ z))) ∈ S)
    {N₁ : Set M} (hN₁ : N₁ ∈ 𝓝 y₁) :
    ∃ δ > 0, ∃ (K : NNReal) (g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ),
      LipschitzOnWith K g (Metric.closedBall 0 δ) ∧ ∀ v ∈ Metric.closedBall 0 δ, ‖g v‖ = ε ∧
        ∃ u ∈ S ∩ N₁, ∃ τ : ℝ,
          hX.flow τ u =
            φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v)))) := by
  set Ψ : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) → M :=
    fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) with hΨdef
  -- Near `0`, the points of the disc lie near `y₁`, inside the box near its entrance face.
  have hΨψ : Tendsto (fun z ↦ Ψ (ψ z)) (𝓝 0) (𝓝 y₁) := by
    have hc := φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
      (z := φ.splitCoord (φ.coord (φ.toChart y₁))) (by simpa using φ.toChart.map_source hy₁φ)
    have h' := hc.tendsto.comp (hψ₀ ▸ hψ.continuousAt.tendsto)
    rwa [show φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm
      (φ.splitCoord (φ.coord (φ.toChart y₁))))) = y₁ by simp [φ.toChart.left_inv hy₁φ]] at h'
  have hψf : ∀ᶠ z in 𝓝 0, ‖(ψ z).fst‖ < 2 * ε ∧ ‖(ψ z).snd‖ < ε := by
    have h₁ : ContinuousAt (fun z ↦ ‖(ψ z).fst‖) 0 :=
      ((WithLp.continuous_fst 2 _ _).norm.continuousAt).comp hψ.continuousAt
    have h₂ : ContinuousAt (fun z ↦ ‖(ψ z).snd‖) 0 :=
      ((WithLp.continuous_snd 2 _ _).norm.continuousAt).comp hψ.continuousAt
    filter_upwards [h₁.eventually (gt_mem_nhds
        (by rw [hψ₀, hy₁f]; linarith : ‖(ψ 0).fst‖ < 2 * ε)),
      h₂.eventually (gt_mem_nhds (by rw [hψ₀, hy₁s, norm_zero]; exact hε : ‖(ψ 0).snd‖ < ε))]
      with z hz₁ hz₂
    exact ⟨hz₁, hz₂⟩
  set U' : Set ({i // ¬φ.weight i = 1} → ℝ) := {z | ‖(ψ z).fst‖ < 2 * ε ∧ ‖(ψ z).snd‖ < ε ∧
    φ.coord.symm (φ.splitCoord.symm (ψ z)) ∈ φ.toChart.target ∧ Ψ (ψ z) ∈ S ∧ Ψ (ψ z) ∈ N₁}
  have hU' : U' ∈ 𝓝 0 := (hψf.and (hψs.and (hΨψ.eventually hN₁))).mono
    fun z ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩
  have hΦy₁ : WithLp.toLp 2 ((φ.splitCoord (φ.coord (φ.toChart y₁))).fst, 0) =
      φ.splitCoord (φ.coord (φ.toChart y₁)) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hy₁s.symm))
  obtain ⟨δ, hδ, K, g, hg, -, hpts, -⟩ := exists_splitQuadraticFlow_splitEntryTime_eq_graph hψ
    (by rw [hψ']; exact ⟨.refl ℝ _, rfl⟩) (hψ₀.trans hΦy₁.symm) hy₁f hε hU'
  refine ⟨δ, hδ, K, g, hg, fun v hv ↦ ⟨(hpts v hv).1, ?_⟩⟩
  -- The point of the disc over `v` flows to the entrance point `(g v, v)` at its entry time.
  obtain ⟨-, z, ⟨hzf, hzs, hzT, hzS, hzN₁⟩, hzflow⟩ := hpts v hv
  have hΦΨ : φ.splitCoord (φ.coord (φ.toChart (Ψ (ψ z)))) = ψ z := by
    simp [hΨdef, φ.toChart.right_inv hzT]
  have hentry := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ (φ.toChart.map_target hzT)
    (by rw [hΦΨ]; exact hzf) (by rw [hΦΨ]; exact hzs)
  rw [hΦΨ, hzflow] at hentry
  exact ⟨_, ⟨hzS, hzN₁⟩, _, hentry⟩

/-- **A set transverse to the stable manifold contains a Lipschitz graph near a point of the
stable plane.** Let `φ` be a Morse chart at `q` on whose cube of radius `ρ` the stable set of `q`
is the plane where the expanding split coordinate `v` vanishes, and let `A₁` be a set through a
point `a₁` of `W^s(q)` in the cube of radius `ε < ρ`, flattened near `a₁` by a chart of the
maximal atlas and transverse to `W^s(q)` at `a₁`. Near `a₁`, `A₁` contains a Lipschitz graph
`v ↦ (g v, v)` over a closed ball of the expanding factor, read in the split coordinates, through
the split coordinates `(g 0, 0)` of `a₁`, whose contracting coordinate stays below `ε`
(`‖g v‖ < ε`). -/
theorem exists_graph_snd_of_isSliceChart (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q) {ρ ε : ℝ} (hερ : ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0))
    {a₁ : M} (ha₁φ : a₁ ∈ φ.toChart.source) (ha₁ε : ‖φ.coord (φ.toChart a₁)‖ < ε)
    (ha₁s : a₁ ∈ hX.flow.stableSet q) {A₁ : Set M} {L : Submodule ℝ E}
    {φ' : OpenPartialHomeomorph M E} (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA₁ : IsSliceChart φ' (L : Set E) A₁) (ha₁φ' : a₁ ∈ φ'.source) (ha₁A₁ : a₁ ∈ A₁)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A₁ a₁) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a₁) = ⊤) :
    ∃ δ > 0, ∃ (K : NNReal) (g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ),
      LipschitzOnWith K g (Metric.closedBall 0 δ) ∧
      WithLp.toLp 2 (g 0, 0) = φ.splitCoord (φ.coord (φ.toChart a₁)) ∧
      ∀ v ∈ Metric.closedBall 0 δ, ‖g v‖ < ε ∧
        φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v))) ∈ φ.toChart.target ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v)))) ∈ A₁ := by
  have ha₁Φ : (φ.splitCoord (φ.coord (φ.toChart a₁))).snd = 0 :=
    (hloc a₁ ha₁φ (ha₁ε.trans hερ)).1 ha₁s
  obtain ⟨ψ, ψ', hψ, hψ', hψ₀, hψs⟩ :=
    exists_hasStrictFDerivAt_splitCoord φ (pr := WithLp.sndL 2 ℝ _ _)
      (fun v ↦ ⟨WithLp.toLp 2 (0, v), rfl⟩)
      (φ.eventually_iff_of_norm_lt (P := fun w ↦ (φ.splitCoord (φ.coord w)).snd = 0) hloc ha₁φ
        (ha₁ε.trans hερ)) hφ' hA₁ ha₁φ ha₁φ' ha₁A₁ ha₁s htr
  obtain ⟨δ₀, hδ₀, K, g, hg, hg₀, hgpts⟩ :=
    exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt hψ
      (by rw [hψ']; exact ⟨.refl ℝ _, rfl⟩) (by rw [hψ₀]; exact ha₁Φ) hψs
  rw [hψ₀] at hg₀
  -- Shrink the ball so that the contracting coordinate stays below `ε`.
  obtain ⟨δ, hδ, hδs⟩ := hg.exists_closedBall_subset_and_norm_lt hδ₀ (by
    rw [hg₀]
    exact (le_max_left _ _).trans_lt ((φ.max_norm_fst_norm_snd_splitCoord _).trans_lt ha₁ε))
  refine ⟨δ, hδ, K, g, hg.mono fun v hv ↦ (hδs hv).1,
    WithLp.ofLp_injective 2 (Prod.ext (by simp [hg₀]) (by simpa using ha₁Φ.symm)),
    fun v hv ↦ ⟨(hδs hv).2, ?_⟩⟩
  obtain ⟨z, hz, hzv⟩ := hgpts v (hδs hv).1
  rw [← hzv]
  exact hz

/-- **A set transverse to the unstable manifold contains a Lipschitz graph near a point of the
unstable plane.** Let `φ` be a Morse chart at `q` on whose cube of radius `ρ` the unstable set of
`q` is the plane where the contracting split coordinate `u` vanishes, and let `Z₁` be a set through
a point `b₁` of `W^u(q)` in the cube of radius `ε < ρ`, flattened near `b₁` by a chart of the
maximal atlas and transverse to `W^u(q)` at `b₁`. Near `b₁`, `Z₁` contains a Lipschitz graph
`u ↦ (u, k u)` over a closed ball of the contracting factor, read in the split coordinates, through
the split coordinates `(0, k 0)` of `b₁`, whose expanding coordinate stays below `ε`
(`‖k u‖ < ε`). The point `b₁` may be `q`, and then `k 0 = 0`. -/
theorem exists_graph_fst_of_isSliceChart (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q) {ρ ε : ℝ} (hερ : ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {b₁ : M} (hb₁φ : b₁ ∈ φ.toChart.source) (hb₁ε : ‖φ.coord (φ.toChart b₁)‖ < ε)
    (hb₁u : b₁ ∈ hX.flow.unstableSet q) {Z₁ : Set M} {L : Submodule ℝ E}
    {φ' : OpenPartialHomeomorph M E} (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hZ₁ : IsSliceChart φ' (L : Set E) Z₁) (hb₁φ' : b₁ ∈ φ'.source) (hb₁Z₁ : b₁ ∈ Z₁)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z₁ b₁) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b₁) = ⊤) :
    ∃ η > 0, ∃ (K : NNReal) (k : ({i // φ.weight i = 1} → ℝ) → {i // ¬φ.weight i = 1} → ℝ),
      LipschitzOnWith K k (Metric.closedBall 0 η) ∧
      WithLp.toLp 2 (0, k 0) = φ.splitCoord (φ.coord (φ.toChart b₁)) ∧
      ∀ u ∈ Metric.closedBall 0 η, ‖k u‖ < ε ∧
        φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (u, k u))) ∈ φ.toChart.target ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (u, k u)))) ∈ Z₁ := by
  have hb₁Φ : (φ.splitCoord (φ.coord (φ.toChart b₁))).fst = 0 :=
    (hloc b₁ hb₁φ (hb₁ε.trans hερ)).1 hb₁u
  obtain ⟨χ, χ', hχ, hχ', hχ₀, hχs⟩ :=
    exists_hasStrictFDerivAt_splitCoord φ (pr := WithLp.fstL 2 ℝ _ _)
      (fun u ↦ ⟨WithLp.toLp 2 (u, 0), rfl⟩)
      (φ.eventually_iff_of_norm_lt (P := fun w ↦ (φ.splitCoord (φ.coord w)).fst = 0) hloc hb₁φ
        (hb₁ε.trans hερ)) hφ' hZ₁ hb₁φ hb₁φ' hb₁Z₁ hb₁u htr
  obtain ⟨η₀, hη₀, K, k, hk, hk₀, hkpts⟩ :=
    exists_lipschitzOnWith_graph_fst_of_hasStrictFDerivAt hχ
      (by rw [hχ']; exact ⟨.refl ℝ _, rfl⟩) (by rw [hχ₀]; exact hb₁Φ) hχs
  rw [hχ₀] at hk₀
  -- Shrink the ball so that the expanding coordinate stays below `ε`.
  obtain ⟨η, hη, hηs⟩ := hk.exists_closedBall_subset_and_norm_lt hη₀ (by
    rw [hk₀]
    exact (le_max_right _ _).trans_lt ((φ.max_norm_fst_norm_snd_splitCoord _).trans_lt hb₁ε))
  refine ⟨η, hη, K, k, hk.mono fun u hu ↦ (hηs hu).1,
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using hb₁Φ.symm) (by simp [hk₀])),
    fun u hu ↦ ⟨(hηs hu).2, ?_⟩⟩
  obtain ⟨z, hz, hzu⟩ := hkpts u (hηs hu).1
  rw [← hzu]
  exact hz

/-- **Gluing a broken trajectory into a transverse set through the critical point.** Let `X` be a
Morse–Smale adapted pseudo-gradient for a Morse function `f` on a compact manifold, and `a₁` a
point of a trajectory from `p` to a critical point `q ≠ p`. Let `Z` be a set through `q`, flattened
near `q` by a chart of the maximal atlas, which meets `W^u(q)` transversally at `q`. Then, for all
neighbourhoods `N₁` of `a₁` and `N` of `q`, some point of `W^u(p) ∩ Z` lies in `N` and its orbit
passes through `N₁`. -/
private theorem IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart_self
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {p q a₁ : M} {Z : Set M} (hpq : p ≠ q)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) {L : Submodule ℝ E}
    {φZ : OpenPartialHomeomorph M E} (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hZ : IsSliceChart φZ (L : Set E) Z) (hqφZ : q ∈ φZ.source) (hqZ : q ∈ Z)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z q) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) q) = ⊤)
    {N₁ N : Set M} (hN₁ : N₁ ∈ 𝓝 a₁) (hN : N ∈ 𝓝 q) :
    ∃ w ∈ hX.flow.unstableSet p ∩ Z, w ∈ N ∧ ∃ s : ℝ, hX.flow s w ∈ N₁ := by
  -- Plan: choose a Morse box at `q` with entrance point `y₁` on the trajectory through `a₁`; glue
  -- the trace of `W^u(p)` on the entrance face to the graph of `Z` through the centre of the box,
  -- where the flow is the split hyperbolic flow (`eventually_exists_splitQuadraticFlow_snd_eq`).
  have hq := hX.mfderiv_eq_zero_of_mem_stableSet ha₁.2
  obtain ⟨φ, ρ, hφ, hρ, hT, hloc⟩ := hX.exists_morseChart_box hf hq
  obtain ⟨ρd, hρd, hdisc⟩ := h.exists_hasStrictFDerivAt_mem_unstableSet hf φ hφ
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < ρ ∧ ε < ρd := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hρ)),
      nhdsWithin_le_nhds (gt_mem_nhds hρd)] with ε hε hερ hερd
    exact ⟨hε, by linarith, hερd⟩
  obtain ⟨ε, ⟨T₁, hy₁φ, hy₁s, hy₁f⟩, hε, hερ, hερd⟩ :=
    ((hX.eventually_exists_flow_mem_entranceFace φ hφ hρ (fun w hw hwρ ↦ (hloc w hw hwρ).1) hpq
      ha₁).and hsmall).exists
  have hy₁ρ : ‖φ.coord (φ.toChart (hX.flow T₁ a₁))‖ < ρd := by
    rw [← φ.norm_fst_splitCoord_eq_norm_of_snd_eq_zero hy₁s, hy₁f]
    exact hερd
  have hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hT z (by linarith)
  -- The trace of `W^u(p)` on the entrance face, from points whose orbits reach `N₁`.
  obtain ⟨ψ, ψ', hψ, hψ', hψ₀, hψs⟩ := hdisc
    (hX.flow.isInvariant_unstableSet_inter_stableSet p q T₁ ha₁) hy₁φ hy₁ρ
  have hN₁' : hX.flow (-T₁) ⁻¹' N₁ ∈ 𝓝 (hX.flow T₁ a₁) :=
    (hX.flow.continuous_toFun (-T₁)).continuousAt.preimage_mem_nhds
      (by rwa [Flow.map_neg_apply_map])
  obtain ⟨δ, hδ, Kg, g, hg, hpts⟩ := hX.exists_lipschitzOnWith_entranceFace_graph φ hφ hε
    (fun z hz ↦ hT z (by linarith)) hy₁φ hy₁s hy₁f hψ hψ' hψ₀ hψs hN₁'
  -- `Z` as a graph through the centre, and the glued orbit, which meets it near `q`.
  obtain ⟨η, hη, Kk, k, hk, hk₀, hkZ⟩ := hX.exists_graph_fst_of_isSliceChart φ (half_lt_self hρ)
    (fun w hw hwρ ↦ (hloc w hw hwρ).2) φ.mem_source (by simpa using half_pos hρ)
    (hX.mem_unstableSet_inter_stableSet_self hq).1 hφZ hZ hqφZ hqZ htr
  have hN' : (fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) ⁻¹' N ∈ 𝓝 0 :=
    (φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
      (by simpa using hε₁ 0 (by simp [hε.le]))).preimage_mem_nhds (by simpa using hN)
  obtain ⟨T, ⟨y, hy, hbox, hW, hxη, hgraph⟩, hT0⟩ :=
    ((eventually_exists_splitQuadraticFlow_snd_eq hδ hη hg (fun y hy ↦ (hpts y hy).1) hk
      (by simpa using congrArg WithLp.snd hk₀) hN').and (eventually_ge_atTop 0)).exists
  obtain ⟨-, u, ⟨hu, huN₁⟩, τ, hτ⟩ := hpts y hy
  have hcross := hX.flow_toChart_symm_splitCoord_symm φ hφ hε₁
    (w := WithLp.toLp 2 (g y, y)) (t := T) (by rwa [uIcc_of_le hT0])
  have hw : splitQuadraticFlow T (WithLp.toLp 2 (g y, y)) = WithLp.toLp 2
      ((splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst,
        k (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))).fst) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hgraph))
  refine ⟨φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm
    (splitQuadraticFlow T (WithLp.toLp 2 (g y, y))))), ⟨?_, by rw [hw]; exact (hkZ _ hxη).2.2⟩, hW,
    -T₁ + (-(T + τ)), ?_⟩
  · rw [← hcross, ← hτ, ← Flow.map_add]
    exact (Flow.apply_mem_unstableSet_iff _ _).2 hu
  · rw [← hcross, ← hτ, ← Flow.map_add, ← Flow.map_add]
    convert mem_preimage.1 huN₁ using 2
    ring

/-- **Gluing a broken trajectory into a transverse set.** Let `X` be a Morse–Smale adapted
pseudo-gradient for a Morse function `f` on a compact manifold, `a₁` a point of a trajectory from
`p` to a critical point `q ≠ p`, and `y` a point of the unstable manifold `W^u(q)`, possibly `q`
itself. Let `Z` be a set through `y`, flattened near `y` by a chart of the maximal atlas, which
meets `W^u(q)` transversally at `y`. Then, for all neighbourhoods `N₁` of `a₁` and `N` of `y`, some
point of `W^u(p) ∩ Z` lies in `N` and its orbit passes through `N₁`. So `W^u(p) ∩ Z` accumulates at
`y`, along orbits which follow the trajectory through `a₁`. For `Z` the stable manifold of a
critical point this is the gluing of a broken trajectory
(`IsMorseSmale.exists_mem_unstableSet_inter_stableSet_flow_mem`). -/
theorem IsMorseSmale.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {p q a₁ y : M} {Z : Set M} (hpq : p ≠ q)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hy : y ∈ hX.flow.unstableSet q)
    {L : Submodule ℝ E} {φZ : OpenPartialHomeomorph M E}
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (L : Set E) Z)
    (hyφZ : y ∈ φZ.source) (hyZ : y ∈ Z)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) y) = ⊤)
    {N₁ N : Set M} (hN₁ : N₁ ∈ 𝓝 a₁) (hN : N ∈ 𝓝 y) :
    ∃ w ∈ hX.flow.unstableSet p ∩ Z, w ∈ N ∧ ∃ s : ℝ, hX.flow s w ∈ N₁ := by
  rcases eq_or_ne y q with rfl | hyq
  · exact h.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart_self hf hpq ha₁ hφZ hZ hyφZ hyZ
      htr hN₁ hN
  -- Plan: choose a Morse box at `q` with entrance point `y₁` on the trajectory through `a₁` and
  -- exit point `y₂` on the orbit of `y`; glue a disc in `W^u(p)` through `y₁` to a disc through
  -- `y₂` in the image of `Z` under the flow, and flow a glued point back to `Z`.
  obtain ⟨r, φ, ε, ρ, T₁, T₂, y₁, y₂, φ', -, hφ, hε, hερ, hε₂, hloc, hT₁, hT₂, hy₁φ, hy₂φ, hy₁s,
    hy₁ε, hy₂u, hy₂ε, hy₁, ⟨hy₂, -⟩, hφ', hZ', hy₂φ', hy₂Z', htr'⟩ :=
    hX.exists_morseBox_of_broken_of_isSliceChart hf hpq ha₁ hy hyq hφZ hZ hyφZ hyZ htr
  set Φ : M → WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun w ↦ φ.splitCoord (φ.coord (φ.toChart w)) with hΦdef
  set Ψ : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) → M :=
    fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) with hΨdef
  have hΨΦ : ∀ w ∈ φ.toChart.source, Ψ (Φ w) = w := fun w hw ↦ by
    simp only [hΨdef, hΦdef, LinearEquiv.symm_apply_apply, φ.toChart.left_inv hw]
  obtain ⟨hA₁, hA₂, -, -⟩ :=
    hX.eventually_of_morseBox φ hε hερ hloc hy₁φ hy₂φ hy₁s hy₁ε hy₂u hy₂ε
  set U := {w | w ∈ φ.toChart.source ∧ ‖(Φ w).fst‖ < 2 * ε ∧ ‖(Φ w).snd‖ < ε}
  set V := {w | w ∈ φ.toChart.source ∧ ‖(Φ w).fst‖ < ε ∧ ‖(Φ w).snd‖ < 2 * ε}
  have hU : U ∈ 𝓝 y₁ := hA₁.mono fun w ⟨h₁, _, h₂, h₃, _⟩ ↦ ⟨h₁, h₂, h₃⟩
  have hV : V ∈ 𝓝 y₂ := hA₂.mono fun w ⟨h₁, _, h₂, h₃, _⟩ ↦ ⟨h₁, h₃, h₂⟩
  -- A transverse disc in `W^u(p)` through the entrance point, and one through the exit point in
  -- the image `Z'` of `Z` under the flow.
  set Z' := hX.flow (-T₂) ⁻¹' Z
  have hy₂Z : hX.flow (-T₂) y₂ = y := by
    rw [← hT₂, Flow.map_neg_apply_map]
  obtain ⟨ψ, ψ', hψ, hψ', hψ₀, hψs⟩ :=
    h.exists_hasStrictFDerivAt_mem_unstableSet_of_eventually_mem_stableSet_iff hf φ hy₁ hy₁φ
      (hA₁.mono fun w hw ↦ hw.2.2.2.2)
  obtain ⟨χ, χ', hχ, hχ', hχ₀, hχs⟩ :=
    exists_hasStrictFDerivAt_splitCoord φ (pr := WithLp.fstL 2 ℝ _ _)
      (fun u ↦ ⟨WithLp.toLp 2 (u, 0), rfl⟩) (hA₂.mono fun w hw ↦ hw.2.2.2.2) hφ' hZ' hy₂φ hy₂φ'
      hy₂Z' hy₂ htr'
  have hΦy₁ : WithLp.toLp 2 ((Φ y₁).fst, 0) = Φ y₁ :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using hy₁s.symm))
  have hΦy₂ : WithLp.toLp 2 (0, (Φ y₂).snd) = Φ y₂ :=
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using hy₂u.symm) (by simp))
  -- Near `0`, the points of the discs lie near the entrance and exit points.
  have hΨψ : Tendsto (fun z ↦ Ψ (ψ z)) (𝓝 0) (𝓝 y₁) := by
    have hc : ContinuousAt Ψ (Φ y₁) := φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
      (by simpa [hΦdef] using φ.toChart.map_source hy₁φ)
    have hψc := hψ.continuousAt.tendsto
    rw [hψ₀] at hψc
    have h := hc.tendsto.comp hψc
    rwa [hΨΦ y₁ hy₁φ] at h
  have hΨχ : Tendsto (fun z ↦ Ψ (χ z)) (𝓝 0) (𝓝 y₂) := by
    have hc : ContinuousAt Ψ (Φ y₂) := φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
      (by simpa [hΦdef] using φ.toChart.map_source hy₂φ)
    have hχc := hχ.continuousAt.tendsto
    rw [hχ₀] at hχc
    have h := hc.tendsto.comp hχc
    rwa [hΨΦ y₂ hy₂φ] at h
  -- Flowing back by `T₁` and `T₂`, points near the entrance and exit points land in `N₁` and `N`.
  have hN₁' : hX.flow (-T₁) ⁻¹' N₁ ∈ 𝓝 y₁ := by
    refine (hX.flow.continuous_toFun (-T₁)).continuousAt.preimage_mem_nhds ?_
    rwa [← hT₁, Flow.map_neg_apply_map]
  have hN' : hX.flow (-T₂) ⁻¹' N ∈ 𝓝 y₂ :=
    (hX.flow.continuous_toFun (-T₂)).continuousAt.preimage_mem_nhds (hy₂Z ▸ hN)
  set U' : Set ({i // ¬φ.weight i = 1} → ℝ) := {z | Ψ (ψ z) ∈ U ∧
    φ.coord.symm (φ.splitCoord.symm (ψ z)) ∈ φ.toChart.target ∧
    Ψ (ψ z) ∈ hX.flow.unstableSet p ∧ Ψ (ψ z) ∈ hX.flow (-T₁) ⁻¹' N₁}
  set V' : Set ({i // φ.weight i = 1} → ℝ) := {z | Ψ (χ z) ∈ V ∧
    φ.coord.symm (φ.splitCoord.symm (χ z)) ∈ φ.toChart.target ∧
    Ψ (χ z) ∈ Z' ∧ Ψ (χ z) ∈ hX.flow (-T₂) ⁻¹' N}
  have hU' : U' ∈ 𝓝 0 :=
    ((hΨψ.eventually hU).and (hψs.and (hΨψ.eventually hN₁'))).mono
      fun z ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩
  have hV' : V' ∈ 𝓝 0 :=
    ((hΨχ.eventually hV).and (hχs.and (hΨχ.eventually hN'))).mono
      fun z ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨r₀, hr₀, g, k, ⟨e, -, he₀⟩, hcl, hpairs, -⟩ :=
    exists_homeomorph_closure_splitGluingPairs_of_hasStrictFDerivAt hψ
      (by rw [hψ']; exact ⟨.refl ℝ _, rfl⟩) (hψ₀.trans hΦy₁.symm) hy₁ε hχ
      (by rw [hχ']; exact ⟨.refl ℝ _, rfl⟩) (hχ₀.trans hΦy₂.symm) hy₂ε hε hU' hV'
  rw [hΦy₁, hΦy₂] at he₀ hcl
  -- The end of the gluing arc is an unbroken gluing pair.
  have hz : (e ⟨r₀, right_mem_Icc.2 hr₀.le⟩).val ∈ splitGluingPairs ε r₀ g k :=
    e.injective.val_mem_of_subset_insert hcl.subset he₀ fun h ↦ hr₀.ne' (congrArg Subtype.val h)
  set z := (e ⟨r₀, right_mem_Icc.2 hr₀.le⟩).val
  obtain ⟨⟨z₁, ⟨⟨hw, hwf, hws⟩, hz₁, hwu, hwN₁⟩, hwz⟩,
    z₂, ⟨⟨hw', hw'f, hw's⟩, hz₂, hw'Z, hw'N⟩, hw'z⟩ := hpairs z hz
  -- The entrance-side point flows to the exit-side point, which therefore lies in `W^u(p)`.
  have hΦΨ₁ : Φ (Ψ (ψ z₁)) = ψ z₁ := by simp [hΦdef, hΨdef, φ.toChart.right_inv hz₁]
  have hΦΨ₂ : Φ (Ψ (χ z₂)) = χ z₂ := by simp [hΦdef, hΨdef, φ.toChart.right_inv hz₂]
  rw [← hΦΨ₁] at hwz
  rw [← hΦΨ₂] at hw'z
  obtain ⟨τ, hτ⟩ := hX.exists_flow_eq_of_mem_splitGluingPairs φ hφ hε hε₂ hz hw hwf hws hwz hw'
    hw'f hw's hw'z
  refine ⟨hX.flow (-T₂) (Ψ (χ z₂)), ⟨(Flow.apply_mem_unstableSet_iff _ _).2
    (hτ ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hwu), hw'Z⟩, hw'N, -T₁ + (-τ + T₂), ?_⟩
  rw [← hτ, ← Flow.map_add, ← Flow.map_add]
  convert mem_preimage.1 hwN₁ using 2
  ring

/-- **Broken trajectories of any index are limits of unbroken ones.** Let `X` be a Morse–Smale
adapted pseudo-gradient for a Morse function `f` on a compact manifold, and `p`, `q`, `r` critical
points with `p ≠ q`, with no condition on their Morse indices. For a point `a₁` of a
trajectory from `p` to `q`, a point `a₂` of a trajectory from `q` to `r`, and neighbourhoods `N₁`
of `a₁` and `N₂` of `a₂`, there is a trajectory from `p` to `r` which passes through `N₁` and,
later or earlier, through `N₂`: the broken trajectory through `a₁` and `a₂` is a limit of unbroken
trajectories in the sense of Morse theory. -/
theorem IsMorseSmale.exists_mem_unstableSet_inter_stableSet_flow_mem
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {p q r a₁ a₂ : M} (hpq : p ≠ q)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) {N₁ N₂ : Set M} (hN₁ : N₁ ∈ 𝓝 a₁)
    (hN₂ : N₂ ∈ 𝓝 a₂) :
    ∃ u ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r, ∃ s₁ s₂ : ℝ,
      hX.flow s₁ u ∈ N₁ ∧ hX.flow s₂ u ∈ N₂ := by
  -- Glue into the stable manifold of `r`, which is flattened near `a₂` and transverse to `W^u(q)`.
  obtain ⟨L, φZ, -, ha₂φZ, hφZ, hZ⟩ :=
    hX.exists_isSliceChart_stableSet (hX.mfderiv_eq_zero_of_mem_stableSet ha₂.2) ha₂.2
  obtain ⟨u, hu, hu₂, s, hs⟩ := h.exists_mem_unstableSet_inter_flow_mem_of_isSliceChart hf hpq ha₁
    ha₂.1 hφZ hZ ha₂φZ ha₂.2 (by rw [sup_comm]; exact h.span_mtangentConeAt_sup_eq_top ha₂)
    hN₁ hN₂
  exact ⟨u, hu, s, 0, hs, by rwa [Flow.map_zero_apply]⟩

/-- **Every broken trajectory is a limit of unbroken ones, on two levels.** Let `p`, `q`, `r` be
critical points with `p ≠ q` and `q ≠ r`, with no condition on their Morse indices. The pair
`(a₁, a₂)` recording a trajectory broken at `q` lies in the closure of the pairs recording the
unbroken trajectories from `p` to `r` on the same two levels. -/
theorem IsMorseSmale.mem_closure_of_mem_unstableSet_inter_stableSet
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {p q r a₁ a₂ : M} (hpq : p ≠ q) (hqr : q ≠ r)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    (a₁, a₂) ∈ closure {w : M × M | w.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∧
      f w.1 = f a₁ ∧ f w.2 = f a₂ ∧ ∃ t, hX.flow t w.1 = w.2} := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have hfa₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq ha₁
  have hfa₂ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hqr ha₂
  -- Unbroken trajectories `u n` passing through the `n`-th neighbourhoods of countable bases at
  -- `a₁` and `a₂`, and their points on the two levels.
  obtain ⟨B₁, hB₁⟩ := (𝓝 a₁).exists_antitone_basis
  obtain ⟨B₂, hB₂⟩ := (𝓝 a₂).exists_antitone_basis
  choose u hu s₁ s₂ hs₁ hs₂ using fun n ↦
    h.exists_mem_unstableSet_inter_stableSet_flow_mem hf hpq ha₁ ha₂ (hB₁.mem n) (hB₂.mem n)
  choose τ₁ hτ₁ using fun n ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet
    (hu n) (by linarith [hfa₁.1, hfa₂.1, hfa₂.2]) hfa₁.2).exists
  choose τ₂ hτ₂ using fun n ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet
    (hu n) hfa₂.1 (by linarith [hfa₁.1, hfa₁.2, hfa₂.2])).exists
  -- On each level, the points converge to the point of the component crossing it.
  have hlim₁ := hX.tendsto_flow_of_tendsto_flow_of_mem_unstableSet_inter_stableSet hpq ha₁
    (σ := 0) (by rw [Flow.map_zero_apply]) (hB₁.tendsto hs₁) hτ₁
  have hlim₂ := hX.tendsto_flow_of_tendsto_flow_of_mem_unstableSet_inter_stableSet hqr ha₂
    (σ := 0) (by rw [Flow.map_zero_apply]) (hB₂.tendsto hs₂) hτ₂
  rw [Flow.map_zero_apply] at hlim₁ hlim₂
  refine mem_closure_of_tendsto (hlim₁.prodMk_nhds hlim₂)
    (.of_forall fun n ↦ ⟨?_, hτ₁ n, hτ₂ n, τ₂ n - τ₁ n, ?_⟩)
  · exact hX.flow.isInvariant_unstableSet_inter_stableSet p r _ (hu n)
  · rw [← Flow.map_add, sub_add_cancel]

end IsAdaptedPseudoGradient

end TauCeti
