/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Analysis.Sobolev.GraphStep.LineSuperposition
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Curve
import TauCeti.Topology.Algebra.Group.Shear
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Tubes around paths in a manifold

Let `N` be a manifold modelled on `E` and let `x, y ∈ N`. A *tube* from `x` to `y` is an open
embedding of a neighbourhood of `ℝ × {0}` in `ℝ × E` into `ℝ × N`, preserving the time coordinate,
which does not depend on the time near `±∞` and sends `(s, 0)` to `(s, x)` near `-∞` and to `(s, y)`
near `+∞` (`TauCeti.IsPathTube`). It is a time-dependent chart of `N` around the path
`s ↦ (Θ (s, 0)).2`, which runs from `x` to `y`. The paths in `N` close to this path are then
described by maps `ξ : ℝ → E`, through `s ↦ (Θ (s, ξ s)).2`.

On a Hausdorff, σ-compact smooth manifold without boundary, modelled on a finite-dimensional
space, every smooth path which is constant near `-∞` and near `+∞` is the core of a tube
(`TauCeti.exists_isPathTube`). The classical construction trivializes the pullback of the tangent
bundle and applies the exponential map of a metric. Here a chart at the starting point is
transported along the path by the flow of a compactly supported time-dependent vector field having
the path as an integral curve (`TauCeti.exists_diffeomorph_apply_mk_eq`), so no metric is needed.

The change of coordinates between two tubes with the same ends is smooth, stationary near `±∞`, and
fixes the origin there (`TauCeti.IsPathTube.exists_isStationaryAtEnds_pathTubeTransition`): these
are the maps whose superposition operators act smoothly on Sobolev paths.

A tube `Θ` identifies the tangent space of `N` at `n` with `E` at each time `s` for which `(s, n)`
lies in its image, by the derivative of the fibre component of `Θ⁻¹ (s, ·)`
(`TauCeti.pathTubeTangentCoord`). The derivative in the fibre of the change of coordinates between
two tubes changes these coordinates.

## Main definitions

* `TauCeti.IsPathTube`: tubes from `x` to `y`.
* `TauCeti.pathTubeTransition`: the change of coordinates between two tubes, in the fibre `E`.
* `TauCeti.pathTubeTangentCoord`: the coordinates of tangent vectors of `N` in a tube.

## Main results

* `TauCeti.exists_isPathTube_of_diffeomorph`: a chart moved by a time-preserving diffeomorphism of
  `ℝ × N` which is stationary near `±∞`, around a smooth path in the chart, is a tube.
* `TauCeti.exists_isPathTube`: on a Hausdorff, σ-compact smooth manifold without boundary, a
  smooth path constant near `±∞` is the core of a tube.
* `TauCeti.IsPathTube.isLocalDiffeomorphAt`, `TauCeti.IsPathTube.mfderiv_apply_fst`,
  `TauCeti.IsPathTube.exists_continuousLinearEquiv_hasMFDerivAt`: a tube is a local diffeomorphism,
  its derivative preserves the time component, and its time slices have invertible derivatives.
* `TauCeti.IsPathTube.mem_target_iff_mk_max_min`,
  `TauCeti.IsPathTube.snd_symm_apply_eq_snd_symm_apply_mk_max_min`: the image of a tube and the
  fibre component of its inverse do not depend on the time near `±∞`.
* `TauCeti.IsPathTube.tendsto_symm_apply_snd_atBot`,
  `TauCeti.IsPathTube.tendsto_symm_apply_snd_atTop`: in a tube from `x` to `y`, a path
  tending to `x` at `-∞`, or to `y` at `+∞`, tends to the origin there.
* `TauCeti.IsPathTube.contDiffOn_pathTubeTransition`,
  `TauCeti.IsPathTube.exists_isStationaryAtEnds_pathTubeTransition`: the change of coordinates
  between two tubes with the same ends is smooth, stationary near `±∞`, and fixes the origin there.
* `TauCeti.IsPathTube.isInvertible_pathTubeTangentCoord`,
  `TauCeti.IsPathTube.fderiv_pathTubeTransition_apply`: the coordinates of tangent vectors in a tube
  are an isomorphism, and the change of coordinates between two tubes changes them by its derivative
  in the fibre.
* `TauCeti.IsPathTube.pathTubeTangentCoord_mfderiv_apply`: they recover a vector `w` of the fibre
  from the image of `(0, w)` under the derivative of the tube.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {x y : N}

/-- A **tube** from `x` to `y`: a smooth open embedding of a neighbourhood of `ℝ × {0}` in `ℝ × E`
into `ℝ × N` which preserves the time, does not depend on it for `s ≤ a` and for `s ≥ b`, for some
`a ≤ b`, and sends the origin of `E` to `x` at time `a` and to `y` at time `b`. -/
structure IsPathTube (J : ModelWithCorners ℝ E H) (x y : N)
    (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) : Prop where
  /-- A tube preserves the time. -/
  fst_apply {z : ℝ × E} (hz : z ∈ Θ.source) : (Θ z).1 = z.1
  /-- A tube is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) ∞ Θ Θ.source
  /-- The inverse of a tube is smooth. -/
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ Θ.symm Θ.target
  /-- A tube is defined along `ℝ × {0}`. -/
  mk_zero_mem (s : ℝ) : (s, (0 : E)) ∈ Θ.source
  /-- A tube does not depend on the time near `±∞`, and joins `x` to `y`. -/
  exists_isStationaryAtEnds : ∃ a b : ℝ, IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2) ∧
    (Θ (a, 0)).2 = x ∧ (Θ (b, 0)).2 = y

/-- The change of coordinates between two tubes, in the fibre `E`. -/
def pathTubeTransition (Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (z : ℝ × E) : E :=
  ((Θ.trans Θ'.symm) z).2

omit [NormedSpace ℝ E] in
/-- The change of coordinates between two tubes is the fibre component of `Θ'⁻¹ ∘ Θ`. -/
theorem pathTubeTransition_apply (Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (z : ℝ × E) :
    pathTubeTransition Θ Θ' z = (Θ'.symm (Θ z)).2 :=
  (rfl)

namespace IsPathTube

variable {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- A tube sends `(s, v)` to a point with time `s`. -/
theorem apply_mk (h : IsPathTube J x y Θ) {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
    Θ (s, v) = (s, (Θ (s, v)).2) :=
  Prod.ext (h.fst_apply hv) rfl

/-- The inverse of a tube sends `(s, n)` to a point with time `s`. -/
theorem symm_apply_mk (h : IsPathTube J x y Θ) {s : ℝ} {n : N} (hn : (s, n) ∈ Θ.target) :
    Θ.symm (s, n) = (s, (Θ.symm (s, n)).2) := by
  refine Prod.ext ?_ rfl
  rw [← h.fst_apply (Θ.map_target hn), Θ.right_inv hn]

/-- A tube is a local diffeomorphism at the points of its domain. -/
theorem isLocalDiffeomorphAt (h : IsPathTube J x y Θ) {z : ℝ × E} (hz : z ∈ Θ.source) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) ∞ Θ z :=
  Θ.isLocalDiffeomorphAt_of_contMDiffOn h.contMDiffOn h.contMDiffOn_symm hz

/-- The derivative of a tube preserves the time component. -/
theorem mfderiv_apply_fst (h : IsPathTube J x y Θ) {z : ℝ × E} (hz : z ∈ Θ.source)
    (w : ℝ × E) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ z w).1 = w.1 := by
  have hfst : (fun q ↦ (Θ q).1) =ᶠ[𝓝 z] Prod.fst := by
    filter_upwards [Θ.open_source.mem_nhds hz] with q hq using h.fst_apply hq
  exact (((h.isLocalDiffeomorphAt hz).mdifferentiableAt (by simp)).mfderiv_fst_apply w).symm.trans
    ((DFunLike.congr_fun hfst.mfderiv_eq w).trans (mfderiv_fst_apply z w))

/-- The time slice `w ↦ (Θ (s, w)).2` of a tube has an invertible derivative. -/
theorem exists_continuousLinearEquiv_hasMFDerivAt (h : IsPathTube J x y Θ) {s : ℝ} {v : E}
    (hv : (s, v) ∈ Θ.source) : ∃ e : E ≃L[ℝ] E,
      HasMFDerivAt 𝓘(ℝ, E) J (fun w ↦ (Θ (s, w)).2) v (e : E →L[ℝ] E) := by
  -- The slice is an open partial homeomorphism, smooth in both directions.
  have hfst : ∀ q ∈ Θ.source, (Θ q).1 = q.1 := fun _ hq ↦ h.fst_apply hq
  have hσ : ContMDiffOn 𝓘(ℝ, E) J ∞ (Θ.slice hfst s) (Θ.slice hfst s).source :=
    (contMDiff_snd.comp_contMDiffOn (h.contMDiffOn.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun _ hw ↦ (Θ.mem_slice_source hfst s).1 hw)).congr fun w _ ↦ Θ.slice_apply hfst s w
  have hσ' : ContMDiffOn J 𝓘(ℝ, E) ∞ (Θ.slice hfst s).symm (Θ.slice hfst s).target :=
    (contMDiff_snd.comp_contMDiffOn (h.contMDiffOn_symm.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun _ hn ↦ (Θ.mem_slice_target hfst s).1 hn)).congr fun n _ ↦ Θ.slice_symm_apply hfst s n
  have hloc := (Θ.slice hfst s).isLocalDiffeomorphAt_of_contMDiffOn hσ hσ'
    ((Θ.mem_slice_source hfst s).2 hv)
  rw [show ⇑(Θ.slice hfst s) = fun w ↦ (Θ (s, w)).2 from funext (Θ.slice_apply hfst s)] at hloc
  exact ⟨hloc.mfderivToContinuousLinearEquiv (by simp),
    (hloc.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
      (hloc.mfderivToContinuousLinearEquiv_coe (by simp)).symm⟩

/-- The domain of the change of coordinates `Θ'⁻¹ ∘ Θ` from a tube `Θ`, read in coordinates. -/
theorem mk_mem_trans_symm_source_iff (h : IsPathTube J x y Θ) {s : ℝ} {v : E} :
    (s, v) ∈ (Θ.trans Θ'.symm).source ↔ (s, v) ∈ Θ.source ∧ (s, (Θ (s, v)).2) ∈ Θ'.target := by
  rw [Θ.trans_source, Θ'.symm_source, mem_inter_iff, mem_preimage]
  exact and_congr_right fun hv ↦ by rw [← h.apply_mk hv]

/-- A point of the images of two tubes is read in the first tube at a point of the domain of the
change of coordinates to the second. -/
theorem mk_snd_symm_mem_trans_symm_source (h : IsPathTube J x y Θ) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) (hn' : (s, n) ∈ Θ'.target) :
    (s, (Θ.symm (s, n)).2) ∈ (Θ.trans Θ'.symm).source := by
  rw [← h.symm_apply_mk hn, Θ.trans_source, Θ'.symm_source]
  exact ⟨Θ.map_target hn, by rwa [mem_preimage, Θ.right_inv hn]⟩

/-- The change of coordinates between two tubes preserves the time. -/
theorem trans_symm_apply_mk (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') {s : ℝ} {v : E}
    (hv : (s, v) ∈ (Θ.trans Θ'.symm).source) :
    (Θ.trans Θ'.symm) (s, v) = (s, pathTubeTransition Θ Θ' (s, v)) := by
  rw [h.mk_mem_trans_symm_source_iff] at hv
  rw [pathTubeTransition, OpenPartialHomeomorph.trans_apply, h.apply_mk hv.1]
  exact h'.symm_apply_mk hv.2

/-- The change of coordinates between two tubes is smooth. -/
theorem contDiffOn_pathTubeTransition (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') :
    ContDiffOn ℝ ∞ (pathTubeTransition Θ Θ') (Θ.trans Θ'.symm).source := by
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (pathTubeTransition Θ Θ')
      (Θ.trans Θ'.symm).source :=
    contMDiff_snd.comp_contMDiffOn (h'.contMDiffOn_symm.comp
      (h.contMDiffOn.mono fun z hz ↦ hz.1) fun z hz ↦ hz.2)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at hc

/-- At two times with the same truncation to `[a, b]`, where the tube is stationary past `a` and
`b`, the image of the tube has the same slice and the inverse of the tube the same fibre
component. -/
private theorem mem_target_and_snd_symm_apply_eq_of_clamp_eq (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s t : ℝ} {n : N}
    (hst : max a (min b s) = max a (min b t)) (hn : (s, n) ∈ Θ.target) :
    (t, n) ∈ Θ.target ∧ (Θ.symm (t, n)).2 = (Θ.symm (s, n)).2 := by
  set v := (Θ.symm (s, n)).2
  have hsv : Θ.symm (s, n) = (s, v) := h.symm_apply_mk hn
  have hmem : (s, v) ∈ Θ.source := hsv ▸ Θ.map_target hn
  have hmem' : (t, v) ∈ Θ.source := (hs.mk_mem_iff_of_clamp_eq hst v).1 hmem
  have hval : Θ (t, v) = (t, n) := by
    rw [h.apply_mk hmem', ← hs.apply_mk_of_clamp_eq hst hmem, ← hsv, Θ.right_inv hn]
  exact ⟨hval ▸ Θ.map_source hmem', by rw [← hval, Θ.left_inv hmem']⟩

/-- The slices of the image of a tube are constant near `±∞`: they are unchanged when the time is
truncated to an interval `[a, b]` past which the tube is stationary. -/
theorem mem_target_iff_mk_max_min (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) (s : ℝ) (n : N) :
    (s, n) ∈ Θ.target ↔ (max a (min b s), n) ∈ Θ.target := by
  have hidem : max a (min b s) = max a (min b (max a (min b s))) := by have := hs.le; grind
  exact ⟨fun hn ↦ (h.mem_target_and_snd_symm_apply_eq_of_clamp_eq hs hidem hn).1,
    fun hn ↦ (h.mem_target_and_snd_symm_apply_eq_of_clamp_eq hs hidem.symm hn).1⟩

/-- The fibre component of the inverse of a tube does not depend on the time near `±∞`: it is
unchanged when the time is truncated to an interval `[a, b]` past which the tube is stationary. -/
theorem snd_symm_apply_eq_snd_symm_apply_mk_max_min (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) : (Θ.symm (s, n)).2 = (Θ.symm (max a (min b s), n)).2 := by
  have hidem : max a (min b s) = max a (min b (max a (min b s))) := by have := hs.le; grind
  exact (h.mem_target_and_snd_symm_apply_eq_of_clamp_eq hs hidem hn).2.symm

/-- The times past which a tube is stationary can be taken as large as wished, and at these times
the tube sends the origin to its two ends. -/
theorem exists_forall_isStationaryAtEnds (h : IsPathTube J x y Θ) :
    ∃ a b : ℝ, ∀ a' ≤ a, ∀ b', b ≤ b' → IsStationaryAtEnds a' b' Θ.source (fun z ↦ (Θ z).2) ∧
      Θ (a', 0) = (a', x) ∧ Θ (b', 0) = (b', y) := by
  obtain ⟨a, b, hs, hx, hy⟩ := h.exists_isStationaryAtEnds
  refine ⟨a, b, fun a' ha b' hb ↦ ⟨hs.mono ha hb, ?_, ?_⟩⟩
  · rw [h.apply_mk (h.mk_zero_mem a'), hs.apply_mk (h.mk_zero_mem a'),
      min_eq_right (ha.trans hs.le), max_eq_left ha, hx]
  · rw [h.apply_mk (h.mk_zero_mem b'), hs.apply_mk (h.mk_zero_mem b'),
      min_eq_left hb, max_eq_right hs.le, hy]

/-- Let the truncation of the time to the interval where a tube varies be eventually equal to `c`,
and let the tube send `(c, 0)` to `(c, n)`. Then a path in the tube tending to `n` tends to the
origin in the coordinates of the tube. -/
private theorem tendsto_symm_apply_snd (h : IsPathTube J x y Θ) {β : ℝ → N} {a b c : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {l : Filter ℝ}
    (hl : ∀ᶠ s in l, max a (min b s) = c) {n : N} (hc : Θ (c, 0) = (c, n))
    (hβ : ∀ᶠ s in l, (s, β s) ∈ Θ.target) (hn : Tendsto β l (𝓝 n)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) l (𝓝 0) := by
  have hmem : (c, n) ∈ Θ.target := hc ▸ Θ.map_source (h.mk_zero_mem c)
  have hlim : Tendsto (fun s ↦ (Θ.symm (c, β s)).2) l (𝓝 0) := by
    have h₀ : (Θ.symm (c, n)).2 = 0 := by rw [← hc, Θ.left_inv (h.mk_zero_mem c)]
    rw [← h₀]
    exact (continuousAt_snd.comp (Θ.symm.continuousAt hmem)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hn)
  refine hlim.congr' ?_
  filter_upwards [hl, hβ] with s hsc hsβ
  exact hsc ▸ (h.snd_symm_apply_eq_snd_symm_apply_mk_max_min hs hsβ).symm

/-- In a tube from `x` to `y`, a path tending to `x` at `-∞` tends to the origin at `-∞`. -/
theorem tendsto_symm_apply_snd_atBot (h : IsPathTube J x y Θ) {β : ℝ → N}
    (hβ : ∀ᶠ s in atBot, (s, β s) ∈ Θ.target) (hx : Tendsto β atBot (𝓝 x)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) atBot (𝓝 0) := by
  obtain ⟨a, b, hab⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨hs, ha, -⟩ := hab a le_rfl b le_rfl
  refine h.tendsto_symm_apply_snd hs ?_ ha hβ hx
  filter_upwards [eventually_le_atBot a] with s hsa
  rw [min_eq_right (hsa.trans hs.le), max_eq_left hsa]

/-- In a tube from `x` to `y`, a path tending to `y` at `+∞` tends to the origin at `+∞`. -/
theorem tendsto_symm_apply_snd_atTop (h : IsPathTube J x y Θ) {β : ℝ → N}
    (hβ : ∀ᶠ s in atTop, (s, β s) ∈ Θ.target) (hy : Tendsto β atTop (𝓝 y)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) atTop (𝓝 0) := by
  obtain ⟨a, b, hab⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨hs, -, hb⟩ := hab a le_rfl b le_rfl
  refine h.tendsto_symm_apply_snd hs ?_ hb hβ hy
  filter_upwards [eventually_ge_atTop b] with s hsb
  rw [min_eq_left hsb, max_eq_right hs.le]

/-- **The change of coordinates between two tubes with the same ends is stationary near `±∞`**, and
it fixes the origin there. -/
theorem exists_isStationaryAtEnds_pathTubeTransition (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') :
    ∃ a b : ℝ, IsStationaryAtEnds a b (Θ.trans Θ'.symm).source (pathTubeTransition Θ Θ') ∧
      pathTubeTransition Θ Θ' (a, 0) = 0 ∧ pathTubeTransition Θ Θ' (b, 0) = 0 := by
  obtain ⟨a₁, b₁, h₁⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨a₂, b₂, h₂⟩ := h'.exists_forall_isStationaryAtEnds
  obtain ⟨hs, hx, hy⟩ := h₁ (min a₁ a₂) (min_le_left _ _) (max b₁ b₂) (le_max_left _ _)
  obtain ⟨hs', hx', hy'⟩ := h₂ (min a₁ a₂) (min_le_right _ _) (max b₁ b₂) (le_max_right _ _)
  set a := min a₁ a₂
  set b := max b₁ b₂
  -- At the two ends the origin is sent to the common end point of the tubes.
  have hend {c : ℝ} {n : N} (hc : Θ (c, 0) = (c, n)) (hc' : Θ' (c, 0) = (c, n)) :
      (c, (0 : E)) ∈ (Θ.trans Θ'.symm).source ∧ pathTubeTransition Θ Θ' (c, 0) = 0 := by
    constructor
    · refine h.mk_mem_trans_symm_source_iff.2 ⟨h.mk_zero_mem c, ?_⟩
      rw [hc, ← hc']
      exact Θ'.map_source (h'.mk_zero_mem c)
    · rw [pathTubeTransition, OpenPartialHomeomorph.trans_apply, hc, ← hc',
        Θ'.left_inv (h'.mk_zero_mem c)]
  have hval {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
      Θ (max a (min b s), v) = (max a (min b s), (Θ (s, v)).2) := by
    rw [h.apply_mk ((hs.mk_mem_iff s v).1 hv), ← hs.apply_mk hv]
  refine ⟨a, b, ⟨hs.le, fun s v ↦ ?_, fun {s v} hv ↦ ?_, (hend hx hx').1, (hend hy hy').1⟩,
    (hend hx hx').2, (hend hy hy').2⟩
  · rw [h.mk_mem_trans_symm_source_iff, h.mk_mem_trans_symm_source_iff, ← hs.mk_mem_iff]
    refine and_congr_right fun hv ↦ ?_
    rw [hval hv]
    exact h'.mem_target_iff_mk_max_min hs' s _
  · rw [h.mk_mem_trans_symm_source_iff] at hv
    simp only [pathTubeTransition, OpenPartialHomeomorph.trans_apply]
    rw [hval hv.1, h.apply_mk hv.1]
    exact h'.snd_symm_apply_eq_snd_symm_apply_mk_max_min hs' hv.2

end IsPathTube

/-! ### Coordinates of tangent vectors in a tube -/

/-- The coordinates in a tube `Θ`, at time `s`, of the tangent vectors at `n`: the derivative at `n`
of the fibre component of `Θ⁻¹ (s, ·)`. -/
def pathTubeTangentCoord (J : ModelWithCorners ℝ E H)
    (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (s : ℝ) (n : N) : TangentSpace J n →L[ℝ] E :=
  mvfderiv J (fun m ↦ (Θ.symm (s, m)).2) n

/-- The coordinates of tangent vectors in a tube, as a derivative. -/
theorem pathTubeTangentCoord_def (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (s : ℝ) (n : N) :
    pathTubeTangentCoord J Θ s n = mvfderiv J (fun m ↦ (Θ.symm (s, m)).2) n :=
  (rfl)

namespace IsPathTube

variable {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- The inverse of a tube at a fixed time, as a partial diffeomorphism from `N` to `E`. -/
private def symmSlice (h : IsPathTube J x y Θ) (s : ℝ) : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞ where
  toFun m := (Θ.symm (s, m)).2
  invFun v := (Θ (s, v)).2
  source := {m | (s, m) ∈ Θ.target}
  target := {v | (s, v) ∈ Θ.source}
  map_source' m hm := by
    rw [mem_ofPred_eq, ← h.symm_apply_mk hm]
    exact Θ.map_target hm
  map_target' v hv := by
    rw [mem_ofPred_eq, ← h.apply_mk hv]
    exact Θ.map_source hv
  left_inv' m hm := by rw [← h.symm_apply_mk hm, Θ.right_inv hm]
  right_inv' v hv := by rw [← h.apply_mk hv, Θ.left_inv hv]
  open_source := Θ.open_target.preimage (Continuous.prodMk_right s)
  open_target := Θ.open_source.preimage (Continuous.prodMk_right s)
  contMDiffOn_toFun := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn_symm.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hm ↦ hm)
  contMDiffOn_invFun := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hv ↦ hv)

/-- The fibre component of the inverse of a tube is differentiable at every time. -/
theorem mdifferentiableAt_symm_mk (h : IsPathTube J x y Θ) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) : MDifferentiableAt J 𝓘(ℝ, E) (fun m ↦ (Θ.symm (s, m)).2) n :=
  (h.symmSlice s).mdifferentiableAt (by simp) hn

/-- The coordinates of tangent vectors in a tube are an isomorphism. -/
theorem isInvertible_pathTubeTangentCoord (h : IsPathTube J x y Θ) {s : ℝ} {n : N}
    (hn : (s, n) ∈ Θ.target) : (pathTubeTangentCoord J Θ s n).IsInvertible := by
  rw [pathTubeTangentCoord_def]
  exact (h.symmSlice s).isInvertible_mvfderiv (by simp) hn

/-- The coordinates in a tube of the image of a vector `(0, w)` under the derivative of the tube
are `w`. -/
theorem pathTubeTangentCoord_mfderiv_apply (h : IsPathTube J x y Θ) {s : ℝ} {v : E}
    (hv : (s, v) ∈ Θ.source) (w : E) :
    pathTubeTangentCoord J Θ s (Θ (s, v)).2
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) Θ (s, v) (0, w)).2 = w := by
  have hd := (h.isLocalDiffeomorphAt hv).mdifferentiableAt (by simp)
  have hslice := (hd.mfderiv_snd_apply (0, w)).symm.trans
    (hd.snd.mfderiv_apply_inr_eq_of_eventuallyEq (g := fun w ↦ (Θ (s, w)).2) .rfl w)
  -- The slices of the tube and of its inverse are by definition the functions underlying the
  -- partial diffeomorphism `h.symmSlice s` and its inverse.
  have hcoe : ⇑(h.symmSlice s).symm = fun w ↦ (Θ (s, w)).2 := rfl
  have hcoe_symm : ⇑(h.symmSlice s).symm.symm = fun m ↦ (Θ.symm (s, m)).2 := rfl
  have key := (h.symmSlice s).symm.mfderiv_symm_apply_mfderiv_apply (by simp) hv w
  rw [hcoe, hcoe_symm] at key
  rw [pathTubeTangentCoord_def]
  -- `mvfderiv` is `mfderiv` up to `NormedSpace.fromTangentSpace`, which is the identity by
  -- definition. The lemmas for this step and `hslice` cannot be rewritten here, since `(0, w)` is a
  -- tangent vector of `ℝ × E` only by definition.
  exact (congrArg _ hslice).trans key

/-- The derivative in the fibre of the change of coordinates between two tubes changes the
coordinates of tangent vectors. -/
theorem fderiv_pathTubeTransition_apply (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') {s : ℝ} {n : N} (hn : (s, n) ∈ Θ.target)
    (hn' : (s, n) ∈ Θ'.target) (v : TangentSpace J n) :
    fderiv ℝ (pathTubeTransition Θ Θ') (s, (Θ.symm (s, n)).2)
      (0, pathTubeTangentCoord J Θ s n v) = pathTubeTangentCoord J Θ' s n v := by
  have hd := hasFDerivAt_timeSlice (((h.contDiffOn_pathTubeTransition h').contDiffAt
    ((Θ.trans Θ'.symm).open_source.mem_nhds
      (h.mk_snd_symm_mem_trans_symm_source hn hn'))).differentiableAt (by simp))
  have heq : (fun m ↦ (Θ'.symm (s, m)).2) =ᶠ[𝓝 n]
      (fun w ↦ pathTubeTransition Θ Θ' (s, w)) ∘ fun m ↦ (Θ.symm (s, m)).2 := by
    filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds
      (Θ.open_target.mem_nhds hn)] with m hm
    rw [Function.comp_apply, pathTubeTransition_apply, ← h.symm_apply_mk hm, Θ.right_inv hm]
  rw [pathTubeTangentCoord_def, pathTubeTangentCoord_def, heq.mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (x := n) hd.differentiableAt
      (h.mdifferentiableAt_symm_mk hn),
    hd.fderiv, spatialFDeriv_apply]

end IsPathTube

/-! ### The tube of a moving chart -/

/-- **The tube of a moving chart.** Let `κ` be a chart of `N` with values in `E`, `c` a smooth path
in its target, and `Φ` a diffeomorphism of `ℝ × N` preserving the time, both independent of the
time outside an interval `[a, b]`. Then `(s, v) ↦ Φ (s, κ⁻¹ (c s + v))` is a tube from
`Φ (a, κ⁻¹ (c a))` to `Φ (b, κ⁻¹ (c b))`, whose image at time `s` is the image of `{s} × κ.source`
under `Φ`. -/
theorem exists_isPathTube_of_diffeomorph (κ : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞) {c : ℝ → E}
    (hc : ContDiff ℝ ∞ c) (hcκ : ∀ s, c s ∈ κ.target)
    (Φ : (ℝ × N) ≃ₘ⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × N)) (hfst : ∀ z, (Φ z).1 = z.1)
    {a b : ℝ} (hΦ : ∀ s n, (Φ (s, n)).2 = (Φ (max a (min b s), n)).2)
    (hca : ∀ s, c s = c (max a (min b s))) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N),
      IsPathTube J (Φ (a, κ.symm (c a))).2 (Φ (b, κ.symm (c b))).2 Θ ∧
      (∀ z, Θ z = Φ (z.1, κ.symm (c z.1 + z.2))) ∧ ∀ z, z ∈ Θ.target ↔ (Φ.symm z).2 ∈ κ.source := by
  have hfst' (z : ℝ × N) : (Φ.symm z).1 = z.1 := by rw [← hfst, Φ.apply_symm_apply]
  set Θ := ((prodVAddHomeomorph c hc.continuous).toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod κ.symm.toOpenPartialHomeomorph)).trans
      Φ.toHomeomorph.toOpenPartialHomeomorph with hΘ
  have hmem (z : ℝ × E) : z ∈ Θ.source ↔ c z.1 + z.2 ∈ κ.target := by simp [hΘ]
  have hmem' (z : ℝ × N) : z ∈ Θ.target ↔ (Φ.symm z).2 ∈ κ.source := by simp [hΘ]
  have happly (z : ℝ × E) : Θ z = Φ (z.1, κ.symm (c z.1 + z.2)) := by simp [hΘ]
  have happly' (z : ℝ × N) : Θ.symm z = (z.1, -c z.1 + κ (Φ.symm z).2) := by
    simp [hΘ, hfst']
  have hzero (s : ℝ) : (s, (0 : E)) ∈ Θ.source := (hmem _).2 (by simpa using hcκ s)
  have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c := hc.contMDiff
  -- The hypotheses still hold with `b` replaced by `max a b`, with the same end there.
  set b' := max a b
  have hclamp (s : ℝ) : max a (min b s) = max a (min b' s) := by grind
  have hend : (Φ (b', κ.symm (c b'))).2 = (Φ (b, κ.symm (c b))).2 := by
    rw [hΦ b', hca b', hΦ b, hca b, show max a (min b b') = max a (min b b) by grind]
  refine ⟨Θ, ⟨fun {z} _ ↦ by rw [happly, hfst], ?_, ?_, hzero, a, b',
    ⟨le_max_left a b, fun s v ↦ ?_, fun {s v} _ ↦ ?_, hzero a, hzero b'⟩, by simp [happly],
    by rw [← hend]; simp [happly]⟩, happly, hmem'⟩
  · exact (Φ.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk (κ.contMDiffOn_invFun.comp
      ((hc'.comp contMDiff_fst).add contMDiff_snd).contMDiffOn fun z hz ↦ (hmem z).1 hz))).congr
      fun z _ ↦ happly z
  · have hκ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ (fun z ↦ κ (Φ.symm z).2) Θ.target :=
      κ.contMDiffOn_toFun.comp (contMDiff_snd.comp Φ.symm.contMDiff).contMDiffOn
        fun z hz ↦ (hmem' z).1 hz
    exact (contMDiffOn_fst.prodMk ((hc.neg.contMDiff.comp contMDiff_fst).contMDiffOn.add hκ)).congr
      fun z _ ↦ happly' z
  · rw [hmem, hmem, hca s, hclamp]
  · rw [happly, happly]
    dsimp only
    rw [← hclamp, ← hca]
    exact hΦ s _

/-! ### Existence of tubes -/

section Existence

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  [IsManifold J ∞ N]

/-- **Tubes exist around every smooth path constant near `±∞`**: on a Hausdorff, σ-compact smooth
manifold without boundary, modelled on a finite-dimensional space, such a path is the core
`s ↦ (Θ (s, 0)).2` of a tube. -/
theorem exists_isPathTube {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N), IsPathTube J (γ a) (γ b) Θ ∧
      ∀ s, Θ (s, 0) = (s, γ s) := by
  have hb' : ∀ s, max a b ≤ s → γ s = γ (max a b) := fun s hs ↦ by
    rw [hb s ((le_max_right a b).trans hs), hb _ (le_max_right a b)]
  obtain ⟨Φ, hfst, hstat, hcore⟩ :=
    exists_diffeomorph_apply_mk_eq hγ (le_max_left a b) ha hb'
  -- The tube is a chart at the starting point, centred there, moved along the path.
  set κ := (chartAt H (γ a)).centeredPartialDiffeomorph (I := J) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (γ a)) (γ a)
  have hγκ : γ a ∈ κ.source := by simp [κ]
  have hκ : κ (γ a) = 0 := (chartAt H (γ a)).centeredPartialDiffeomorph_self _ (γ a)
  have hκ' : κ.symm 0 = γ a := by
    rw [← hκ]
    exact κ.left_inv hγκ
  obtain ⟨Θ, h, hΘ, -⟩ := exists_isPathTube_of_diffeomorph κ contDiff_const
    (fun _ ↦ hκ ▸ κ.map_source hγκ) Φ hfst hstat fun _ ↦ rfl
  simp only [hκ', hcore] at h
  rw [ha (a - 1) (by linarith), hb (max a b + 1) (by linarith [le_max_right a b])] at h
  exact ⟨Θ, h, fun s ↦ by rw [hΘ, add_zero, hκ', hcore]⟩

end Existence

end TauCeti
