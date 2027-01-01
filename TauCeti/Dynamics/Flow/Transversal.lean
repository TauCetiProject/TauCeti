/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Flow.ConstantVelocity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transversals of real flows

Let `ψ` be a real flow on a space `Y` and `j : Y → X` a map into a second space `X`. A
*transversal* for `(ψ, j)` (`Flow.Transversal ψ j`) is a *box* in `X`, an open embedding `β` of
an open rectangle `(-1, 1) × I` into `X`, with `I` an open interval, such that near every point
`y₀` that `j` maps onto the *arc* `β '' ({0} × I)` the orbits of `ψ` are carried by `j` into the
box with strictly increasing first coordinate, the *height*. The second coordinate of a point of
the box is its *coordinate*; it orders the arc. The case `Y = X`, `j = id` is a flow on `X`; the
general case serves flows whose orbits are only mapped injectively into `X`, such as flows on
a subset of a plane.

Transversals are the local tool of the Poincaré–Bendixson theory: the arc of a transversal is
crossed by every nearby orbit exactly once in a short time, always from negative to positive
height, and the crossing depends continuously on the point. Successive crossings of one orbit
with the arc, closed up by a piece of the arc, are the Jordan curves that trap orbits in the
plane.

## Main definitions

* `Flow.Transversal ψ j`: a transversal for the flow `ψ` and the map `j`.
* `Flow.Transversal.height`, `Flow.Transversal.coord`: the two box coordinates of a point of
  the box.
* `Flow.Transversal.arc`: the arc of a transversal, the points of the box of height `0`.
* `Flow.Transversal.restrict`: the restriction of a transversal to a smaller interval and a
  smaller range of heights.
* `Flow.Transversal.reverse`: a transversal for the reversed flow, with the height reversed.
* `Flow.Transversal.ofHeight`: a transversal built from a function that restricts to the height
  on the box and is strictly increasing along orbits near the arc.
* `Flow.HasTransversal ψ j y`: the point `j y` lies on the arc of some transversal.

## Main results

* `Flow.Transversal.mem_arc_iff_exists_eq_box`, `Flow.Transversal.bijOn_coord_arc`: the arc is
  parametrized by its coordinate, which maps it bijectively onto the interval.
* `Flow.Transversal.isClosed_preimage_val_arc`,
  `Flow.Transversal.isConnected_range_box_inter_preimage_height`: the arc is closed in the box, and
  the upper and lower halves of the box are connected.
* `Flow.Transversal.exists_continuousOn_hittingTime`: **hitting time.** Every orbit near a point
  of the arc crosses the arc exactly once in a short time, at a time depending continuously on
  the point, from negative to positive height.
* `Flow.Transversal.exists_apply_ne_of_mem_arc`: a point mapped onto the arc is not fixed.
* `Flow.Transversal.isDiscrete_setOf_mem_arc`,
  `Flow.Transversal.isClosed_setOf_mem_arc_inter_preimage_coord`,
  `Flow.Transversal.finite_setOf_mem_arc_inter_preimage_coord_inter`: the times at which an orbit
  meets the arc form a discrete set; on every part of the arc with coordinates in a compact subset
  of the interval they form a closed set, finite in every compact set of times.
* `Flow.Transversal.frequently_atTop_mem_arc`: a point of an ω-limit set on the arc is
  approached by the orbit at times when the orbit is on the arc.
* `TauCeti.hasTransversal_constantVelocityFlow`: every point of `ℝ × ℝ` has a transversal for the
  horizontal translation flow.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, AMS, 2012, Section 7.3, pp. 221–222.
-/

public section

open Set Filter Topology

namespace Flow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A *transversal* for a real flow `ψ` on `Y` and a map `j : Y → X`. It consists of an open
interval `I` (a nonempty open order-connected set of reals, possibly unbounded) and an open
embedding `box` of the open rectangle `(-1, 1) × I` into `X`, whose first coordinate is the
*height*. The *arc* is the image of `{0} × I`. The transversality condition: near every point
`y₀` that `j` maps onto the arc, for a short time the orbits of `ψ` are carried by `j` into the
box with strictly increasing height. -/
structure Transversal (ψ : Flow ℝ Y) (j : Y → X) where
  /-- The interval of coordinates of the arc. -/
  interval : Set ℝ
  isOpen_interval : IsOpen interval
  ordConnected_interval : interval.OrdConnected
  nonempty_interval : interval.Nonempty
  /-- The box map, on the open rectangle of heights in `(-1, 1)` and coordinates in the
  interval. -/
  box : Ioo (-1 : ℝ) 1 × interval → X
  isOpenEmbedding_box : IsOpenEmbedding box
  /-- Near every point mapped onto the arc, orbits pass through the box with strictly increasing
  height. -/
  transverse : ∀ y₀ : Y, j y₀ ∈ box '' {q | (q.1 : ℝ) = 0} →
    ∃ ε > 0, ∃ V ∈ 𝓝 y₀, ∀ y ∈ V, (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range box) ∧
      ∀ t₁ ∈ Ioo (-ε) ε, ∀ t₂ ∈ Ioo (-ε) ε, t₁ < t₂ → ∀ q₁ q₂,
        box q₁ = j (ψ t₁ y) → box q₂ = j (ψ t₂ y) → (q₁.1 : ℝ) < q₂.1

namespace Transversal

variable {ψ : Flow ℝ Y} {j : Y → X} (S : ψ.Transversal j)

/-- The height `0` lies in the interval `(-1, 1)` of heights, so that `⟨0, zero_mem_Ioo⟩` is the
first box coordinate of the points of the arc. -/
theorem zero_mem_Ioo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem nonempty_domain : Nonempty (Ioo (-1 : ℝ) 1 × S.interval) :=
  ⟨(⟨0, zero_mem_Ioo⟩, ⟨_, S.nonempty_interval.some_mem⟩)⟩

/-- The inverse chart of the box, used to define the box coordinates. -/
private noncomputable def chart : OpenPartialHomeomorph (Ioo (-1 : ℝ) 1 × S.interval) X :=
  haveI := S.nonempty_domain
  S.isOpenEmbedding_box.toOpenPartialHomeomorph S.box

private theorem chart_target : S.chart.target = range S.box := by
  have := S.nonempty_domain
  exact S.isOpenEmbedding_box.toOpenPartialHomeomorph_target S.box

private theorem chart_symm_box (q : Ioo (-1 : ℝ) 1 × S.interval) : S.chart.symm (S.box q) = q := by
  have := S.nonempty_domain
  exact S.isOpenEmbedding_box.toOpenPartialHomeomorph_left_inv S.box

/-- The height of a point of the box: its first box coordinate. Outside the box it is a junk
value. -/
noncomputable def height (x : X) : ℝ := (S.chart.symm x).1

/-- The coordinate of a point of the box: its second box coordinate, which orders the arc. Outside
the box it is a junk value. -/
noncomputable def coord (x : X) : ℝ := (S.chart.symm x).2

/-- The arc of a transversal: the image of `{0} × I` under the box map. -/
def arc : Set X := S.box '' {q | (q.1 : ℝ) = 0}

@[simp]
theorem height_box (q : Ioo (-1 : ℝ) 1 × S.interval) : S.height (S.box q) = q.1 := by
  simp [height, chart_symm_box]

@[simp]
theorem coord_box (q : Ioo (-1 : ℝ) 1 × S.interval) : S.coord (S.box q) = q.2 := by
  simp [coord, chart_symm_box]

/-- The box of a transversal is open. -/
theorem isOpen_range_box : IsOpen (range S.box) :=
  S.isOpenEmbedding_box.isOpen_range

theorem height_mem_Ioo {x : X} (hx : x ∈ range S.box) : S.height x ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨q, rfl⟩ := hx
  simp

theorem coord_mem_interval {x : X} (hx : x ∈ range S.box) : S.coord x ∈ S.interval := by
  obtain ⟨q, rfl⟩ := hx
  simp

/-- A point of the box is determined by its height and coordinate. -/
theorem eq_of_height_eq_of_coord_eq {x x' : X} (hx : x ∈ range S.box) (hx' : x' ∈ range S.box)
    (hh : S.height x = S.height x') (hc : S.coord x = S.coord x') : x = x' := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨q', rfl⟩ := hx'
  simp only [height_box, coord_box] at hh hc
  rw [show q = q' from Prod.ext (Subtype.ext hh) (Subtype.ext hc)]

theorem continuousOn_height : ContinuousOn S.height (range S.box) := by
  rw [← S.chart_target]
  exact continuous_subtypeVal.comp_continuousOn (continuous_fst.comp_continuousOn
    S.chart.continuousOn_symm)

theorem continuousOn_coord : ContinuousOn S.coord (range S.box) := by
  rw [← S.chart_target]
  exact continuous_subtypeVal.comp_continuousOn (continuous_snd.comp_continuousOn
    S.chart.continuousOn_symm)

/-- The points of the box whose height lies in an open set form an open set; in particular the
upper and lower halves of the box are open. -/
theorem isOpen_range_box_inter_preimage_height {W : Set ℝ} (hW : IsOpen W) :
    IsOpen (range S.box ∩ S.height ⁻¹' W) :=
  S.continuousOn_height.isOpen_inter_preimage S.isOpen_range_box hW

/-- The points of the box whose coordinate lies in an open set form an open set. -/
theorem isOpen_range_box_inter_preimage_coord {W : Set ℝ} (hW : IsOpen W) :
    IsOpen (range S.box ∩ S.coord ⁻¹' W) :=
  S.continuousOn_coord.isOpen_inter_preimage S.isOpen_range_box hW

theorem mem_arc_iff {x : X} : x ∈ S.arc ↔ x ∈ range S.box ∧ S.height x = 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_range_self q, by simpa using hq⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨q, by simpa using h, rfl⟩

theorem arc_subset_range_box : S.arc ⊆ range S.box :=
  fun _ hx ↦ (S.mem_arc_iff.1 hx).1

/-- A box point lies on the arc exactly when its first box coordinate is `0`. -/
@[simp]
theorem box_mem_arc_iff (q : Ioo (-1 : ℝ) 1 × S.interval) : S.box q ∈ S.arc ↔ (q.1 : ℝ) = 0 := by
  simp [mem_arc_iff]

/-- The point of the arc with coordinate `s`. -/
theorem box_zero_mem_arc (s : S.interval) : S.box (⟨0, zero_mem_Ioo⟩, s) ∈ S.arc :=
  (S.box_mem_arc_iff _).2 rfl

/-- The arc is parametrized by the coordinate: its points are the box points `box (0, s)` with `s`
in the interval. -/
theorem mem_arc_iff_exists_eq_box {x : X} :
    x ∈ S.arc ↔ ∃ s : S.interval, x = S.box (⟨0, zero_mem_Ioo⟩, s) := by
  constructor
  · rintro ⟨⟨r, s⟩, hr, rfl⟩
    exact ⟨s, congrArg (fun r ↦ S.box (r, s)) (Subtype.ext hr)⟩
  · rintro ⟨s, rfl⟩
    exact S.box_zero_mem_arc s

/-- The coordinate orders the arc: two points of the arc with the same coordinate are equal. -/
theorem injOn_coord_arc : InjOn S.coord S.arc := fun _ hx _ hx' hc ↦
  S.eq_of_height_eq_of_coord_eq (S.arc_subset_range_box hx) (S.arc_subset_range_box hx')
    (by rw [(S.mem_arc_iff.1 hx).2, (S.mem_arc_iff.1 hx').2]) hc

/-- The coordinate maps the arc bijectively onto the interval. -/
theorem bijOn_coord_arc : BijOn S.coord S.arc S.interval :=
  ⟨fun _ hx ↦ S.coord_mem_interval (S.arc_subset_range_box hx), S.injOn_coord_arc,
    fun s hs ↦ ⟨_, S.box_zero_mem_arc ⟨s, hs⟩, by simp⟩⟩

/-- The arc is closed in the box. -/
theorem isClosed_preimage_val_arc : IsClosed (((↑) : range S.box → X) ⁻¹' S.arc) := by
  have heq : ((↑) : range S.box → X) ⁻¹' S.arc = (range S.box).domRestrict S.height ⁻¹' {0} := by
    ext x
    simp [mem_arc_iff]
  rw [heq]
  exact isClosed_singleton.preimage S.continuousOn_height.domRestrict

/-- The points of the box whose height lies in an order-connected set form a preconnected set. -/
theorem isPreconnected_range_box_inter_preimage_height {W : Set ℝ} (hW : W.OrdConnected) :
    IsPreconnected (range S.box ∩ S.height ⁻¹' W) := by
  have heq : range S.box ∩ S.height ⁻¹' W =
      S.box '' ((((↑) : Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' W) ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, by simpa using hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, by simpa using hq⟩
  have hheight : IsPreconnected (((↑) : Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' W) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact (ordConnected_Ioo.inter hW).isPreconnected
  have : PreconnectedSpace S.interval :=
    Subtype.preconnectedSpace S.ordConnected_interval.isPreconnected
  rw [heq]
  exact (hheight.prod isPreconnected_univ).image _ S.isOpenEmbedding_box.continuous.continuousOn

/-- The points of the box whose height lies in an order-connected set that contains a height of
the box form a connected set. For the sets `Ioi 0` and `Iio 0` these are the upper and lower halves
of the box. -/
theorem isConnected_range_box_inter_preimage_height {W : Set ℝ} (hW : W.OrdConnected)
    (hne : (Ioo (-1 : ℝ) 1 ∩ W).Nonempty) : IsConnected (range S.box ∩ S.height ⁻¹' W) := by
  obtain ⟨r, hr, hrW⟩ := hne
  obtain ⟨s, hs⟩ := S.nonempty_interval
  exact ⟨⟨S.box (⟨r, hr⟩, ⟨s, hs⟩), mem_range_self _, by simpa using hrW⟩,
    S.isPreconnected_range_box_inter_preimage_height hW⟩

/-- The transversality condition in terms of the height: near a point mapped onto the arc, for a
short time the orbits are carried into the box with strictly increasing height. -/
theorem exists_eventually_strictMonoOn_height {y₀ : Y} (hy₀ : j y₀ ∈ S.arc) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 y₀, (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range S.box) ∧
      StrictMonoOn (fun t ↦ S.height (j (ψ t y))) (Ioo (-ε) ε) := by
  obtain ⟨ε, hε, V, hV, h⟩ := S.transverse y₀ hy₀
  refine ⟨ε, hε, eventually_of_mem hV fun y hy ↦ ⟨(h y hy).1, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩⟩
  obtain ⟨q₁, hq₁⟩ := (h y hy).1 t₁ ht₁
  obtain ⟨q₂, hq₂⟩ := (h y hy).1 t₂ ht₂
  simpa [← hq₁, ← hq₂] using (h y hy).2 t₁ ht₁ t₂ ht₂ hlt q₁ q₂ hq₁ hq₂

/-- A point that `j` maps onto the arc of a transversal is not fixed by the flow. -/
theorem exists_apply_ne_of_mem_arc {y₀ : Y} (hy₀ : j y₀ ∈ S.arc) : ∃ t, ψ t y₀ ≠ y₀ := by
  obtain ⟨ε, hε, h⟩ := S.exists_eventually_strictMonoOn_height hy₀
  refine ⟨ε / 2, fun heq ↦ ?_⟩
  have hlt := h.self_of_nhds.2 (show (0 : ℝ) ∈ Ioo (-ε) ε by constructor <;> linarith)
    (show ε / 2 ∈ Ioo (-ε) ε by constructor <;> linarith) (by linarith)
  simp [heq, map_zero_apply] at hlt

/-- A transversal built from a function `h` on `X` that restricts to the height on the box: it
suffices that near every point mapped onto the arc, for a short time the orbits are carried into
the box with `h` strictly increasing. -/
def ofHeight (I : Set ℝ) (hIo : IsOpen I) (hIc : I.OrdConnected) (hIn : I.Nonempty)
    (box : Ioo (-1 : ℝ) 1 × I → X) (hbox : IsOpenEmbedding box) (h : X → ℝ)
    (hh : ∀ q, h (box q) = q.1)
    (htr : ∀ y₀ : Y, j y₀ ∈ box '' {q | (q.1 : ℝ) = 0} → ∃ ε > 0, ∀ᶠ y in 𝓝 y₀,
      (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range box) ∧
        StrictMonoOn (fun t ↦ h (j (ψ t y))) (Ioo (-ε) ε)) :
    ψ.Transversal j where
  interval := I
  isOpen_interval := hIo
  ordConnected_interval := hIc
  nonempty_interval := hIn
  box := box
  isOpenEmbedding_box := hbox
  transverse y₀ hy₀ := by
    obtain ⟨ε, hε, hev⟩ := htr y₀ hy₀
    refine ⟨ε, hε, _, hev, fun y hy ↦ ⟨hy.1, fun t₁ ht₁ t₂ ht₂ hlt q₁ q₂ h₁ h₂ ↦ ?_⟩⟩
    rw [← hh q₁, ← hh q₂, h₁, h₂]
    exact hy.2 ht₁ ht₂ hlt

section ofHeight

variable {I : Set ℝ} {hIo : IsOpen I} {hIc : I.OrdConnected} {hIn : I.Nonempty}
  {box : Ioo (-1 : ℝ) 1 × I → X} {hbox : IsOpenEmbedding box} {h : X → ℝ}
  {hh : ∀ q, h (box q) = q.1}
  {htr : ∀ y₀ : Y, j y₀ ∈ box '' {q | (q.1 : ℝ) = 0} → ∃ ε > 0, ∀ᶠ y in 𝓝 y₀,
      (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range box) ∧
        StrictMonoOn (fun t ↦ h (j (ψ t y))) (Ioo (-ε) ε)}

@[simp]
theorem interval_ofHeight : (ofHeight I hIo hIc hIn box hbox h hh htr).interval = I :=
  (rfl)

theorem box_ofHeight (q : Ioo (-1 : ℝ) 1 × (ofHeight I hIo hIc hIn box hbox h hh htr).interval) :
    (ofHeight I hIo hIc hIn box hbox h hh htr).box q =
      box (q.1, ⟨q.2, by simpa using q.2.property⟩) :=
  (rfl)

@[simp]
theorem range_box_ofHeight : range (ofHeight I hIo hIc hIn box hbox h hh htr).box = range box :=
  (rfl)

/-- On the box, the height of a transversal built from `h` is `h`. -/
theorem height_ofHeight {x : X} (hx : x ∈ range box) :
    (ofHeight I hIo hIc hIn box hbox h hh htr).height x = h x := by
  rw [← range_box_ofHeight (hIo := hIo) (hIc := hIc) (hIn := hIn) (hbox := hbox) (hh := hh)
    (htr := htr)] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [height_box, box_ofHeight, hh]

@[simp]
theorem coord_ofHeight (q : Ioo (-1 : ℝ) 1 × I) :
    (ofHeight I hIo hIc hIn box hbox h hh htr).coord (box q) = q.2 := by
  have hq := coord_box (ofHeight I hIo hIc hIn box hbox h hh htr) (q.1, ⟨q.2, by simp⟩)
  rwa [box_ofHeight] at hq

/-- The arc of a transversal built from `h` is the part of the box where `h` vanishes. -/
@[simp]
theorem arc_ofHeight :
    (ofHeight I hIo hIc hIn box hbox h hh htr).arc = range box ∩ h ⁻¹' {0} := by
  ext x
  rw [mem_arc_iff, range_box_ofHeight, mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact and_congr_right fun hx ↦ by rw [height_ofHeight hx]

end ofHeight

/-- The points whose orbit is at time `t` in the box, with height in an open set `W`, form an open
set. -/
private theorem isOpen_setOf_height_mem (hj : Continuous j) (t : ℝ) {W : Set ℝ} (hW : IsOpen W) :
    IsOpen {y | j (ψ t y) ∈ range S.box ∩ S.height ⁻¹' W} :=
  (S.isOpen_range_box_inter_preimage_height hW).preimage (hj.comp (ψ.continuous_toFun t))

/-- Near a point mapped onto the arc, every orbit is in the box for a short time with strictly
increasing height, and reaches height `0` within that time. -/
private theorem exists_isOpen_forall_exists_height_eq_zero (hj : Continuous j) {y₀ : Y}
    (hy₀ : j y₀ ∈ S.arc) :
    ∃ ε > 0, ∃ V : Set Y, IsOpen V ∧ y₀ ∈ V ∧ ∀ y ∈ V,
      (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range S.box) ∧
      StrictMonoOn (fun t ↦ S.height (j (ψ t y))) (Ioo (-ε) ε) ∧
      ∃ t ∈ Ioo (-ε) ε, S.height (j (ψ t y)) = 0 := by
  obtain ⟨ε, hε, hev⟩ := S.exists_eventually_strictMonoOn_height hy₀
  have hδ : ε / 2 ∈ Ioo (-ε) ε := by constructor <;> linarith
  have hmδ : -(ε / 2) ∈ Ioo (-ε) ε := by constructor <;> linarith
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
  -- The points whose orbit has negative height at time `-(ε / 2)` and positive height at time
  -- `ε / 2`, near which the orbits are in the box with increasing height.
  refine ⟨ε, by linarith, interior {y | (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range S.box) ∧
      StrictMonoOn (fun t ↦ S.height (j (ψ t y))) (Ioo (-ε) ε)} ∩
      {y | j (ψ (-(ε / 2)) y) ∈ range S.box ∩ S.height ⁻¹' Iio 0} ∩
      {y | j (ψ (ε / 2) y) ∈ range S.box ∩ S.height ⁻¹' Ioi 0},
    (isOpen_interior.inter (S.isOpen_setOf_height_mem hj _ isOpen_Iio)).inter
      (S.isOpen_setOf_height_mem hj _ isOpen_Ioi), ?_, ?_⟩
  · have hy := hev.self_of_nhds
    have h0 : S.height (j (ψ 0 y₀)) = 0 := by rw [map_zero_apply]; exact (S.mem_arc_iff.1 hy₀).2
    refine ⟨⟨mem_interior_iff_mem_nhds.2 hev, hy.1 _ hmδ, ?_⟩, hy.1 _ hδ, ?_⟩
    · rw [mem_preimage, mem_Iio, ← h0]
      exact hy.2 hmδ h₀ (by linarith)
    · rw [mem_preimage, mem_Ioi, ← h0]
      exact hy.2 h₀ hδ (by linarith)
  · rintro y ⟨⟨hyV, hneg⟩, hpos⟩
    obtain ⟨hbox, hmono⟩ := interior_subset hyV
    refine ⟨hbox, hmono, ?_⟩
    -- The intermediate value theorem on `[-(ε / 2), ε / 2]`.
    have hIcc : Icc (-(ε / 2)) (ε / 2) ⊆ Ioo (-ε) ε := Icc_subset_Ioo (by linarith) (by linarith)
    have hcont : ContinuousOn (fun t ↦ S.height (j (ψ t y))) (Icc (-(ε / 2)) (ε / 2)) :=
      S.continuousOn_height.comp
        (hj.comp (ψ.continuous continuous_id continuous_const)).continuousOn
        fun t ht ↦ hbox t (hIcc ht)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hneg.2.le, hpos.2.le⟩
    exact ⟨t, hIcc ht, ht0⟩

/-- **Hitting time.** Near a point `y₀` that `j` maps onto the arc of a transversal there are an
open set `V ∋ y₀` and `ε > 0` such that the orbit of every `y ∈ V` is carried into the box for
times in `(-ε, ε)`, with strictly increasing height, and meets the arc within this time at exactly
one time `τ y`; `τ` is continuous on `V` and `τ y₀ = 0`. So the orbit of `y` has negative height
before `τ y` and positive height after it. -/
theorem exists_continuousOn_hittingTime (hj : Continuous j) {y₀ : Y} (hy₀ : j y₀ ∈ S.arc) :
    ∃ ε > 0, ∃ V : Set Y, IsOpen V ∧ y₀ ∈ V ∧ ∃ τ : Y → ℝ, ContinuousOn τ V ∧ τ y₀ = 0 ∧
      ∀ y ∈ V, τ y ∈ Ioo (-ε) ε ∧ (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range S.box) ∧
        StrictMonoOn (fun t ↦ S.height (j (ψ t y))) (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ S.arc ↔ t = τ y := by
  classical
  obtain ⟨ε, hε, V, hVo, hy₀V, hV⟩ := S.exists_isOpen_forall_exists_height_eq_zero hj hy₀
  let τ : Y → ℝ := fun y ↦
    if h : ∃ t ∈ Ioo (-ε) ε, S.height (j (ψ t y)) = 0 then h.choose else 0
  have hτ : ∀ y ∈ V, τ y ∈ Ioo (-ε) ε ∧ S.height (j (ψ (τ y) y)) = 0 := fun y hy ↦ by
    have h := (hV y hy).2.2
    simpa only [τ, h, ↓reduceDIte] using h.choose_spec
  -- At a time of `(-ε, ε)`, the height of the orbit of `y ∈ V` is negative exactly before `τ y`.
  have hlt : ∀ y ∈ V, ∀ t ∈ Ioo (-ε) ε, S.height (j (ψ t y)) < 0 ↔ t < τ y := fun y hy t ht ↦ by
    rw [← (hτ y hy).2]
    exact (hV y hy).2.1.lt_iff_lt ht (hτ y hy).1
  have hgt : ∀ y ∈ V, ∀ t ∈ Ioo (-ε) ε, 0 < S.height (j (ψ t y)) ↔ τ y < t := fun y hy t ht ↦ by
    rw [← (hτ y hy).2]
    exact (hV y hy).2.1.lt_iff_lt (hτ y hy).1 ht
  have harc : ∀ y ∈ V, ∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ S.arc ↔ t = τ y := fun y hy t ht ↦ by
    rw [S.mem_arc_iff, and_iff_right ((hV y hy).1 t ht), ← (hτ y hy).2]
    exact (hV y hy).2.1.injOn.eq_iff ht (hτ y hy).1
  refine ⟨ε, hε, V, hVo, hy₀V, τ, ?_, ?_, fun y hy ↦ ⟨(hτ y hy).1, (hV y hy).1, (hV y hy).2.1,
    harc y hy⟩⟩
  · -- Continuity: the signs of the height at two nearby times persist near each point of `V`.
    refine (hVo.continuousOn_iff).2 fun y₁ hy₁ ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · set a' := max a ((-ε + τ y₁) / 2)
      have ha' : a' ∈ Ioo (-ε) ε := ⟨lt_max_of_lt_right (by linarith [(hτ y₁ hy₁).1.1]),
        max_lt (by linarith [(hτ y₁ hy₁).1.2]) (by linarith [(hτ y₁ hy₁).1.1, (hτ y₁ hy₁).1.2])⟩
      have hlt₁ : a' < τ y₁ := max_lt ha (by linarith [(hτ y₁ hy₁).1.1])
      filter_upwards [hVo.mem_nhds hy₁, (S.isOpen_setOf_height_mem hj a' isOpen_Iio).mem_nhds
        ⟨(hV y₁ hy₁).1 a' ha', (hlt y₁ hy₁ a' ha').2 hlt₁⟩] with y hy hy'
      exact (le_max_left _ _).trans_lt ((hlt y hy a' ha').1 hy'.2)
    · set b' := min b ((ε + τ y₁) / 2)
      have hb' : b' ∈ Ioo (-ε) ε := ⟨lt_min (by linarith [(hτ y₁ hy₁).1.1])
        (by linarith [(hτ y₁ hy₁).1.1, (hτ y₁ hy₁).1.2]),
        min_lt_of_right_lt (by linarith [(hτ y₁ hy₁).1.2])⟩
      have hgt₁ : τ y₁ < b' := lt_min hb (by linarith [(hτ y₁ hy₁).1.2])
      filter_upwards [hVo.mem_nhds hy₁, (S.isOpen_setOf_height_mem hj b' isOpen_Ioi).mem_nhds
        ⟨(hV y₁ hy₁).1 b' hb', (hgt y₁ hy₁ b' hb').2 hgt₁⟩] with y hy hy'
      exact ((hgt y hy b' hb').1 hy'.2).trans_le (min_le_left _ _)
  · have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    exact ((harc y₀ hy₀V 0 h0).1 (by simpa [map_zero_apply] using hy₀)).symm

/-- **Limit points are approached through the arc.** If a point `y` of the ω-limit set of `x` is
mapped onto the arc, then for every neighbourhood `V` of `y` there are arbitrarily late times at
which the orbit of `x` is in `V` and is mapped onto the arc. -/
theorem frequently_atTop_mem_arc (hj : Continuous j) {x y : Y}
    (hy : y ∈ omegaLimit atTop ψ {x}) (hjy : j y ∈ S.arc) {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∃ᶠ t in atTop, ψ t x ∈ V ∧ j (ψ t x) ∈ S.arc := by
  obtain ⟨ε, hε, W, hWo, hyW, τ, hτc, hτy, hW⟩ := S.exists_continuousOn_hittingTime hj hjy
  -- Moving a point of `W` to the arc along its orbit is continuous at `y`, and fixes `y`.
  have hcont : ContinuousAt (fun z ↦ ψ (τ z) z) y :=
    ψ.cont'.continuousAt.comp (f := fun z ↦ (τ z, z))
      ((hτc.continuousAt (hWo.mem_nhds hyW)).prodMk continuousAt_id)
  have hV' : {z | ψ (τ z) z ∈ V} ∈ 𝓝 y :=
    hcont.preimage_mem_nhds (by simpa [hτy, map_zero_apply] using hV)
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
  have hfreq := mapClusterPt_iff_frequently.1 hy _ (inter_mem (hWo.mem_nhds hyW) hV')
  rw [frequently_atTop] at hfreq ⊢
  intro s
  obtain ⟨t', ht', hW', hV''⟩ := hfreq (s + ε)
  have hτt := (hW _ hW').1
  refine ⟨τ (ψ t' x) + t', by linarith [hτt.1], ?_⟩
  rw [map_add]
  exact ⟨hV'', ((hW _ hW').2.2.2 _ hτt).2 rfl⟩

/-- **Crossing times.** The times at which an orbit is mapped onto the arc of a transversal form
a discrete set. -/
theorem isDiscrete_setOf_mem_arc (x : Y) : IsDiscrete {t : ℝ | j (ψ t x) ∈ S.arc} := by
  refine IsDiscrete.of_nhdsWithin fun t₀ ht₀ ↦ ?_
  obtain ⟨ε, hε, h⟩ := S.exists_eventually_strictMonoOn_height (y₀ := ψ t₀ x) ht₀
  obtain ⟨-, hmono⟩ := h.self_of_nhds
  rw [le_pure_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (t₀ - ε) (t₀ + ε), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  rintro t ⟨ht, hta⟩
  have ht' : t - t₀ ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have heq : S.height (j (ψ (t - t₀) (ψ t₀ x))) = S.height (j (ψ 0 (ψ t₀ x))) := by
    rw [← map_add, sub_add_cancel, map_zero_apply, (S.mem_arc_iff.1 hta).2,
      (S.mem_arc_iff.1 ht₀).2]
  exact mem_singleton_iff.2 (sub_eq_zero.1 (hmono.injOn ht' h0 heq))

/-- The part of the arc with coordinates in a compact subset of the interval is compact. -/
theorem isCompact_arc_inter_preimage_coord {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ S.interval) : IsCompact (S.arc ∩ S.coord ⁻¹' K) := by
  have hK' : IsCompact (((↑) : S.interval → ℝ) ⁻¹' K) := by
    rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKI]
  have heq : S.arc ∩ S.coord ⁻¹' K =
      (fun s : S.interval ↦ S.box (⟨0, zero_mem_Ioo⟩, s)) '' (((↑) : S.interval → ℝ) ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hqK⟩
      refine ⟨q.2, by simpa using hqK, ?_⟩
      exact congrArg S.box (Prod.ext (Subtype.ext hq.symm) rfl)
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨_, rfl, rfl⟩, by simpa using hs⟩
  rw [heq]
  exact hK'.image (S.isOpenEmbedding_box.continuous.comp (by fun_prop))

/-- The times at which an orbit meets the part of the arc with coordinates in a compact subset of
the interval form a closed set. -/
theorem isClosed_setOf_mem_arc_inter_preimage_coord [T2Space X] (hj : Continuous j) (x : Y)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ S.interval) :
    IsClosed {t : ℝ | j (ψ t x) ∈ S.arc ∩ S.coord ⁻¹' K} :=
  (S.isCompact_arc_inter_preimage_coord hK hKI).isClosed.preimage
    (hj.comp (ψ.continuous continuous_id continuous_const))

/-- **Crossing times.** An orbit meets the part of the arc with coordinates in a compact subset of
the interval only finitely many times in every compact set of times. So these times form a closed
discrete subset of `ℝ`. -/
theorem finite_setOf_mem_arc_inter_preimage_coord_inter [T2Space X] (hj : Continuous j) (x : Y)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ S.interval) {L : Set ℝ} (hL : IsCompact L) :
    ({t : ℝ | j (ψ t x) ∈ S.arc ∩ S.coord ⁻¹' K} ∩ L).Finite :=
  (hL.inter_left (S.isClosed_setOf_mem_arc_inter_preimage_coord hj x hK hKI)).finite
    ((S.isDiscrete_setOf_mem_arc x).mono fun _ ht ↦ ht.1.1)

/-! ### Restriction -/

section Restrict

variable {I : Set ℝ} {ρ : ℝ}

private theorem mul_mem_Ioo (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ρ * r ∈ Ioo (-1 : ℝ) 1 := by
  constructor <;> nlinarith [hr.1, hr.2]

/-- The box map of a restricted transversal: `(r, s) ↦ box (ρ r, s)`. -/
private def restrictBox (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (q : Ioo (-1 : ℝ) 1 × I) : X :=
  S.box (⟨ρ * q.1, mul_mem_Ioo hρ hρ1 q.1.property⟩, ⟨q.2, hIS q.2.property⟩)

/-- A point of the restricted box lies in the box: by definition it is a box point. -/
private theorem restrictBox_mem_range_box (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (q : Ioo (-1 : ℝ) 1 × I) : S.restrictBox hIS hρ hρ1 q ∈ range S.box :=
  mem_range_self _

private theorem isOpenEmbedding_restrictBox (hIo : IsOpen I) (hIS : I ⊆ S.interval) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) : IsOpenEmbedding (S.restrictBox hIS hρ hρ1) := by
  have hmul : IsOpenEmbedding fun r : Ioo (-1 : ℝ) 1 ↦
      (⟨ρ * r, mul_mem_Ioo hρ hρ1 r.property⟩ : Ioo (-1 : ℝ) 1) :=
    (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).1 <|
      (Homeomorph.mulLeft₀ ρ hρ.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact S.isOpenEmbedding_box.comp (hmul.prodMap
    (IsOpenEmbedding.inclusion hIS (hIo.preimage continuous_subtypeVal)))

private theorem height_restrictBox (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (q : Ioo (-1 : ℝ) 1 × I) : S.height (S.restrictBox hIS hρ hρ1 q) = ρ * q.1 := by
  simp [restrictBox]

private theorem coord_restrictBox (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (q : Ioo (-1 : ℝ) 1 × I) : S.coord (S.restrictBox hIS hρ hρ1 q) = q.2 := by
  simp [restrictBox]

private theorem range_restrictBox (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    range (S.restrictBox hIS hρ hρ1) =
      range S.box ∩ S.height ⁻¹' Ioo (-ρ) ρ ∩ S.coord ⁻¹' I := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨S.restrictBox_mem_range_box hIS hρ hρ1 q, ?_⟩, by simp [coord_restrictBox]⟩
    rw [mem_preimage, height_restrictBox]
    constructor <;> nlinarith [q.1.property.1, q.1.property.2]
  · rintro ⟨⟨hx, hh⟩, hc⟩
    have hdiv : S.height x / ρ ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, lt_div_iff₀ hρ, div_lt_iff₀ hρ]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    refine ⟨(⟨_, hdiv⟩, ⟨_, hc⟩),
      S.eq_of_height_eq_of_coord_eq (S.restrictBox_mem_range_box hIS hρ hρ1 _) hx ?_ ?_⟩
    · rw [height_restrictBox]
      field_simp
    · rw [coord_restrictBox]

private theorem transverse_restrictBox (hj : Continuous j) (hIo : IsOpen I)
    (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (y₀ : Y)
    (hy₀ : j y₀ ∈ S.restrictBox hIS hρ hρ1 '' {q | (q.1 : ℝ) = 0}) :
    ∃ ε > 0, ∃ V ∈ 𝓝 y₀, ∀ y ∈ V,
      (∀ t ∈ Ioo (-ε) ε, j (ψ t y) ∈ range (S.restrictBox hIS hρ hρ1)) ∧
      ∀ t₁ ∈ Ioo (-ε) ε, ∀ t₂ ∈ Ioo (-ε) ε, t₁ < t₂ → ∀ q₁ q₂,
        S.restrictBox hIS hρ hρ1 q₁ = j (ψ t₁ y) → S.restrictBox hIS hρ hρ1 q₂ = j (ψ t₂ y) →
          (q₁.1 : ℝ) < q₂.1 := by
  obtain ⟨q₀, hq₀, hy₀⟩ := hy₀
  have harc : j y₀ ∈ S.arc :=
    S.mem_arc_iff.2 ⟨hy₀ ▸ S.restrictBox_mem_range_box hIS hρ hρ1 q₀,
      by rw [← hy₀, height_restrictBox, hq₀.out, mul_zero]⟩
  have hin : j y₀ ∈ range (S.restrictBox hIS hρ hρ1) := ⟨_, hy₀⟩
  rw [S.range_restrictBox] at hin
  obtain ⟨ε, hε, hev⟩ := S.exists_eventually_strictMonoOn_height harc
  -- Orbits starting near `y₀` stay in the smaller box for a short time.
  have hW : IsOpen (range S.box ∩ S.height ⁻¹' Ioo (-ρ) ρ ∩ S.coord ⁻¹' I) := by
    rw [← S.range_restrictBox hIS hρ hρ1]
    exact (S.isOpenEmbedding_restrictBox hIo hIS hρ hρ1).isOpen_range
  have hnhds : (fun p : ℝ × Y ↦ j (ψ p.1 p.2)) ⁻¹'
      (range S.box ∩ S.height ⁻¹' Ioo (-ρ) ρ ∩ S.coord ⁻¹' I) ∈ 𝓝 ((0 : ℝ), y₀) :=
    (hj.comp ψ.cont').continuousAt.preimage_mem_nhds
      (hW.mem_nhds (by simpa [map_zero_apply] using hin))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hnhds
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδu
  refine ⟨min ε δ, lt_min hε hδ, v ∩ {y | _}, inter_mem hv hev, ?_⟩
  rintro y ⟨hyv, -, hmono⟩
  have hIoo : ∀ t ∈ Ioo (-min ε δ) (min ε δ), t ∈ Ioo (-ε) ε ∧ t ∈ Ioo (-δ) δ := fun t ht ↦
    ⟨⟨by linarith [ht.1, min_le_left ε δ], ht.2.trans_le (min_le_left _ _)⟩,
      ⟨by linarith [ht.1, min_le_right ε δ], ht.2.trans_le (min_le_right _ _)⟩⟩
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hlt q₁ q₂ h₁ h₂ ↦ ?_⟩
  · rw [S.range_restrictBox]
    exact huv (mk_mem_prod (hδu (hIoo t ht).2) hyv)
  · have := hmono (hIoo t₁ ht₁).1 (hIoo t₂ ht₂).1 hlt
    simp only [← h₁, ← h₂, height_restrictBox] at this
    exact lt_of_mul_lt_mul_left this hρ.le

/-- **Restriction.** The restriction of a transversal to an open interval `I` of coordinates
inside its interval and to heights in `(-ρ, ρ)`, rescaled to `(-1, 1)`: the box map
`(r, s) ↦ box (ρ r, s)` on `(-1, 1) × I`. Its arc is the part of the arc with coordinates in
`I` (`Flow.Transversal.arc_restrict`). -/
def restrict (hj : Continuous j) (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hIn : I.Nonempty) (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ψ.Transversal j where
  interval := I
  isOpen_interval := hIo
  ordConnected_interval := hIc
  nonempty_interval := hIn
  box := S.restrictBox hIS hρ hρ1
  isOpenEmbedding_box := S.isOpenEmbedding_restrictBox hIo hIS hρ hρ1
  transverse := S.transverse_restrictBox hj hIo hIS hρ hρ1

variable (hj : Continuous j) (hIo : IsOpen I) (hIc : I.OrdConnected) (hIn : I.Nonempty)
  (hIS : I ⊆ S.interval) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)

@[simp]
theorem interval_restrict : (S.restrict hj hIo hIc hIn hIS hρ hρ1).interval = I :=
  (rfl)

theorem box_restrict (q : Ioo (-1 : ℝ) 1 × (S.restrict hj hIo hIc hIn hIS hρ hρ1).interval) :
    (S.restrict hj hIo hIc hIn hIS hρ hρ1).box q =
      S.box (⟨ρ * q.1, by constructor <;> nlinarith [q.1.property.1, q.1.property.2]⟩,
        ⟨q.2, hIS (by simpa using q.2.property)⟩) :=
  (rfl)

/-- The box of a restricted transversal is the part of the box with heights in `(-ρ, ρ)` and
coordinates in `I`. -/
@[simp]
theorem range_box_restrict : range (S.restrict hj hIo hIc hIn hIS hρ hρ1).box =
    range S.box ∩ S.height ⁻¹' Ioo (-ρ) ρ ∩ S.coord ⁻¹' I :=
  S.range_restrictBox hIS hρ hρ1

theorem height_restrict {x : X} (hx : x ∈ range (S.restrict hj hIo hIc hIn hIS hρ hρ1).box) :
    (S.restrict hj hIo hIc hIn hIS hρ hρ1).height x = S.height x / ρ := by
  obtain ⟨q, rfl⟩ := hx
  rw [height_box]
  exact eq_div_of_mul_eq hρ.ne' ((mul_comm _ _).trans (S.height_restrictBox hIS hρ hρ1 q).symm)

theorem coord_restrict {x : X} (hx : x ∈ range (S.restrict hj hIo hIc hIn hIS hρ hρ1).box) :
    (S.restrict hj hIo hIc hIn hIS hρ hρ1).coord x = S.coord x := by
  obtain ⟨q, rfl⟩ := hx
  rw [coord_box]
  exact (S.coord_restrictBox hIS hρ hρ1 q).symm

/-- The arc of a restricted transversal is the part of the arc with coordinates in `I`. -/
@[simp]
theorem arc_restrict : (S.restrict hj hIo hIc hIn hIS hρ hρ1).arc = S.arc ∩ S.coord ⁻¹' I := by
  ext x
  rw [mem_arc_iff, mem_inter_iff, S.mem_arc_iff]
  constructor
  · rintro ⟨hx, h0⟩
    have hx' := hx
    rw [range_box_restrict] at hx'
    refine ⟨⟨hx'.1.1, ?_⟩, hx'.2⟩
    rw [height_restrict _ _ _ _ _ _ _ _ hx, div_eq_zero_iff] at h0
    exact h0.resolve_right hρ.ne'
  · rintro ⟨⟨hx, h0⟩, hc⟩
    have hx' : x ∈ range (S.restrict hj hIo hIc hIn hIS hρ hρ1).box := by
      rw [range_box_restrict]
      exact ⟨⟨hx, by simp [h0, hρ]⟩, hc⟩
    exact ⟨hx', by rw [height_restrict _ _ _ _ _ _ _ _ hx', h0, zero_div]⟩

end Restrict

/-! ### Reversal -/

private theorem neg_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : -r ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- The box map of the reversed transversal: `(r, s) ↦ box (-r, s)`. -/
private def reverseBox (q : Ioo (-1 : ℝ) 1 × S.interval) : X :=
  S.box (⟨-q.1, neg_mem_Ioo q.1.property⟩, q.2)

private theorem isOpenEmbedding_reverseBox : IsOpenEmbedding S.reverseBox := by
  have hneg : IsOpenEmbedding fun r : Ioo (-1 : ℝ) 1 ↦
      (⟨-r, neg_mem_Ioo r.property⟩ : Ioo (-1 : ℝ) 1) :=
    (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).1 <|
      (Homeomorph.neg ℝ).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact S.isOpenEmbedding_box.comp (hneg.prodMap .id)

private theorem reverseBox_eq_box (q : Ioo (-1 : ℝ) 1 × S.interval) :
    ∃ q' : Ioo (-1 : ℝ) 1 × S.interval, S.reverseBox q' = S.box q ∧ (q'.1 : ℝ) = -q.1 :=
  ⟨(⟨-q.1, neg_mem_Ioo q.1.property⟩, q.2), by simp [reverseBox], rfl⟩

private theorem transverse_reverseBox (y₀ : Y)
    (hy₀ : j y₀ ∈ S.reverseBox '' {q | (q.1 : ℝ) = 0}) :
    ∃ ε > 0, ∃ V ∈ 𝓝 y₀, ∀ y ∈ V,
      (∀ t ∈ Ioo (-ε) ε, j (ψ.reverse t y) ∈ range S.reverseBox) ∧
      ∀ t₁ ∈ Ioo (-ε) ε, ∀ t₂ ∈ Ioo (-ε) ε, t₁ < t₂ → ∀ q₁ q₂,
        S.reverseBox q₁ = j (ψ.reverse t₁ y) → S.reverseBox q₂ = j (ψ.reverse t₂ y) →
          (q₁.1 : ℝ) < q₂.1 := by
  obtain ⟨q₀, hq₀, hy₀⟩ := hy₀
  rw [reverseBox] at hy₀
  obtain ⟨ε, hε, V, hV, h⟩ :=
    S.transverse y₀ ⟨(⟨-q₀.1, neg_mem_Ioo q₀.1.property⟩, q₀.2), by simp [hq₀.out], hy₀⟩
  have hneg : ∀ t ∈ Ioo (-ε) ε, -t ∈ Ioo (-ε) ε := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨ε, hε, V, hV, fun y hy ↦ ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hlt q₁ q₂ h₁ h₂ ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := (h y hy).1 (-t) (hneg t ht)
    obtain ⟨q', hq', -⟩ := S.reverseBox_eq_box q
    exact ⟨q', by rw [hq', hq, reverse_apply]⟩
  · rw [reverseBox, reverse_apply] at h₁ h₂
    have : -(q₂.1 : ℝ) < -q₁.1 :=
      (h y hy).2 (-t₂) (hneg t₂ ht₂) (-t₁) (hneg t₁ ht₁) (by linarith) _ _ h₂ h₁
    linarith

/-- **Reversal.** A transversal for `ψ` is a transversal for the reversed flow `ψ.reverse`, with
the same arc and the height reversed: the box map `(r, s) ↦ box (-r, s)`. -/
def reverse : ψ.reverse.Transversal j where
  interval := S.interval
  isOpen_interval := S.isOpen_interval
  ordConnected_interval := S.ordConnected_interval
  nonempty_interval := S.nonempty_interval
  box := S.reverseBox
  isOpenEmbedding_box := S.isOpenEmbedding_reverseBox
  transverse := S.transverse_reverseBox

@[simp]
theorem interval_reverse : S.reverse.interval = S.interval :=
  (rfl)

theorem box_reverse (q : Ioo (-1 : ℝ) 1 × S.reverse.interval) :
    S.reverse.box q =
      S.box (⟨-q.1, by constructor <;> linarith [q.1.property.1, q.1.property.2]⟩,
        ⟨q.2, by simpa using q.2.property⟩) :=
  (rfl)

@[simp]
theorem range_box_reverse : range S.reverse.box = range S.box := by
  refine Subset.antisymm (range_subset_iff.2 fun q ↦ by rw [box_reverse]; exact mem_range_self _)
    (range_subset_iff.2 fun q ↦ ⟨(⟨-q.1, neg_mem_Ioo q.1.property⟩, q.2), by simp [box_reverse]⟩)

theorem height_reverse {x : X} (hx : x ∈ range S.box) : S.reverse.height x = -S.height x := by
  rw [← range_box_reverse] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [height_box, box_reverse, height_box, neg_neg]

theorem coord_reverse {x : X} (hx : x ∈ range S.box) : S.reverse.coord x = S.coord x := by
  rw [← range_box_reverse] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [coord_box, box_reverse, coord_box]

@[simp]
theorem arc_reverse : S.reverse.arc = S.arc := by
  ext x
  rw [mem_arc_iff, S.mem_arc_iff, range_box_reverse]
  exact and_congr_right fun hx ↦ by rw [height_reverse _ hx, neg_eq_zero]

end Transversal

/-- A point `y` *has a transversal* for the flow `ψ` and the map `j` when `j y` lies on the arc of
some transversal for `(ψ, j)`. -/
def HasTransversal (ψ : Flow ℝ Y) (j : Y → X) (y : Y) : Prop :=
  ∃ S : ψ.Transversal j, j y ∈ S.arc

variable {ψ : Flow ℝ Y} {j : Y → X} {y : Y}

/-- A point has a transversal exactly when it is mapped onto the arc of some transversal. -/
theorem hasTransversal_iff : ψ.HasTransversal j y ↔ ∃ S : ψ.Transversal j, j y ∈ S.arc :=
  .rfl

/-- A point mapped onto the arc of a transversal has a transversal. -/
theorem Transversal.hasTransversal (S : ψ.Transversal j) (h : j y ∈ S.arc) :
    ψ.HasTransversal j y :=
  ⟨S, h⟩

/-- A point with a transversal is not a fixed point. -/
theorem HasTransversal.exists_apply_ne (h : ψ.HasTransversal j y) : ∃ t, ψ t y ≠ y :=
  let ⟨S, hS⟩ := h
  S.exists_apply_ne_of_mem_arc hS

/-- A point with a transversal for a flow has one for the reversed flow. -/
theorem HasTransversal.reverse (h : ψ.HasTransversal j y) : ψ.reverse.HasTransversal j y :=
  let ⟨S, hS⟩ := h
  ⟨S.reverse, S.arc_reverse ▸ hS⟩

end Flow

namespace TauCeti

open Flow

/-- Every point of `ℝ × ℝ` has a transversal for the horizontal translation flow
`(t, (a, b)) ↦ (a + t, b)`: the vertical line through the point, with box map
`(r, s) ↦ (p.1 + r, s)` on `(-1, 1) × ℝ` and height `x ↦ x.1 - p.1`. -/
theorem hasTransversal_constantVelocityFlow (p : ℝ × ℝ) :
    (constantVelocityFlow ((1, 0) : ℝ × ℝ)).HasTransversal id p := by
  let β : Ioo (-1 : ℝ) 1 × (univ : Set ℝ) → ℝ × ℝ := fun q ↦ (p.1 + q.1, q.2)
  have hβ : IsOpenEmbedding β :=
    ((Homeomorph.addLeft p.1).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_univ.isOpenEmbedding_subtypeVal)
  refine (Transversal.ofHeight univ isOpen_univ ordConnected_univ univ_nonempty β hβ
    (fun x ↦ x.1 - p.1) (fun q ↦ by simp [β]) fun y₀ ⟨q₀, hq₀, hy₀⟩ ↦ ?_).hasTransversal
    (by simpa using ⟨0, Transversal.zero_mem_Ioo, p.2, by simp [β]⟩)
  have hy₀₁ : y₀.1 = p.1 := by
    have := congrArg Prod.fst hy₀
    simp only [β, id] at this
    rw [← this, hq₀.out, add_zero]
  refine ⟨1 / 2, by norm_num, eventually_of_mem (continuous_fst.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (a := p.1 - 1 / 2) (b := p.1 + 1 / 2) (by linarith) (by linarith)))
    fun y hy ↦ ⟨fun t ht ↦ ?_, fun t₁ _ t₂ _ hlt ↦ ?_⟩⟩
  · refine ⟨(⟨y.1 + t - p.1, ?_, ?_⟩, ⟨y.2, trivial⟩), ?_⟩
    · linarith [hy.1, ht.1]
    · linarith [hy.2, ht.2]
    · ext <;> simp [β]
  · simpa [constantVelocityFlow_apply] using hlt

end TauCeti
