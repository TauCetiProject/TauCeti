/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Interval.Basic

/-!
# Building orienting coordinates

Orientations of one-dimensional spaces by local coordinates (`TauCeti.IsOrientingCoordinates`) are
assembled here from pieces: coordinates on an open part `P'` of the space, and a coordinate at each
remaining point. This is how a compactified space of trajectories, whose interior is oriented by
coordinates and whose endpoints are given by half-open charts, is oriented as a whole before its
oriented endpoints are counted
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`).

* **Assembly.** Coordinates `ref z` on neighbourhoods of the points `z` of `P'` which pairwise order
  the space alike, together with coordinates at the points outside `P'` ordering the space like
  `ref z` near every other point `z`, orient the space
  (`TauCeti.exists_isOrientingCoordinates_of_forall_notMem`).
* **Pullback.** Orienting coordinates of a set `S` pull back along a continuous map which is
  injective on the open preimage of `S` (`TauCeti.exists_pullback_orientingCoordinates`), giving
  coordinates `TauCeti.IsPullbackCoordinates`; coordinates indexed by the points of `S` are first
  extended by `0` off `S` (`TauCeti.exists_extend_pullback_orientingCoordinates`). In the closure
  of the records of the points of `S`, when its other points are finitely many, the records of
  points of `S` form such an open preimage
  (`TauCeti.isOpen_setOf_mem_and_eventually_mem_of_closure_image_subset`, in
  `TauCeti.Topology.Closure`).
* **Coordinates at endpoints.** A half-open chart `[0, δ) ≃ₜ N` at a point `q` gives an injective
  path from `q` filling a neighbourhood of `q` (`TauCeti.exists_injOn_path_of_homeomorph_Ico`).
  Along it, a continuous function ordering the space like the coordinates near each point is
  injective (`TauCeti.injOn_comp_of_forall_eventually`, which reads injectivity off the pointwise
  monotonicity, `Set.OrdConnected.injOn_of_forall_lt_or_lt`). If moreover `s κ → -∞` at `q` for
  a sign `s`, and `ε κ` orders the space near every other point like the coordinates there, for a
  sign `ε`, then `ε s exp (s κ)`, set to `0` at `q`, is a coordinate at `q` with a local minimum
  there when `ε s = 1` and a local maximum when `ε s = -1`
  (`TauCeti.exists_orientingCoordinate_of_tendsto_atBot`): the orientation points into the space
  at `q` in the first case and out of it in the second.
* **Counting.** In a compact space assembled this way, with half-open charts at the endpoints
  (`TauCeti.HasHalfOpenCharts`) and coordinates there (`TauCeti.IsCoordinateNear`), the endpoints
  where the orientation points out are as many as those where it points in: their signs
  (`TauCeti.IsEndpointSign`) sum to zero
  (`TauCeti.finsum_mem_eq_zero_of_forall_exists_coordinate`).

## Main results

* `TauCeti.exists_isOrientingCoordinates_of_forall_notMem`: assembling orienting coordinates.
* `TauCeti.exists_pullback_orientingCoordinates`: pulling orienting coordinates back.
* `TauCeti.exists_extend_pullback_orientingCoordinates`: extending orienting coordinates of a set
  by `0` and pulling them back.
* `TauCeti.exists_orientingCoordinate_of_tendsto_atBot`: a coordinate at an endpoint from a
  function tending to `∓∞` there.
* `TauCeti.exists_orientingCoordinate_of_tendsto_comp_atBot`: the same, for a function read
  through maps to other spaces and tending to `∓∞` along a set of an ambient space.
* `TauCeti.finsum_mem_eq_zero_of_forall_exists_coordinate`: the signs of the endpoints of a compact
  oriented one-dimensional space, read off coordinates at the endpoints, sum to zero.
-/

public section

open Filter Function Set Topology

namespace TauCeti

/-! ### Assembling and pulling back orienting coordinates -/

/-- **Assembling orienting coordinates.** Let `P'` be a set of points of a space `Y` carrying
coordinates `ref z`, continuous and injective on open neighbourhoods `Uref z ⊆ P'` of `z`, any two
of which order `Y` alike near each common point. If every point `x ∉ P'` has a coordinate `ψ`,
continuous and injective on an open neighbourhood `V` of `x`, ordering `Y` like `ref z` near each
point `z ≠ x` of `V`, which lies in `P'`, and satisfying a property `Q x ψ`, then `Y` is oriented by
coordinates (`TauCeti.IsOrientingCoordinates`) whose coordinate at each `x ∉ P'` satisfies
`Q x`. -/
theorem exists_isOrientingCoordinates_of_forall_notMem {Y : Type*} [TopologicalSpace Y]
    {P' : Set Y} {ref : Y → Y → ℝ} {Uref : Y → Set Y}
    (hUref : ∀ z ∈ P', IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ P' ∧ ContinuousOn (ref z) (Uref z) ∧
      InjOn (ref z) (Uref z))
    (hcoh : ∀ x ∈ P', ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z, (ref x z < ref x w ↔ ref z z < ref z w))
    (Q : Y → (Y → ℝ) → Prop)
    (hend : ∀ x ∉ P', ∃ (V : Set Y) (ψ : Y → ℝ), IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧ (∀ z ∈ V, z ≠ x → z ∈ P' ∧ ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ ref z z < ref z w)) ∧
        Q x ψ) :
    ∃ (U : Y → Set Y) (φ : Y → Y → ℝ), IsOrientingCoordinates U φ ∧ ∀ x ∉ P', Q x (φ x) := by
  have hdata : ∀ x, ∃ (V : Set Y) (ψ : Y → ℝ), IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧ (∀ z ∈ V, z ∈ P' → ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ ref z z < ref z w)) ∧
        (∀ z ∈ V, z ∉ P' → z = x) ∧ (x ∉ P' → Q x ψ) := by
    intro x
    by_cases hx : x ∈ P'
    · obtain ⟨hUo, hUm, hUP, hUc, hUi⟩ := hUref x hx
      exact ⟨Uref x, ref x, hUo, hUm, hUc, hUi, fun z hz _ ↦ hcoh x hx z hz,
        fun z hz hzP ↦ absurd (hUP hz) hzP, fun h ↦ absurd hx h⟩
    obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hQ⟩ := hend x hx
    refine ⟨V, ψ, hVo, hxV, hψc, hψi, fun z hz hzP ↦ ?_, fun z hz hzP ↦ ?_, fun _ ↦ hQ⟩
    · by_cases hzx : z = x
      · exact absurd (hzx ▸ hzP) hx
      · exact (hψ z hz hzx).2
    · by_contra hzx
      exact hzP (hψ z hz hzx).1
  choose V ψ hVo hVm hψc hψi hψcoh hψq hψQ using hdata
  refine ⟨V, ψ, ⟨hVo, hVm, hψc, hψi, fun x y z hz ↦ ?_⟩, hψQ⟩
  by_cases hzP : z ∈ P'
  · filter_upwards [hψcoh x z hz.1 hzP, hψcoh y z hz.2 hzP] with w h₁ h₂
    exact h₁.trans h₂.symm
  · obtain rfl := hψq x z hz.1 hzP
    obtain rfl := hψq y _ hz.2 hzP
    exact .of_forall fun _ ↦ Iff.rfl

/-- Coordinates of a space `Y` near the points that a map `π : Y → Z` sends into a set `S`, read
through functions `g x` on `Z`: for each point `z` of `π ⁻¹' S`, the function `w ↦ g (π z) (π w)`
is continuous and injective on an open neighbourhood `Uref z ⊆ π ⁻¹' S` of `z`. These are the
coordinates given by `TauCeti.exists_pullback_orientingCoordinates`. -/
abbrev IsPullbackCoordinates {Y Z : Type*} [TopologicalSpace Y] (π : Y → Z) (S : Set Z)
    (g : Z → Z → ℝ) (Uref : Y → Set Y) : Prop :=
  ∀ z ∈ π ⁻¹' S, IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ π ⁻¹' S ∧
    ContinuousOn (fun w ↦ g (π z) (π w)) (Uref z) ∧ InjOn (fun w ↦ g (π z) (π w)) (Uref z)

/-- A coordinate `ψ` of a space `Y` near a point `x`, read against functions `G` on a space `Z`
through a map `π : Y → Z`: `ψ` is continuous and injective on an open neighbourhood `V` of `x`,
whose other points `z` are sent into a set `S`, and near each of them `ψ` orders `Y` as
`w ↦ G (π z) (π w)` does. These are the coordinates at the points outside `π ⁻¹' S` in
`TauCeti.exists_isOrientingCoordinates_of_forall_notMem`, for coordinates of the points of
`π ⁻¹' S` as in `TauCeti.IsPullbackCoordinates`. -/
structure IsCoordinateNear {Y Z : Type*} [TopologicalSpace Y] (π : Y → Z) (S : Set Z)
    (G : Z → Z → ℝ) (x : Y) (V : Set Y) (ψ : Y → ℝ) : Prop where
  /-- The domain of the coordinate is open. -/
  isOpen : IsOpen V
  /-- The domain of the coordinate contains the point. -/
  mem : x ∈ V
  /-- The coordinate is continuous on its domain. -/
  continuousOn : ContinuousOn ψ V
  /-- The coordinate is injective on its domain. -/
  injOn : InjOn ψ V
  /-- The other points of the domain are sent into `S`, and near them the coordinate orders the
  space as `G` does. -/
  forall_ne : ∀ z ∈ V, z ≠ x →
    π z ∈ S ∧ ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (π z) (π z) < G (π z) (π w))

/-- The sign `σ` of an endpoint `x` of a space, read off a coordinate `ψ` at `x`: it is `1` with a
local maximum of `ψ` at `x`, where the orientation points out of the space, and `-1` with a local
minimum, where it points into the space. -/
def IsEndpointSign {Y : Type*} [TopologicalSpace Y] (x : Y) (ψ : Y → ℝ) (σ : ℤ) : Prop :=
  σ = 1 ∧ IsLocalMax ψ x ∨ σ = -1 ∧ IsLocalMin ψ x

/-- An endpoint sign is `1` with a local maximum of the coordinate, or `-1` with a local minimum. -/
theorem isEndpointSign_iff {Y : Type*} [TopologicalSpace Y] {x : Y} {ψ : Y → ℝ} {σ : ℤ} :
    IsEndpointSign x ψ σ ↔ σ = 1 ∧ IsLocalMax ψ x ∨ σ = -1 ∧ IsLocalMin ψ x :=
  (Iff.rfl)

/-- The endpoint sign read off `ψ` is `1` exactly with a local maximum of `ψ`. -/
@[simp]
theorem isEndpointSign_one {Y : Type*} [TopologicalSpace Y] {x : Y} {ψ : Y → ℝ} :
    IsEndpointSign x ψ 1 ↔ IsLocalMax ψ x := by
  simp [isEndpointSign_iff]

/-- The endpoint sign read off `ψ` is `-1` exactly with a local minimum of `ψ`. -/
@[simp]
theorem isEndpointSign_neg_one {Y : Type*} [TopologicalSpace Y] {x : Y} {ψ : Y → ℝ} :
    IsEndpointSign x ψ (-1) ↔ IsLocalMin ψ x := by
  simp [isEndpointSign_iff]

/-- Every point `x` of a set `B` of a space `Y` has a half-open chart: a neighbourhood `N` of `x`
homeomorphic to a half-open interval `[0, δ)` by a homeomorphism sending `0` to `x`. -/
def HasHalfOpenCharts {Y : Type*} [TopologicalSpace Y] (B : Set Y) : Prop :=
  ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
    (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = x

/-- A set has half-open charts when each of its points has a neighbourhood homeomorphic to a
half-open interval `[0, δ)` by a homeomorphism sending `0` to it. -/
theorem hasHalfOpenCharts_iff {Y : Type*} [TopologicalSpace Y] {B : Set Y} :
    HasHalfOpenCharts B ↔ ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = x :=
  (Iff.rfl)

/-- **Pulling orienting coordinates back along a map injective on an open set.** Let `S` be a set
of a space `Z` oriented by coordinates `g x` (functions on `Z`, continuous at the points of their
domains `US x`), and `π : Y → Z` continuous, with `π ⁻¹' S` open and `π` injective on it. Then the
functions `w ↦ g (π z) (π w)` are continuous and injective on open neighbourhoods `Uref z ⊆ π ⁻¹' S`
of the points `z` of `π ⁻¹' S`, and any two of them order `Y` alike near each common point. -/
theorem exists_pullback_orientingCoordinates {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Set Z} {US : S → Set S} {g : Z → Z → ℝ}
    (hg : IsOrientingCoordinates US fun x z ↦ g x z)
    (hgc : ∀ x, ∀ z ∈ US x, ContinuousAt (g x) z) {π : Y → Z} (hπc : Continuous π)
    (hP' : IsOpen (π ⁻¹' S)) (hπi : InjOn π (π ⁻¹' S)) :
    ∃ Uref : Y → Set Y, IsPullbackCoordinates π S g Uref ∧
      ∀ x ∈ π ⁻¹' S, ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
        (g (π x) (π z) < g (π x) (π w) ↔ g (π z) (π z) < g (π z) (π w)) := by
  classical
  set Uref : Y → Set Y := fun z ↦
    if hz : π z ∈ S then {w | ∃ hw : π w ∈ S, (⟨π w, hw⟩ : S) ∈ US ⟨π z, hz⟩} else ∅ with hUref
  have hU : ∀ z (hz : π z ∈ S), Uref z = {w | ∃ hw : π w ∈ S, (⟨π w, hw⟩ : S) ∈ US ⟨π z, hz⟩} :=
    fun z hz ↦ by simp only [hUref, hz, ↓reduceDIte]
  refine ⟨Uref, fun z hz ↦ ?_, fun x hx z hz ↦ ?_⟩
  · obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hg.isOpen ⟨π z, hz⟩)
    have hUO : Uref z = π ⁻¹' S ∩ π ⁻¹' O := by
      rw [hU z hz]
      ext w
      exact ⟨fun ⟨hw, hwU⟩ ↦ ⟨hw, by rw [← hOU] at hwU; exact hwU⟩,
        fun ⟨hw, hwO⟩ ↦ ⟨hw, by rw [← hOU]; exact hwO⟩⟩
    refine ⟨hUO ▸ hP'.inter (hO.preimage hπc), by rw [hU z hz]; exact ⟨hz, hg.mem _⟩,
      hUO ▸ inter_subset_left, fun w hw ↦ ?_, fun w hw w' hw' hww' ↦ ?_⟩
    · rw [hU z hz] at hw
      obtain ⟨hwS, hwU⟩ := hw
      have hgw : ContinuousAt (g (π z)) (π w) := hgc ⟨π z, hz⟩ ⟨π w, hwS⟩ hwU
      exact (hgw.comp hπc.continuousAt).continuousWithinAt
    · rw [hU z hz] at hw hw'
      obtain ⟨hwS, hwU⟩ := hw
      obtain ⟨hw'S, hw'U⟩ := hw'
      exact hπi hwS hw'S (congrArg Subtype.val (hg.injOn _ hwU hw'U hww'))
  · rw [hU x hx] at hz
    obtain ⟨hzS, hzU⟩ := hz
    have hcoh := hg.coherent ⟨π x, hx⟩ ⟨π z, hzS⟩ ⟨π z, hzS⟩ ⟨hzU, hg.mem _⟩
    rw [eventually_nhds_subtype_iff S ⟨π z, hzS⟩
      (fun m ↦ g (π x) (π z) < g (π x) m ↔ g (π z) (π z) < g (π z) m)] at hcoh
    exact (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, hP'.mem_nhds hzS⟩).eventually hcoh

/-- **Pulling back orienting coordinates given on a set.** Let `S` be a set of a space `Z`
oriented by coordinates `g x` (functions on `Z` indexed by the points `x` of `S`, continuous at the
points of their domains `US x`), and `π : Y → Z` continuous, with `π ⁻¹' S` open and `π` injective
on it. Then `g`, extended by `0` off `S`, is a family `G` of functions on `Z` whose pullbacks
`w ↦ G (π z) (π w)` are coordinates of `Y` near the points of `π ⁻¹' S`
(`TauCeti.IsPullbackCoordinates`), any two of which order `Y` alike near each common point. -/
theorem exists_extend_pullback_orientingCoordinates {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Set Z} {US : S → Set S} {g : S → Z → ℝ}
    (hg : IsOrientingCoordinates US fun x z ↦ g x z)
    (hgc : ∀ x, ∀ z ∈ US x, ContinuousAt (g x) z) {π : Y → Z} (hπc : Continuous π)
    (hP' : IsOpen (π ⁻¹' S)) (hπi : InjOn π (π ⁻¹' S)) :
    ∃ (G : Z → Z → ℝ) (Uref : Y → Set Y), (∀ z (hz : z ∈ S), G z = g ⟨z, hz⟩) ∧
      IsPullbackCoordinates π S G Uref ∧ ∀ x ∈ π ⁻¹' S, ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z,
        (G (π x) (π z) < G (π x) (π w) ↔ G (π z) (π z) < G (π z) (π w)) := by
  classical
  set G : Z → Z → ℝ := fun z ↦ if hz : z ∈ S then g ⟨z, hz⟩ else fun _ ↦ 0 with hG_def
  have hG (z : Z) (hz : z ∈ S) : G z = g ⟨z, hz⟩ := by simp only [hG_def, hz, ↓reduceDIte]
  have hgG : IsOrientingCoordinates US fun x z ↦ G x z := by
    convert hg using 3 with x z
    rw [hG x x.property]
  obtain ⟨Uref, hUref, hcoh⟩ := exists_pullback_orientingCoordinates hgG
    (fun x z hz ↦ by rw [hG x x.property]; exact hgc x z hz) hπc hP' hπi
  exact ⟨G, Uref, hG, hUref, hcoh⟩

/-! ### Coordinates at endpoints -/

/-- **A path from an endpoint.** A half-open chart `e : [0, δ) ≃ₜ N` at a point `q`, with `N` a
neighbourhood of `q`, gives, for any neighbourhood `G` of `q`, a path `γ` on some `[0, δ')`,
continuous and injective, starting at `q` and staying in `G`, whose image contains an open
neighbourhood of `q`. -/
theorem exists_injOn_path_of_homeomorph_Ico {X : Type*} [TopologicalSpace X] {q : X}
    {N : Set X} (hN : N ∈ 𝓝 q) {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = q) {G : Set X} (hG : G ∈ 𝓝 q) :
    ∃ (γ : ℝ → X) (δ' : ℝ), 0 < δ' ∧ γ 0 = q ∧ ContinuousOn γ (Ico 0 δ') ∧
      InjOn γ (Ico 0 δ') ∧ MapsTo γ (Ico 0 δ') G ∧
      ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ V ⊆ γ '' Ico 0 δ' := by
  classical
  -- The chart as a function on the reals.
  set γ : ℝ → X := fun u ↦ if hu : u ∈ Ico (0 : ℝ) δ then (e ⟨u, hu⟩ : X) else q with hγ
  have hγc : ContinuousOn γ (Ico 0 δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp e.continuous using 1
    funext u
    simp only [Set.domRestrict_apply, hγ, u.property, ↓reduceDIte, Function.comp_apply]
  have hγi : InjOn γ (Ico 0 δ) := fun u hu v hv huv ↦ by
    simp only [hγ, hu, hv, ↓reduceDIte] at huv
    exact congrArg Subtype.val (e.injective (Subtype.ext huv))
  have hγ0 : γ 0 = q := by simp [hγ, he]
  -- An initial piece `[0, δ')` of the chart inside `interior N ∩ interior G`.
  set O := interior N ∩ interior G
  have hO : IsOpen O := isOpen_interior.inter isOpen_interior
  have hqO : q ∈ O := ⟨mem_interior_iff_mem_nhds.2 hN, mem_interior_iff_mem_nhds.2 hG⟩
  obtain ⟨δ'', hδ'', hδ''O⟩ : ∃ u ∈ Ioi (0 : ℝ), Ico 0 u ⊆ γ ⁻¹' O := by
    rw [← mem_nhdsGE_iff_exists_Ico_subset, ← nhdsWithin_Ico_eq_nhdsGE hδ]
    exact (hγc 0 (left_mem_Ico.2 hδ)).preimage_mem_nhdsWithin (hγ0 ▸ hO.mem_nhds hqO)
  set δ' := min δ'' δ
  have hIco : Ico 0 δ' ⊆ Ico 0 δ := Ico_subset_Ico_right (min_le_right _ _)
  have hIcoO : ∀ u ∈ Ico 0 δ', γ u ∈ O := fun u hu ↦
    hδ''O ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  -- The points of `N` whose chart coordinate is below `δ'` form an open set of `N`.
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (isOpen_lt
    (continuous_subtypeVal.comp e.symm.continuous) continuous_const :
      IsOpen {n : N | ((e.symm n : Ico (0 : ℝ) δ) : ℝ) < δ'})
  have he0 : e ⟨0, left_mem_Ico.2 hδ⟩ = ⟨q, mem_of_mem_nhds hN⟩ := Subtype.ext he
  refine ⟨γ, δ', lt_min hδ'' hδ, hγ0, hγc.mono hIco, hγi.mono hIco,
    fun u hu ↦ interior_subset (hIcoO u hu).2, O ∩ W, hO.inter hW, ⟨hqO, ?_⟩, ?_⟩
  · have : (⟨q, mem_of_mem_nhds hN⟩ : N) ∈ Subtype.val ⁻¹' W := by
      rw [hWe, mem_ofPred_eq, ← he0, Homeomorph.symm_apply_apply]
      exact lt_min hδ'' hδ
    exact this
  · -- Every point of `O ∩ W` is `γ u` for some `u ∈ [0, δ')`.
    intro w hw
    have hwN : w ∈ N := interior_subset hw.1.1
    have hlt : ((e.symm ⟨w, hwN⟩ : Ico (0 : ℝ) δ) : ℝ) < δ' := by
      have : (⟨w, hwN⟩ : N) ∈ Subtype.val ⁻¹' W := hw.2
      rwa [hWe] at this
    refine ⟨e.symm ⟨w, hwN⟩, ⟨(e.symm ⟨w, hwN⟩).property.1, hlt⟩, ?_⟩
    simp only [hγ, (e.symm ⟨w, hwN⟩).property, ↓reduceDIte, Subtype.coe_eta,
      Homeomorph.apply_symm_apply]

/-- **A function ordering a path like local coordinates is injective along it.** Let `γ` be a path,
continuous and injective on `[0, δ')`, through points of a set `P'` carrying functions `ref z`,
continuous and injective near `z`. If near each `γ u`, `u > 0`, the function `k` orders the space
as `ref (γ u)` does, on both sides, and `k` is continuous there, then `k ∘ γ` is injective on
`(0, δ')`. -/
theorem injOn_comp_of_forall_eventually {X : Type*} [TopologicalSpace X] {P' : Set X}
    {ref : X → X → ℝ} {Uref : X → Set X}
    (hUref : ∀ z ∈ P', IsOpen (Uref z) ∧ z ∈ Uref z ∧ ContinuousOn (ref z) (Uref z) ∧
      InjOn (ref z) (Uref z))
    {γ : ℝ → X} {δ' : ℝ} (hγc : ContinuousOn γ (Ico 0 δ')) (hγi : InjOn γ (Ico 0 δ'))
    {k : X → ℝ}
    (hγ : ∀ u ∈ Ioo 0 δ', γ u ∈ P' ∧ ContinuousAt k (γ u) ∧ ∀ᶠ w in 𝓝 (γ u),
      (k (γ u) < k w ↔ ref (γ u) (γ u) < ref (γ u) w) ∧
        (k w < k (γ u) ↔ ref (γ u) w < ref (γ u) (γ u))) :
    InjOn (k ∘ γ) (Ioo 0 δ') := by
  have hγu {u : ℝ} (hu : u ∈ Ioo 0 δ') : ContinuousAt γ u :=
    (hγc u (Ioo_subset_Ico_self hu)).continuousAt (Ico_mem_nhds hu.1 hu.2)
  refine ordConnected_Ioo.injOn_of_forall_lt_or_lt (fun u hu ↦ ?_) fun u hu ↦ ?_
  · exact (ContinuousAt.comp (g := k) (hγ u hu).2.1 (hγu hu)).continuousWithinAt
  · obtain ⟨hP, -, hord⟩ := hγ u hu
    obtain ⟨hUo, hUm, hUc, hUi⟩ := hUref _ hP
    -- Near `u`, the path stays in the domain of `ref (γ u)`, which is monotone along it.
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem ((hγu hu).preimage_mem_nhds (hUo.mem_nhds hUm)) (Ioo_mem_nhds hu.1 hu.2))
    have hJ : Ioo (u - η) (u + η) ⊆ γ ⁻¹' Uref (γ u) ∩ Ioo 0 δ' := fun v hv ↦
      hball (by rw [Real.ball_eq_Ioo]; exact hv)
    have hr := ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith)
      (f := fun v ↦ ref (γ u) (γ v))
      (hUc.comp (hγc.mono fun v hv ↦ Ioo_subset_Ico_self (hJ hv).2) fun v hv ↦ (hJ hv).1)
      fun v hv v' hv' hvv' ↦ hγi (Ioo_subset_Ico_self (hJ hv).2) (Ioo_subset_Ico_self (hJ hv').2)
        (hUi (hJ hv).1 (hJ hv').1 hvv')
    -- So `k ∘ γ` increases strictly across `u`, or decreases strictly across `u`.
    have hev := (hγu hu).eventually hord
    have hl : ∀ᶠ s in 𝓝[<] u, s ∈ Ioo (u - η) (u + η) ∧ s < u ∧
        (k (γ u) < k (γ s) ↔ ref (γ u) (γ u) < ref (γ u) (γ s)) ∧
        (k (γ s) < k (γ u) ↔ ref (γ u) (γ s) < ref (γ u) (γ u)) := by
      filter_upwards [Ioo_mem_nhdsLT (show u - η < u by linarith), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hev] with s hs hsu hs'
      exact ⟨⟨hs.1, hs.2.trans (by linarith)⟩, hsu, hs'⟩
    have hg : ∀ᶠ s in 𝓝[>] u, s ∈ Ioo (u - η) (u + η) ∧ u < s ∧
        (k (γ u) < k (γ s) ↔ ref (γ u) (γ u) < ref (γ u) (γ s)) ∧
        (k (γ s) < k (γ u) ↔ ref (γ u) (γ s) < ref (γ u) (γ u)) := by
      filter_upwards [Ioo_mem_nhdsGT (show u < u + η by linarith), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hev] with s hs hsu hs'
      exact ⟨⟨(by linarith : u - η < u).trans hs.1, hs.2⟩, hsu, hs'⟩
    have huJ : u ∈ Ioo (u - η) (u + η) := ⟨by linarith, by linarith⟩
    rcases hr with hr | hr
    · exact .inl ⟨hl.mono fun s hs ↦ hs.2.2.2.2 (hr hs.1 huJ hs.2.1),
        hg.mono fun s hs ↦ hs.2.2.1.2 (hr huJ hs.1 hs.2.1)⟩
    · exact .inr ⟨hl.mono fun s hs ↦ hs.2.2.1.2 (hr hs.1 huJ hs.2.1),
        hg.mono fun s hs ↦ hs.2.2.2.2 (hr huJ hs.1 hs.2.1)⟩

/-- **A coordinate at an endpoint from a function tending to infinity.** Let `q` be a point of a
space `X` with a half-open chart `e : [0, δ) ≃ₜ N` at it, and `P'` an open set not containing `q`
on whose points `z` functions `ref z`, continuous and injective near `z`, are given. Let `κ` be a
function, continuous at the points other than `q` near `q`, with `s κ → -∞` at `q` for a sign `s`,
and such that, for a sign `ε`, near every point `w ≠ q` close to `q` the function `ε κ` orders `X`
as `ref w` does. Then `ψ = ε s exp (s κ)`, set to `0` at `q`, is continuous and injective on a
neighbourhood `V` of `q`, orders `X` near every point `z ≠ q` of `V` as `ref z` does, and has a
local minimum at `q` if `ε s = 1` and a local maximum if `ε s = -1`. -/
theorem exists_orientingCoordinate_of_tendsto_atBot {X : Type*} [TopologicalSpace X] {P' : Set X}
    (hP' : IsOpen P') {q : X} (hqP : q ∉ P') {ref : X → X → ℝ} {Uref : X → Set X}
    (hUref : ∀ z ∈ P', IsOpen (Uref z) ∧ z ∈ Uref z ∧ ContinuousOn (ref z) (Uref z) ∧
      InjOn (ref z) (Uref z))
    {N : Set X} (hN : N ∈ 𝓝 q) {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = q) {κ : X → ℝ} {ε s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : s = 1 ∨ s = -1)
    (hnear : ∀ᶠ w in 𝓝 q, w ≠ q → w ∈ P' ∧ ContinuousAt κ w ∧
      ∀ᶠ w' in 𝓝 w, (ε * κ w < ε * κ w' ↔ ref w w < ref w w') ∧
        (ε * κ w' < ε * κ w ↔ ref w w' < ref w w))
    (hlim : Tendsto (fun w ↦ s * κ w) (𝓝[≠] q) atBot) :
    ∃ (V : Set X) (ψ : X → ℝ), IsOpen V ∧ q ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ q → z ∈ P' ∧ ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ ref z z < ref z w)) ∧
      (ε * s = 1 → IsLocalMin ψ q) ∧ (ε * s = -1 → IsLocalMax ψ q) := by
  classical
  set ψ : X → ℝ := fun w ↦ if w = q then 0 else ε * s * Real.exp (s * κ w) with hψ
  -- `ψ` orders the points other than `q` as `ε κ` does, and vanishes only at `q`.
  have hψq : ψ q = 0 := by simp [hψ]
  have hψw {w : X} (hw : w ≠ q) : ψ w = ε * s * Real.exp (s * κ w) := by simp [hψ, hw]
  have hψ_lt {w w' : X} (hw : w ≠ q) (hw' : w' ≠ q) : ψ w < ψ w' ↔ ε * κ w < ε * κ w' := by
    rw [hψw hw, hψw hw']
    rcases hε with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [Real.exp_lt_exp, neg_lt_neg_iff]
  have hψ_ne {w : X} (hw : w ≠ q) : ψ w ≠ 0 := by
    rw [hψw hw]
    exact mul_ne_zero (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
      (by rcases hs with rfl | rfl <;> norm_num)) (Real.exp_pos _).ne'
  -- A path from `q` along which the hypotheses hold.
  obtain ⟨γ, δ', hδ', hγ0, hγc, hγi, hγG, V, hVo, hqV, hVγ⟩ :=
    exists_injOn_path_of_homeomorph_Ico hN hδ e he hnear
  have hγne : ∀ u ∈ Ioo 0 δ', γ u ≠ q := fun u hu h ↦
    hu.1.ne' (hγi (Ioo_subset_Ico_self hu) (left_mem_Ico.2 hδ') (h.trans hγ0.symm))
  have hinj := injOn_comp_of_forall_eventually (k := fun w ↦ ε * κ w) hUref hγc hγi
    fun u hu ↦ by
      obtain ⟨hP, hκ, hord⟩ := hγG (Ioo_subset_Ico_self hu) (hγne u hu)
      exact ⟨hP, continuousAt_const.mul hκ, hord⟩
  have hVG : ∀ z ∈ V, z ≠ q → z ∈ P' ∧ ContinuousAt κ z ∧ ∀ᶠ w' in 𝓝 z,
      (ε * κ z < ε * κ w' ↔ ref z z < ref z w') ∧ (ε * κ w' < ε * κ z ↔ ref z w' < ref z z) :=
    fun z hz hzq ↦ by
      obtain ⟨u, hu, rfl⟩ := hVγ hz
      exact hγG hu hzq
  refine ⟨V, ψ, hVo, hqV, fun z hz ↦ ?_, fun w hw w' hw' hww' ↦ ?_, fun z hz hzq ↦ ?_,
    fun h1 ↦ .of_forall fun w ↦ ?_, fun h1 ↦ .of_forall fun w ↦ ?_⟩
  · -- Continuity: away from `q` by that of `κ`, and at `q` since `s κ → -∞` there.
    by_cases hzq : z = q
    · subst hzq
      refine (continuousWithinAt_compl_self.1 ?_).continuousWithinAt
      rw [ContinuousWithinAt, hψq]
      refine (by simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (ε * s) :
        Tendsto (fun w ↦ ε * s * Real.exp (s * κ w)) (𝓝[≠] z) (𝓝 0)).congr'
          (eventually_nhdsWithin_of_forall fun w hw ↦ (hψw hw).symm)
    · obtain ⟨hP, hκ, -⟩ := hVG z hz hzq
      refine ContinuousAt.continuousWithinAt ?_
      have hev : ψ =ᶠ[𝓝 z] fun w ↦ ε * s * Real.exp (s * κ w) := by
        filter_upwards [hP'.mem_nhds hP] with w hw
        exact hψw fun h ↦ hqP (h ▸ hw)
      exact ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hκ)))).congr hev.symm
  · -- Injectivity: `ψ` vanishes only at `q`, and away from `q` it is injective with `ε κ`.
    by_cases hwq : w = q
    · by_contra hne
      exact hψ_ne (fun h ↦ hne (hwq.trans h.symm)) (hww' ▸ hwq ▸ hψq)
    by_cases hw'q : w' = q
    · exact absurd (hww'.trans (hw'q ▸ hψq)) (hψ_ne hwq)
    obtain ⟨u, hu, rfl⟩ := hVγ hw
    obtain ⟨u', hu', rfl⟩ := hVγ hw'
    have hu0 : u ≠ 0 := fun h ↦ hwq (h ▸ hγ0)
    have hu'0 : u' ≠ 0 := fun h ↦ hw'q (h ▸ hγ0)
    rw [hinj ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu.2⟩ ⟨lt_of_le_of_ne hu'.1 (Ne.symm hu'0), hu'.2⟩
      (le_antisymm (not_lt.1 fun h ↦ ((hψ_lt hw'q hwq).2 h).ne hww'.symm)
        (not_lt.1 fun h ↦ ((hψ_lt hwq hw'q).2 h).ne hww'))]
  · -- Near a point other than `q`, `ψ` orders like `ε κ`, hence like `ref z`.
    obtain ⟨hP, -, hord⟩ := hVG z hz hzq
    refine ⟨hP, ?_⟩
    filter_upwards [hord, hP'.mem_nhds hP] with w hw hwP
    rw [hψ_lt hzq fun h ↦ hqP (h ▸ hwP)]
    exact hw.1
  · by_cases hwq : w = q
    · rw [hwq]
    · rw [hψq, hψw hwq, h1, one_mul]
      exact (Real.exp_pos _).le
  · by_cases hwq : w = q
    · rw [hwq]
    · rw [hψq, hψw hwq, h1, neg_one_mul, Left.neg_nonpos_iff]
      exact (Real.exp_pos _).le

/-- **A coordinate at an endpoint from a function tending to infinity in an ambient space.** This
is `TauCeti.exists_orientingCoordinate_of_tendsto_atBot` for a space `X` mapped continuously by `ι`
into an ambient space `Y`, the open set `P'` going into a set `R` and the coordinates and `κ` being
read through a continuous map `π : Y → Z`, `P'` going into a set `S`. The limit `s κ → -∞` and the
ordering of `S` by `ε κ` like `G` are required only along `R` near `ι q`, and on `S`. -/
theorem exists_orientingCoordinate_of_tendsto_comp_atBot {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {P' : Set X} (hP' : IsOpen P') {q : X} (hqP : q ∉ P')
    (hqP' : ∀ᶠ w in 𝓝[≠] q, w ∈ P') {ι : X → Y} (hι : Continuous ι) {π : Y → Z}
    (hπ : Continuous π) {R : Set Y} {S : Set Z} (hPR : ∀ w ∈ P', ι w ∈ R)
    (hPS : ∀ w ∈ P', π (ι w) ∈ S) {G : Z → Z → ℝ} {Uref : X → Set X}
    (hUref : ∀ z ∈ P', IsOpen (Uref z) ∧ z ∈ Uref z ∧
      ContinuousOn (fun w ↦ G (π (ι z)) (π (ι w))) (Uref z) ∧
      InjOn (fun w ↦ G (π (ι z)) (π (ι w))) (Uref z))
    {N : Set X} (hN : N ∈ 𝓝 q) {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = q) {κ : Z → ℝ} {ε s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : s = 1 ∨ s = -1) (hlim : Tendsto (fun y ↦ s * κ (π y)) (𝓝[R] (ι q)) atBot)
    (hκ : ∀ᶠ y in 𝓝[R] (ι q), ContinuousWithinAt κ S (π y) ∧
      ∀ᶠ z in 𝓝[S] (π y), (ε * κ (π y) < ε * κ z ↔ G (π y) (π y) < G (π y) z) ∧
        (ε * κ z < ε * κ (π y) ↔ G (π y) z < G (π y) (π y))) :
    ∃ (V : Set X) (ψ : X → ℝ), IsOpen V ∧ q ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ q → z ∈ P' ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (π (ι z)) (π (ι z)) < G (π (ι z)) (π (ι w)))) ∧
      (ε * s = 1 → IsLocalMin ψ q) ∧ (ε * s = -1 → IsLocalMax ψ q) := by
  -- Near `q`, the other points go into `R`.
  have hval : Tendsto ι (𝓝[≠] q) (𝓝[R] (ι q)) :=
    tendsto_nhdsWithin_iff.2 ⟨hι.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hqP'.mono hPR⟩
  -- So near `q`, `κ` is continuous on `X` and orders it like `G`.
  have hnear : ∀ᶠ w in 𝓝 q, w ≠ q → w ∈ P' ∧ ContinuousAt (fun w ↦ κ (π (ι w))) w ∧
      ∀ᶠ w' in 𝓝 w, (ε * κ (π (ι w)) < ε * κ (π (ι w')) ↔
          G (π (ι w)) (π (ι w)) < G (π (ι w)) (π (ι w'))) ∧
        (ε * κ (π (ι w')) < ε * κ (π (ι w)) ↔
          G (π (ι w)) (π (ι w')) < G (π (ι w)) (π (ι w))) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hqP'.and (hval.eventually hκ))] with w hw hwq
    obtain ⟨hwP, hwc, hwB⟩ := hw hwq
    have hπw : Tendsto (fun w ↦ π (ι w)) (𝓝 w) (𝓝[S] (π (ι w))) :=
      tendsto_nhdsWithin_iff.2 ⟨(hπ.comp hι).continuousAt,
        Filter.mem_of_superset (hP'.mem_nhds hwP) hPS⟩
    exact ⟨hwP, hwc.tendsto.comp hπw, hπw.eventually hwB⟩
  exact exists_orientingCoordinate_of_tendsto_atBot hP' hqP hUref hN hδ e he hε hs hnear
    (hlim.comp hval)

/-! ### The oriented count of the endpoints -/

/-- **The signs of the endpoints of a compact oriented one-dimensional space sum to zero.** Let `Y`
be a compact Hausdorff space with a set `B` of endpoints, described by local models as in
`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`: a
half-open interval at each point of `B`, and an open subset of a one-dimensional real normed space
at each other point. Let `ref z` be coordinates near the points `z ∉ B`, any two of which order `Y`
alike near each common point. If each `x ∈ B` has a coordinate `ψ` near it, ordering `Y` like
`ref z` near every other point `z` (`TauCeti.IsCoordinateNear`), and `σ x` is `1` with a local
maximum of `ψ` at `x`, or `-1` with a local minimum (`TauCeti.IsEndpointSign`), then the signs
`σ x` of the points `x ∈ B` sum to `0`. The sign is `1` where the orientation points out of `Y` and
`-1` where it points into `Y`. -/
theorem finsum_mem_eq_zero_of_forall_exists_coordinate {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Set Y}
    (hF : Module.finrank ℝ F = 1)
    (hB : HasHalfOpenCharts B) (hY : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N))
    {ref : Y → Y → ℝ} {Uref : Y → Set Y}
    (hUref : ∀ z ∉ B, IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ Bᶜ ∧ ContinuousOn (ref z) (Uref z) ∧
      InjOn (ref z) (Uref z))
    (hcoh : ∀ x ∉ B, ∀ z ∈ Uref x, ∀ᶠ w in 𝓝 z, (ref x z < ref x w ↔ ref z z < ref z w))
    {σ : Y → ℤ}
    (hσ : ∀ x ∈ B, ∃ (V : Set Y) (ψ : Y → ℝ), IsCoordinateNear id Bᶜ ref x V ψ ∧
      IsEndpointSign x ψ (σ x)) :
    ∑ᶠ x ∈ B, σ x = 0 := by
  -- The points of `B` are isolated in it, and it is closed, so they are finitely many.
  have hBfin : B.Finite := by
    have hBo : IsOpen Bᶜ := isOpen_iff_mem_nhds.2 fun z hz ↦
      Filter.mem_of_superset ((hUref z hz).1.mem_nhds (hUref z hz).2.1) (hUref z hz).2.2.1
    refine (isOpen_compl_iff.1 hBo).isCompact.finite (isDiscrete_iff_nhdsNE.2 fun x hx ↦ ?_)
    obtain ⟨V, ψ, hψ, -⟩ := hσ x hx
    exact (Filter.disjoint_principal_right.2 (mem_nhdsWithin.2
      ⟨V, hψ.isOpen, hψ.mem, fun z hz ↦ (hψ.forall_ne z hz.1 hz.2).1⟩)).eq_bot
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_of_forall_notMem (P' := Bᶜ) hUref hcoh
    (fun x ψ ↦ IsEndpointSign x ψ (σ x)) fun x hx ↦
      have ⟨V, ψ, hψ, hs⟩ := hσ x (not_not.1 hx)
      ⟨V, ψ, hψ.isOpen, hψ.mem, hψ.continuousOn, hψ.injOn, hψ.forall_ne, hs⟩
  have hQ' (x : Y) (hx : x ∈ B) := isEndpointSign_iff.1 (hQ x (not_not.2 hx))
  rw [hasHalfOpenCharts_iff] at hB
  -- The points of sign `1` are those where the coordinate has a local maximum.
  have hdir (x : Y) (hx : x ∈ B) :=
    hφ.isLocalMax_iff_and_isLocalMin_iff_of_forall_exists_homeomorph_Ico hF hB hY hx
      (A := σ x = 1) (A' := σ x = -1) ((hQ' x hx).imp And.left And.left)
      (fun h ↦ (hQ' x hx).elim And.right fun h' ↦ by omega)
      (fun h ↦ (hQ' x hx).elim (fun h' ↦ by omega) And.right)
  have hcount :=
    ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico hF hB hY hφ
  rw [sep_ext_iff.2 fun x hx ↦ (hdir x hx).1, sep_ext_iff.2 fun x hx ↦ (hdir x hx).2] at hcount
  rw [finsum_mem_eq_ncard_sub_ncard hBfin fun x hx ↦ (hQ' x hx).imp And.left And.left, hcount,
    sub_self]

end TauCeti
