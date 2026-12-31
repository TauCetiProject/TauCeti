/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.Tube

/-!
# Sobolev paths between two points of a manifold, and their charts

Let `N` be a manifold modelled on a finite-dimensional space `E`, let `x, y ∈ N`, and let
`1 ≤ p < ∞`. The space `P^{1,p}(x, y)` of Sobolev paths from `x` to `y`
(`TauCeti.SobolevPathSpace`) consists of the paths `β : ℝ → N` of the form
`β s = (Θ (s, ξ s)).2`, for a tube `Θ` from `x` to `y` and a path `ξ ∈ W^{1,p}(ℝ, E)` with graph in
the domain of `Θ`.

Each tube `Θ` gives a chart (`TauCeti.IsPathTube.sobolevChart`). It is defined on all paths in
`P^{1,p}(x, y)` with graph in the image of `Θ`, even when they are given by another tube, and it
takes values in an open subset of `W^{1,p}(ℝ, E)`. This, and the smoothness of the changes of
charts, have the same reason: the change of coordinates between two tubes is stationary near `±∞`
and fixes the origin there, so its superposition operator acts smoothly on `W^{1,p}(ℝ, E)`. The
space and its charts do not depend on the choice of a metric on `N`. The definition of the space
only needs `E` to be complete; the charts use that `E` is finite-dimensional (`ProperSpace E`).

## Main definitions

* `TauCeti.SobolevPathSpace`: the space `P^{1,p}(x, y)`.
* `TauCeti.IsPathTube.core`: the path `s ↦ (Θ (s, 0)).2`, at the origin of the chart of `Θ`.
* `TauCeti.IsPathTube.sobolevChart`: the chart of a tube.

## Main results

* `TauCeti.IsPathTube.toZeroAtInfty_sobolevChart_apply`,
  `TauCeti.IsPathTube.sobolevChart_symm_apply`: the chart and its inverse, pointwise.
* `TauCeti.IsPathTube.mk_toZeroAtInfty_sobolevChart_mem_trans_symm_source`: a path in the domains of
  two charts has its graph in the domain of the change of coordinates between the tubes.
* `TauCeti.IsPathTube.snd_apply_sobolevChart`: the tube sends the chart value of a path back to the
  path.
* `TauCeti.IsPathTube.eqOn_sobolevChart_symm_trans`: a change of charts is a superposition operator.
* `TauCeti.IsPathTube.contDiffOn_sobolevChart_symm_trans`: the changes of charts are smooth, on the
  open sets of `TauCeti.IsPathTube.isOpen_sobolevChart_symm_trans_source`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Filter Set TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ (⊤ : ℝ≥0∞)} {x y : N}

section CompleteSpace

variable [CompleteSpace E]

/-- The space `P^{1,p}(x, y)` of **Sobolev paths** from `x` to `y` in a manifold: the paths
`s ↦ (Θ (s, ξ s)).2` for a tube `Θ` from `x` to `y` and `ξ ∈ W^{1,p}(ℝ, E)` with graph in the
domain of `Θ`. -/
structure SobolevPathSpace (J : ModelWithCorners ℝ E H) (hp : p ≠ (⊤ : ℝ≥0∞)) (x y : N) where
  /-- The underlying path. Use the coercion to a function instead. -/
  toFun : ℝ → N
  /-- The path is given by a Sobolev path in a tube. -/
  exists_isPathTube' : ∃ (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (ξ : SobolevPath p E),
    IsPathTube J x y Θ ∧ ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source ∧
      Θ (s, toZeroAtInfty hp ξ s) = (s, toFun s)

namespace SobolevPathSpace

instance : FunLike (SobolevPathSpace J hp x y) ℝ N where
  coe := toFun
  coe_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl

@[ext]
theorem ext {β β' : SobolevPathSpace J hp x y} (h : ∀ s, β s = β' s) : β = β' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : ℝ → N) (h) : ⇑(⟨f, h⟩ : SobolevPathSpace J hp x y) = f :=
  rfl

/-- Every element of the path space is given by a Sobolev path in a tube. -/
theorem exists_isPathTube (β : SobolevPathSpace J hp x y) :
    ∃ (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (ξ : SobolevPath p E),
      IsPathTube J x y Θ ∧ ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source ∧
        Θ (s, toZeroAtInfty hp ξ s) = (s, β s) :=
  β.exists_isPathTube'

end SobolevPathSpace

namespace IsPathTube

variable {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- The path of the path space given by a Sobolev path with graph in the domain of a tube. -/
private def ofSobolevPath (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞)) (ξ : SobolevPath p E)
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source) : SobolevPathSpace J hp x y :=
  ⟨fun s ↦ (Θ (s, toZeroAtInfty hp ξ s)).2, Θ, ξ, h, fun s ↦ ⟨hξ s, h.apply_mk (hξ s)⟩⟩

private theorem ofSobolevPath_apply (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞))
    (ξ : SobolevPath p E) (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source) (s : ℝ) :
    h.ofSobolevPath hp ξ hξ s = (Θ (s, toZeroAtInfty hp ξ s)).2 :=
  rfl

/-- The **core** `s ↦ (Θ (s, 0)).2` of a tube, as an element of the path space. -/
def core (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞)) : SobolevPathSpace J hp x y :=
  h.ofSobolevPath hp 0 fun s ↦ by simpa using h.mk_zero_mem s

@[simp]
theorem core_apply (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞)) (s : ℝ) :
    h.core hp s = (Θ (s, 0)).2 := by
  rw [core, ofSobolevPath_apply, map_zero, zero_apply]

end IsPathTube

end CompleteSpace

/-! ### The chart of a tube -/

namespace IsPathTube

variable [ProperSpace E] {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- The change of coordinates between two tubes has a superposition operator on Sobolev paths,
which is computed pointwise. -/
private theorem toZeroAtInfty_lineSuperposition_transition (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') {ξ : SobolevPath p E}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ (Θ.trans Θ'.symm).source) (s : ℝ) :
    toZeroAtInfty hp (lineSuperposition hp (pathTubeTransition Θ Θ') ξ) s =
      pathTubeTransition Θ Θ' (s, toZeroAtInfty hp ξ s) := by
  obtain ⟨a, b, hs, ha, hb⟩ := h.exists_isStationaryAtEnds_pathTubeTransition h'
  exact toZeroAtInfty_lineSuperposition_apply hp hs (Θ.trans Θ'.symm).open_source
    ((h.contDiffOn_pathTubeTransition h').of_le (by simp)) ha hb hξ s

/-- A path of the path space with graph in the image of a tube is given by a Sobolev path in this
tube, even if it is defined by another one. -/
private theorem exists_sobolevPath (h : IsPathTube J x y Θ) {β : SobolevPathSpace J hp x y}
    (hβ : ∀ s, (s, β s) ∈ Θ.target) :
    ∃ ξ : SobolevPath p E, ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source ∧
      Θ (s, toZeroAtInfty hp ξ s) = (s, β s) := by
  obtain ⟨Θ', ξ', h', hξ'⟩ := β.exists_isPathTube
  have hmem (s : ℝ) : (s, toZeroAtInfty hp ξ' s) ∈ (Θ'.trans Θ.symm).source := by
    refine h'.mk_mem_trans_symm_source_iff.2 ⟨(hξ' s).1, ?_⟩
    rw [(hξ' s).2]
    exact hβ s
  refine ⟨lineSuperposition hp (pathTubeTransition Θ' Θ) ξ', fun s ↦ ?_⟩
  rw [h'.toZeroAtInfty_lineSuperposition_transition h hmem, pathTubeTransition_apply, (hξ' s).2,
    ← h.symm_apply_mk (hβ s)]
  exact ⟨Θ.map_target (hβ s), Θ.right_inv (hβ s)⟩

/-- **The chart of a tube** on the space of Sobolev paths. It is defined on the paths `β` with graph
in the image of the tube `Θ`, and sends `β` to the Sobolev path `ξ` with `Θ (s, ξ s) = (s, β s)`.
Its image is the set of all Sobolev paths with graph in the domain of `Θ`. -/
def sobolevChart (h : IsPathTube J x y Θ) (hp : p ≠ (⊤ : ℝ≥0∞)) :
    PartialEquiv (SobolevPathSpace J hp x y) (SobolevPath p E) :=
  open Classical in
  { toFun := fun β ↦ if hβ : ∀ s, (s, β s) ∈ Θ.target then (h.exists_sobolevPath hβ).choose else 0
    invFun := fun ξ ↦ if hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source then
      h.ofSobolevPath hp ξ hξ else h.core hp
    source := {β | ∀ s, (s, β s) ∈ Θ.target}
    target := {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source}
    map_source' := fun β (hβ : ∀ s, (s, β s) ∈ Θ.target) s ↦ by
      rw [dite_eq_left hβ]
      exact ((h.exists_sobolevPath hβ).choose_spec s).1
    map_target' := fun ξ (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source) s ↦ by
      rw [dite_eq_left hξ, ofSobolevPath_apply, ← h.apply_mk (hξ s)]
      exact Θ.map_source (hξ s)
    left_inv' := fun β (hβ : ∀ s, (s, β s) ∈ Θ.target) ↦ by
      have hspec := (h.exists_sobolevPath hβ).choose_spec
      ext s
      rw [dite_eq_left hβ, dite_eq_left fun s ↦ (hspec s).1, ofSobolevPath_apply, (hspec s).2]
    right_inv' := fun ξ (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source) ↦ by
      have hmem : ∀ s, (s, h.ofSobolevPath hp ξ hξ s) ∈ Θ.target := fun s ↦ by
        rw [ofSobolevPath_apply, ← h.apply_mk (hξ s)]
        exact Θ.map_source (hξ s)
      have hspec := (h.exists_sobolevPath hmem).choose_spec
      rw [dite_eq_left hξ, dite_eq_left hmem]
      refine toZeroAtInfty_injective hp (ZeroAtInftyContinuousMap.ext fun s ↦ ?_)
      have := (hspec s).2
      rw [ofSobolevPath_apply, ← h.apply_mk (hξ s)] at this
      exact congrArg Prod.snd (Θ.injOn (hspec s).1 (hξ s) this) }

/-- The chart of a tube is defined on the paths with graph in the image of the tube. -/
@[simp]
theorem mem_sobolevChart_source (h : IsPathTube J x y Θ) {β : SobolevPathSpace J hp x y} :
    β ∈ (h.sobolevChart hp).source ↔ ∀ s, (s, β s) ∈ Θ.target :=
  Iff.rfl

/-- The image of the chart of a tube consists of the Sobolev paths with graph in its domain. -/
@[simp]
theorem mem_sobolevChart_target (h : IsPathTube J x y Θ) {ξ : SobolevPath p E} :
    ξ ∈ (h.sobolevChart hp).target ↔ ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source :=
  Iff.rfl

/-- On its image, the inverse of the chart of a tube is the path given by a Sobolev path in the
tube. -/
private theorem sobolevChart_symm_eq (h : IsPathTube J x y Θ) {ξ : SobolevPath p E}
    (hξ : ∀ s, (s, toZeroAtInfty hp ξ s) ∈ Θ.source) :
    (h.sobolevChart hp).symm ξ = h.ofSobolevPath hp ξ hξ := by
  rw [sobolevChart, PartialEquiv.coe_symm_mk, dite_eq_left hξ]

/-- The inverse of the chart of a tube applies the tube along the graph of a Sobolev path. -/
theorem sobolevChart_symm_apply (h : IsPathTube J x y Θ) {ξ : SobolevPath p E}
    (hξ : ξ ∈ (h.sobolevChart hp).target) (s : ℝ) :
    (h.sobolevChart hp).symm ξ s = (Θ (s, toZeroAtInfty hp ξ s)).2 := by
  rw [h.sobolevChart_symm_eq (h.mem_sobolevChart_target.1 hξ), ofSobolevPath_apply]

/-- The tube sends the Sobolev path which is the chart value of `β` back to `β`. -/
theorem snd_apply_sobolevChart (h : IsPathTube J x y Θ) {β : SobolevPathSpace J hp x y}
    (hβ : β ∈ (h.sobolevChart hp).source) (s : ℝ) :
    (Θ (s, toZeroAtInfty hp (h.sobolevChart hp β) s)).2 = β s := by
  rw [← h.sobolevChart_symm_apply ((h.sobolevChart hp).map_source hβ),
    (h.sobolevChart hp).left_inv hβ]

/-- The chart of a tube reads a path in the tube, pointwise. -/
theorem toZeroAtInfty_sobolevChart_apply (h : IsPathTube J x y Θ) {β : SobolevPathSpace J hp x y}
    (hβ : β ∈ (h.sobolevChart hp).source) (s : ℝ) :
    toZeroAtInfty hp (h.sobolevChart hp β) s = (Θ.symm (s, β s)).2 := by
  have hξ := (h.sobolevChart hp).map_source hβ
  rw [← h.snd_apply_sobolevChart hβ s, ← h.apply_mk (hξ s), Θ.left_inv (hξ s)]

/-- The core of a tube is the origin of its chart. -/
@[simp]
theorem sobolevChart_core (h : IsPathTube J x y Θ) : h.sobolevChart hp (h.core hp) = 0 := by
  have hmem : (0 : SobolevPath p E) ∈ (h.sobolevChart hp).target := fun s ↦ by
    simpa using h.mk_zero_mem s
  have : (h.sobolevChart hp).symm 0 = h.core hp := by
    ext s
    rw [h.sobolevChart_symm_apply hmem, core_apply, map_zero, zero_apply]
  rw [← this, (h.sobolevChart hp).right_inv hmem]

/-- The core of a tube lies in the domain of its chart. -/
theorem core_mem_sobolevChart_source (h : IsPathTube J x y Θ) :
    h.core hp ∈ (h.sobolevChart hp).source := fun s ↦ by
  rw [core_apply, ← h.apply_mk (h.mk_zero_mem s)]
  exact Θ.map_source (h.mk_zero_mem s)

/-- The image of the chart of a tube is open. -/
theorem isOpen_sobolevChart_target (h : IsPathTube J x y Θ) :
    IsOpen (h.sobolevChart hp).target := by
  obtain ⟨a, b, hs, -⟩ := h.exists_isStationaryAtEnds
  exact isOpen_setOf_forall_mk_mem hp hs Θ.open_source

/-- The domain of a change of charts consists of the Sobolev paths with graph in the domain of the
change of coordinates between the tubes. -/
theorem sobolevChart_symm_trans_source (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') :
    ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp)).source =
      {ξ | ∀ s, (s, toZeroAtInfty hp ξ s) ∈ (Θ.trans Θ'.symm).source} := by
  ext ξ
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
    mem_sobolevChart_target, mem_sobolevChart_source, h.mk_mem_trans_symm_source_iff,
    mem_ofPred_eq, forall_and]
  refine and_congr_right fun hξ ↦ forall_congr' fun s ↦ ?_
  rw [h.sobolevChart_symm_apply (h.mem_sobolevChart_target.2 hξ)]

/-- If a path lies in the domains of the charts of two tubes, its graph in the first tube lies in
the domain of the change of coordinates between the tubes. -/
theorem mk_toZeroAtInfty_sobolevChart_mem_trans_symm_source (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') {β : SobolevPathSpace J hp x y}
    (hβ : β ∈ (h.sobolevChart hp).source) (hβ' : β ∈ (h'.sobolevChart hp).source) (s : ℝ) :
    (s, toZeroAtInfty hp (h.sobolevChart hp β) s) ∈ (Θ.trans Θ'.symm).source := by
  have hmem := PartialEquiv.mem_symm_trans_source _ hβ hβ'
  rw [h.sobolevChart_symm_trans_source h'] at hmem
  exact hmem s

/-- A change of charts is the superposition operator of the change of coordinates between the
tubes. -/
theorem eqOn_sobolevChart_symm_trans (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') :
    EqOn ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp))
      (lineSuperposition hp (pathTubeTransition Θ Θ'))
      ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp)).source := by
  intro ξ hξ
  have hξ' := hξ
  rw [h.sobolevChart_symm_trans_source h'] at hξ'
  refine toZeroAtInfty_injective hp (ZeroAtInftyContinuousMap.ext fun s ↦ ?_)
  have hmem : (h.sobolevChart hp).symm ξ ∈ (h'.sobolevChart hp).source := hξ.2
  rw [h.toZeroAtInfty_lineSuperposition_transition h' hξ', PartialEquiv.trans_apply,
    h'.toZeroAtInfty_sobolevChart_apply hmem, h.sobolevChart_symm_apply hξ.1,
    ← h.apply_mk (hξ.1 s), pathTubeTransition_apply]

/-- The domain of a change of charts is open. -/
theorem isOpen_sobolevChart_symm_trans_source (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') :
    IsOpen ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp)).source := by
  obtain ⟨a, b, hs, -⟩ := h.exists_isStationaryAtEnds_pathTubeTransition h'
  rw [h.sobolevChart_symm_trans_source h']
  exact isOpen_setOf_forall_mk_mem hp hs (Θ.trans Θ'.symm).open_source

/-- **The changes of charts on the space of Sobolev paths are smooth.** -/
theorem contDiffOn_sobolevChart_symm_trans (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') :
    ContDiffOn ℝ ∞ ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp))
      ((h.sobolevChart hp).symm.trans (h'.sobolevChart hp)).source := by
  obtain ⟨a, b, hs, ha, hb⟩ := h.exists_isStationaryAtEnds_pathTubeTransition h'
  refine ContDiffOn.congr ?_ (h.eqOn_sobolevChart_symm_trans h')
  rw [h.sobolevChart_symm_trans_source h']
  exact contDiffOn_lineSuperposition hp hs (Θ.trans Θ'.symm).open_source (n := ⊤)
    (h.contDiffOn_pathTubeTransition h') ha hb

end IsPathTube

end TauCeti
