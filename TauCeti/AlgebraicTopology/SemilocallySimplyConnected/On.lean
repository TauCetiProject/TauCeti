/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Topology.Homotopy.TubeNeighborhood

/-!
# Semilocally simple connectivity: characterizations and path-homotopy-trivial neighbourhoods

This file characterizes the based pointwise predicate `SemilocallySimplyConnectedAt x` from
`TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic` by open neighbourhoods, by the
triviality of the map on fundamental groups induced by the inclusion of a neighbourhood, and by
homotopy of paths with a common endpoint, and shows that it pulls back along any map injective on
fundamental groups (`SemilocallySimplyConnectedAt.of_map_injective`). It introduces
`SemilocallySimplyConnectedOn`, and shows that on a locally path-connected space the based
condition yields open, path-connected, `IsPathHomotopyTrivial` neighbourhoods, in which *all*
loops, at every basepoint, are null-homotopic in the ambient space (the unbased form, Brazas,
Definition 2.2), which is what the universal-cover construction consumes.

Combined with the tube neighbourhoods of `TauCeti.Topology.Homotopy.TubeNeighborhood`, this shows
that path-homotopy classes are open in the compact-open topology
(`Path.isOpen_setOf_homotopic`), so that `Path.Homotopic.Quotient x y` is discrete
(`Path.Homotopic.Quotient.discreteTopology`).

It is adapted from the Mathlib drafts
[#31449](https://github.com/leanprover-community/mathlib4/pull/31449),
[#31576](https://github.com/leanprover-community/mathlib4/pull/31576), and
[#38292](https://github.com/leanprover-community/mathlib4/pull/38292) by Kim Morrison,
following the earlier Tau Ceti work in [#42](https://github.com/TauCetiProject/TauCeti/pull/42).

The final section shows with the same tubes that null-homotopy of a continuous family of loops,
with varying basepoints, is locally constant in the parameter (`isClopen_setOf_homotopic_refl`):
a loop near a given one lies in the same tube and is conjugate to it by a short path between the
basepoints (`TauCeti.eventually_exists_path_trans_homotopic_trans_of_semilocallySimplyConnectedOn`).
This is how contractibility of the periodic orbits of a flow is seen to be locally
constant along its fixed points.
-/

noncomputable section

open Filter Set Topology TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### SemilocallySimplyConnectedAt -/

/-- Characterization of `SemilocallySimplyConnectedAt x` by open neighbourhoods whose loops
based at `x` are null-homotopic in the ambient space. -/
public theorem semilocallySimplyConnectedAt_iff {x : X} :
    SemilocallySimplyConnectedAt x ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ γ : Path x x, range γ ⊆ U → γ.Homotopic (Path.refl x) := by
  constructor
  · intro h
    obtain ⟨U, hU, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp h
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hV_open, hxV, fun γ hγ ↦ hU_loops γ (hγ.trans hVU)⟩
  · rintro ⟨U, hU_open, hxU, hU_loops⟩
    exact semilocallySimplyConnectedAt_def.mpr ⟨U, hU_open.mem_nhds hxU, hU_loops⟩

/-- Characterization of `SemilocallySimplyConnectedAt x` by the fundamental group: the map
`π₁(U, x) → π₁(X, x)` induced by the inclusion of some neighbourhood `U` is trivial. -/
public theorem semilocallySimplyConnectedAt_iff_range_eq_bot {x : X} :
    SemilocallySimplyConnectedAt x ↔
      ∃ U ∈ 𝓝 x, ∀ hx : x ∈ U,
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))
          ⟨x, hx⟩).range = ⊥ := by
  constructor
  · intro h
    obtain ⟨U, hU, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp h
    refine ⟨U, hU, fun hx ↦ (TauCeti.FundamentalGroup.map_range_eq_bot_iff _ _).mpr fun γ ↦
      hU_loops _ ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (γ t).property
  · rintro ⟨U, hU, hU_triv⟩
    refine semilocallySimplyConnectedAt_def.mpr ⟨U, hU, fun γ hγ ↦ ?_⟩
    have hmem : ∀ t, γ t ∈ U := fun t ↦ hγ ⟨t, rfl⟩
    have h := (TauCeti.FundamentalGroup.map_range_eq_bot_iff ⟨Subtype.val, continuous_subtypeVal⟩
      (⟨x, mem_of_mem_nhds hU⟩ : U)).mp (hU_triv _) (γ.codRestrict hmem)
    rwa [Path.map_codRestrict] at h

/-- **Semilocal simple connectivity pulls back along a map that is injective on fundamental
groups.** If `f : C(X, Y)` induces an injective map `π₁(X, x) → π₁(Y, f x)` and `Y` is
semilocally simply connected at `f x`, then `X` is semilocally simply connected at `x`: the
preimage of a witnessing neighbourhood of `f x` witnesses the condition at `x`. -/
public theorem SemilocallySimplyConnectedAt.of_map_injective {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (hf : Function.Injective (FundamentalGroup.map f x))
    (h : SemilocallySimplyConnectedAt (f x)) : SemilocallySimplyConnectedAt x := by
  obtain ⟨U, hU, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp h
  refine semilocallySimplyConnectedAt_def.mpr
    ⟨f ⁻¹' U, f.continuous.continuousAt.preimage_mem_nhds hU, fun γ hγ ↦ ?_⟩
  have hnull := hU_loops (γ.map f.continuous) <| by
    rintro _ ⟨t, rfl⟩
    exact hγ ⟨t, rfl⟩
  -- The image of the class of `γ` is trivial, so the class of `γ` is trivial by injectivity.
  have key : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := by
    refine hf ?_
    rw [TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath,
      Path.map_refl, Path.Homotopic.Quotient.eq.mpr hnull]
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp
    (congrArg CategoryTheory.End.asHom key)

/-- **A space with a map to a semilocally simply connected space that is injective on all
fundamental groups is semilocally simply connected.** This covers the total space of a covering
map (`IsCoveringMap.semilocallySimplyConnectedSpace`) and a space homotopy equivalent to a
semilocally simply connected one (`ContinuousMap.HomotopyEquiv.semilocallySimplyConnectedSpace`).
-/
public theorem TauCeti.SemilocallySimplyConnectedSpace.of_map_injective {Y : Type*}
    [TopologicalSpace Y] [SemilocallySimplyConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ x, Function.Injective (FundamentalGroup.map f x)) :
    SemilocallySimplyConnectedSpace X :=
  ⟨fun x ↦ (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (f x)).of_map_injective
    f (hf x)⟩

/-- Characterization of `SemilocallySimplyConnectedAt x` by paths: some open neighbourhood `U`
of `x` has any two paths in `U` from `x` to a common endpoint homotopic in the ambient space. -/
public theorem semilocallySimplyConnectedAt_iff_paths {x : X} :
    SemilocallySimplyConnectedAt x ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ {u : X} (γ γ' : Path x u), range γ ⊆ U → range γ' ⊆ U → γ.Homotopic γ' := by
  rw [semilocallySimplyConnectedAt_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hU_loops u γ γ' hγ hγ' ↦ ?_, fun hU_paths γ hγ ↦ ?_⟩
  · -- `γ.trans γ'.symm` is a loop at `x` in `U`, hence null-homotopic.
    refine Path.Homotopic.of_trans_symm (hU_loops _ ?_)
    rw [Path.trans_range, Path.symm_range]
    exact union_subset hγ hγ'
  · refine hU_paths γ (Path.refl x) hγ ?_
    simpa using hγ ⟨0, γ.source⟩

/-! ### SemilocallySimplyConnectedOn -/

variable {s t : Set X} {x : X}

/-- A space is semilocally simply connected on `s` if it is semilocally simply connected
at every point of `s`. -/
public def SemilocallySimplyConnectedOn (s : Set X) : Prop :=
  ∀ x ∈ s, SemilocallySimplyConnectedAt x

/-- Extract the pointwise `SemilocallySimplyConnectedAt x` statement from
`SemilocallySimplyConnectedOn s` and `x ∈ s`. -/
public theorem SemilocallySimplyConnectedOn.at (h : SemilocallySimplyConnectedOn s) (hx : x ∈ s) :
    SemilocallySimplyConnectedAt x :=
  h x hx

/-- Semilocal simple connectivity on a set restricts to any subset. -/
public theorem SemilocallySimplyConnectedOn.mono (h : SemilocallySimplyConnectedOn t)
    (hst : s ⊆ t) : SemilocallySimplyConnectedOn s :=
  fun x hx ↦ h x (hst hx)

/-- Set-level characterization of `SemilocallySimplyConnectedOn`: every point of `s` has an
open neighbourhood in which every loop based at that point is null-homotopic in the ambient
space. -/
public theorem semilocallySimplyConnectedOn_iff :
    SemilocallySimplyConnectedOn s ↔
      ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ γ : Path x x, range γ ⊆ U → γ.Homotopic (Path.refl x) :=
  forall₂_congr fun _ _ ↦ semilocallySimplyConnectedAt_iff

/-- Set-level path characterization of `SemilocallySimplyConnectedOn`: every point `x` of `s` has
an open neighbourhood in which paths from `x` to a common endpoint are homotopic in the ambient
space. -/
public theorem semilocallySimplyConnectedOn_iff_paths :
    SemilocallySimplyConnectedOn s ↔
      ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ {u : X} (γ γ' : Path x u), range γ ⊆ U → range γ' ⊆ U → γ.Homotopic γ' :=
  forall₂_congr fun _ _ ↦ semilocallySimplyConnectedAt_iff_paths

/-- A semilocally simply connected space is semilocally simply connected on every subset. -/
public theorem SemilocallySimplyConnectedOn.of_semilocallySimplyConnectedSpace
    [SemilocallySimplyConnectedSpace X] (s : Set X) :
    SemilocallySimplyConnectedOn s :=
  fun x _ ↦ SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x

/-! ### Path-homotopy-trivial neighbourhoods -/

/-- In a locally path-connected space, a point at which the space is semilocally simply
connected has an open, path-connected, path-homotopy-trivial neighbourhood, as needed in the
construction of the universal cover. -/
public theorem SemilocallySimplyConnectedAt.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    [LocallyPathConnectedSpace X] {x : X} (h : SemilocallySimplyConnectedAt x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧ IsPathHomotopyTrivial U := by
  obtain ⟨U, hU_open, hxU, hU_loops⟩ := semilocallySimplyConnectedAt_iff.mp h
  refine ⟨pathComponentIn U x, hU_open.pathComponentIn x, mem_pathComponentIn_self hxU,
    isPathConnected_pathComponentIn hxU, isPathHomotopyTrivial_def.mpr fun a b p q hp hq ↦ ?_⟩
  refine Path.Homotopic.of_trans_symm ?_
  -- Conjugate the loop `p.trans q.symm` at `a` back to `x` along a path `α` in the component.
  obtain ⟨α, hα⟩ : JoinedIn U x a := hp ⟨0, p.source⟩
  refine Path.Homotopic.of_conj_nullhomotopic
    (hU_loops ((α.trans (p.trans q.symm)).trans α.symm) ?_)
  simp only [Path.trans_range, Path.symm_range, union_subset_iff]
  exact ⟨⟨range_subset_iff.mpr hα, hp.trans pathComponentIn_subset,
    hq.trans pathComponentIn_subset⟩, range_subset_iff.mpr hα⟩

/-- In a locally path-connected semilocally simply connected space, every point has an open,
path-connected, path-homotopy-trivial neighbourhood. -/
public theorem exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    [SemilocallySimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧ IsPathHomotopyTrivial U :=
  SemilocallySimplyConnectedAt.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)

/-! ### Discreteness of path-homotopy quotients -/

-- Ported from https://github.com/leanprover-community/mathlib4/pull/44184, stated here under the
-- weaker hypothesis of semilocal simple connectivity along the paths involved.

/-- In a locally path-connected space, a path along whose range the space is semilocally simply
connected lies in a tube. -/
public theorem Path.exists_isInTube_of_semilocallySimplyConnectedOn [LocallyPathConnectedSpace X]
    {x y : X} (γ : Path x y) (hγ : SemilocallySimplyConnectedOn (range γ)) :
    ∃ (n : ℕ) (part : unitInterval.Partition n) (T : Path.Tube X n), Path.IsInTube γ part T :=
  γ.exists_isInTube fun _ hz ↦ by
    obtain ⟨U, hU, hzU, -, hU_triv⟩ :=
      (hγ.at hz).exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    exact ⟨U, hU, hzU, hU_triv⟩

/-- In a locally path-connected space, if semilocal simple connectivity holds along every path
homotopic to `p`, then the set of paths homotopic to `p` is open in the compact-open topology. -/
public theorem Path.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {x y : X} (p : Path x y)
    (hslsc : ∀ q : Path x y, q.Homotopic p → SemilocallySimplyConnectedOn (range q)) :
    IsOpen {p' : Path x y | p'.Homotopic p} := by
  refine isOpen_iff_forall_mem_open.mpr fun q hq ↦ ?_
  obtain ⟨n, part, T, hq_tube⟩ := q.exists_isInTube_of_semilocallySimplyConnectedOn (hslsc q hq)
  exact ⟨{q' | Path.IsInTube q' part T}, fun q' hq' ↦ (hq'.homotopic hq_tube).trans hq,
    T.isOpen_setOf_isInTube_path part x y, hq_tube⟩

/-- In a semilocally simply connected, locally path-connected space, the set of paths homotopic
to a given path is open in the compact-open topology. -/
public theorem Path.isOpen_setOf_homotopic [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {x y : X} (p : Path x y) :
    IsOpen {p' : Path x y | p'.Homotopic p} :=
  p.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn fun q _ ↦
    .of_semilocallySimplyConnectedSpace (range q)

/-- In a locally path-connected space, if semilocal simple connectivity holds along every path
from `x` to `y`, the quotient of these paths by homotopy is discrete. -/
public theorem Path.Homotopic.Quotient.discreteTopology_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {x y : X}
    (hslsc : ∀ p : Path x y, SemilocallySimplyConnectedOn (range p)) :
    DiscreteTopology (Path.Homotopic.Quotient x y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  induction a using Quotient.inductionOn with
  | h p =>
    rw [Path.Homotopic.Quotient.isOpen_iff_preimage_mk]
    convert p.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn (fun q _ ↦ hslsc q) using 1
    exact Set.ext fun _ ↦ Path.Homotopic.Quotient.eq

/-- In a semilocally simply connected, locally path-connected space, the quotient of paths by
homotopy is discrete. -/
public instance (priority := 100) Path.Homotopic.Quotient.discreteTopology
    [SemilocallySimplyConnectedSpace X] [LocallyPathConnectedSpace X] {x y : X} :
    DiscreteTopology (Path.Homotopic.Quotient x y) :=
  discreteTopology_of_semilocallySimplyConnectedOn fun p ↦
    .of_semilocallySimplyConnectedSpace (range p)

/-! ### Null-homotopy of continuous families of loops -/

namespace TauCeti

/-- In a locally path-connected space, let `γ y` be a loop at `a y` depending continuously on a
parameter `y`, and suppose the space is semilocally simply connected along `γ y₀`. Then for `y`
near `y₀` the loop `γ y` is conjugate to `γ y₀`: there is a path `ρ` from `a y₀` to `a y` with
`γ y₀ · ρ` homotopic to `ρ · γ y`. -/
public theorem eventually_exists_path_trans_homotopic_trans_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {Y : Type*} [TopologicalSpace Y] {a : Y → X}
    (γ : ∀ y, Path (a y) (a y)) (hγ : Continuous ↿γ) {y₀ : Y}
    (hslsc : SemilocallySimplyConnectedOn (range (γ y₀))) :
    ∀ᶠ y in 𝓝 y₀, ∃ ρ : Path (a y₀) (a y), ((γ y₀).trans ρ).Homotopic (ρ.trans (γ y)) := by
  obtain ⟨n, part, T, hT⟩ := (γ y₀).exists_isInTube_of_semilocallySimplyConnectedOn hslsc
  -- Nearby loops lie in the same tube, with basepoints joined to `a y₀` inside the path component
  -- of `a y₀` in the intersection of the first and last vertex sets.
  have hx : a y₀ ∈ T.V 0 ∩ T.V (Fin.last n) := by
    have h₀ := hT.mem_V 0
    have h₁ := hT.mem_V (Fin.last n)
    rw [part.t_zero, Path.source] at h₀
    rw [part.t_last, Path.target] at h₁
    exact ⟨h₀, h₁⟩
  have hcurry : Continuous fun y ↦ (γ y).toContinuousMap :=
    (ContinuousMap.curry ⟨_, hγ⟩).continuous
  have ha : Continuous a :=
    (hγ.comp (continuous_id.prodMk (continuous_const (y := (0 : unitInterval))))).congr
      fun y ↦ (γ y).source
  have htube : ∀ᶠ y in 𝓝 y₀, Path.IsInTube (γ y) part T :=
    ((T.isOpen_setOf_isInTube part).preimage hcurry).mem_nhds hT
  have hW : ∀ᶠ y in 𝓝 y₀, a y ∈ pathComponentIn (T.V 0 ∩ T.V (Fin.last n)) (a y₀) :=
    (((T.isOpen_V 0).inter (T.isOpen_V _)).pathComponentIn _).preimage ha |>.mem_nhds
      (mem_pathComponentIn_self hx)
  filter_upwards [htube, hW] with y hy hyW
  have hρ : range hyW.somePath ⊆ T.V 0 ∩ T.V (Fin.last n) :=
    range_subset_iff.mpr hyW.somePath_mem
  exact ⟨hyW.somePath, hT.trans_homotopic_trans hy (hρ.trans inter_subset_left)
    (hρ.trans inter_subset_right)⟩

/-- In a locally path-connected space, let `γ y` be a loop at `a y` depending continuously on a
parameter `y`, and suppose the space is semilocally simply connected along `γ y₀`. Then for `y`
near `y₀` the loop `γ y` is null-homotopic exactly when `γ y₀` is. -/
public theorem eventually_homotopic_refl_iff_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {Y : Type*} [TopologicalSpace Y] {a : Y → X}
    (γ : ∀ y, Path (a y) (a y)) (hγ : Continuous ↿γ) {y₀ : Y}
    (hslsc : SemilocallySimplyConnectedOn (range (γ y₀))) :
    ∀ᶠ y in 𝓝 y₀, (γ y).Homotopic (Path.refl (a y)) ↔ (γ y₀).Homotopic (Path.refl (a y₀)) := by
  filter_upwards [eventually_exists_path_trans_homotopic_trans_of_semilocallySimplyConnectedOn γ
    hγ hslsc] with y ⟨_, h⟩
  constructor
  · intro hnull
    exact Path.Homotopic.trans_right_cancel <| h.trans <|
      (Path.Homotopic.trans_right_of_nullhomotopic hnull).trans (Path.Homotopic.refl_trans _).symm
  · intro hnull
    exact Path.Homotopic.trans_left_cancel <| h.symm.trans <|
      (Path.Homotopic.trans_left_of_nullhomotopic hnull).trans (Path.Homotopic.trans_refl _).symm

/-- **Null-homotopy of a continuous family of loops is locally constant.** In a semilocally simply
connected, locally path-connected space, let `γ y` be a loop at `a y` depending continuously on a
parameter `y`. The parameters at which the loop is null-homotopic form a clopen set. -/
public theorem isClopen_setOf_homotopic_refl [SemilocallySimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {Y : Type*} [TopologicalSpace Y] {a : Y → X}
    (γ : ∀ y, Path (a y) (a y)) (hγ : Continuous ↿γ) :
    IsClopen {y | (γ y).Homotopic (Path.refl (a y))} := by
  have h (y₀ : Y) := eventually_homotopic_refl_iff_of_semilocallySimplyConnectedOn γ hγ
    (.of_semilocallySimplyConnectedSpace (range (γ y₀)))
  refine ⟨isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun y₀ hy₀ ↦ ?_,
    isOpen_iff_mem_nhds.mpr fun y₀ hy₀ ↦ (h y₀).mono fun y hy ↦ hy.mpr hy₀⟩
  exact (h y₀).mono fun y hy hy' ↦ hy₀ (hy.mp hy')

end TauCeti

end
