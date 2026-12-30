/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# Locally planar spaces

A space is locally planar if every point is the centre of an openly embedded plane. This expresses
that the space is a topological surface without boundary without choosing an atlas.

## Main definitions

* `TauCeti.IsLocallyPlanar`: every point of the space is the centre of an openly embedded plane.

## Main results

* `TauCeti.isLocallyPlanar_of_chartedSpace`: a space charted on a two-dimensional real normed
  space, for instance on `ℂ` or on the Euclidean plane, is locally planar.
* `TauCeti.isLocallyPlanar_iff_nonempty_chartedSpace`: a space is locally planar exactly when it can
  be charted on `ℂ`.
-/

public section

open Topology

namespace TauCeti

/-- The space `X` is **locally planar** if for every point `x` there is an open embedding of the
plane into `X` that sends `0` to `x`. For Hausdorff second countable spaces this says that `X` is a
topological surface without boundary. -/
def IsLocallyPlanar (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x

/-- The definition of locally planar spaces, as an equivalence. -/
theorem isLocallyPlanar_iff {X : Type*} [TopologicalSpace X] :
    IsLocallyPlanar X ↔ ∀ x : X, ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x :=
  Iff.rfl

/-- A space charted on a two-dimensional real normed space, that is, a topological surface without
boundary, is locally planar. -/
theorem isLocallyPlanar_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :
    IsLocallyPlanar X := by
  intro x
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨κ, hκ, hκ0⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := E) (Set.mem_univ x)
  let L : ℂ ≃L[ℝ] E := .ofFinrankEq (Complex.finrank_real_complex.trans hE.symm)
  refine ⟨fun z ↦ κ (L z), isOpen_univ.isOpenEmbedding_subtypeVal.comp
    (hκ.comp L.toHomeomorph.isOpenEmbedding), ?_⟩
  simp only [L.map_zero, hκ0]

/-- A space is locally planar exactly when it can be charted on `ℂ`: the openly embedded planes are
the inverses of the charts. -/
theorem isLocallyPlanar_iff_nonempty_chartedSpace {X : Type*} [TopologicalSpace X] :
    IsLocallyPlanar X ↔ Nonempty (ChartedSpace ℂ X) := by
  refine ⟨fun h ↦ ?_, fun ⟨_⟩ ↦ isLocallyPlanar_of_chartedSpace Complex.finrank_real_complex X⟩
  choose e he he0 using h
  exact ⟨{
    atlas := Set.range fun x ↦ ((he x).toOpenPartialHomeomorph (e x)).symm
    chartAt := fun x ↦ ((he x).toOpenPartialHomeomorph (e x)).symm
    mem_chart_source := fun x ↦ by simpa using ⟨0, he0 x⟩
    chart_mem_atlas := fun x ↦ Set.mem_range_self x }⟩

end TauCeti
