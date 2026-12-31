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
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# Locally planar spaces

A space is locally planar if every point is the centre of an openly embedded plane. This expresses
that the space is a topological surface without boundary without choosing an atlas.

## Main definitions

* `TauCeti.IsLocallyPlanar`: every point of the space is the centre of an openly embedded plane.

## Main results

* `TauCeti.IsLocallyPlanar.exists_isOpenEmbedding_range_subset`: openly embedded planes in a given
  open set.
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

/-- In a locally planar space, every point of an open set `U` is the centre of a plane that is
openly embedded in `U`. -/
theorem IsLocallyPlanar.exists_isOpenEmbedding_range_subset {X : Type*} [TopologicalSpace X]
    (hX : IsLocallyPlanar X) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x ∧ Set.range e ⊆ U := by
  obtain ⟨e, he, rfl⟩ := hX x
  have hV : IsOpen (e ⁻¹' U) := hU.preimage he.continuous
  obtain ⟨κ, hκ, hκ0⟩ := hV.exists_isOpenEmbedding_apply_zero_eq (E := ℂ) hx
  refine ⟨fun z ↦ e (κ z), he.comp (hV.isOpenEmbedding_subtypeVal.comp hκ), by simp only [hκ0], ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (κ z).property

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

/-- A space is locally planar exactly when it can be charted on `ℂ`. -/
theorem isLocallyPlanar_iff_nonempty_chartedSpace {X : Type*} [TopologicalSpace X] :
    IsLocallyPlanar X ↔ Nonempty (ChartedSpace ℂ X) := by
  -- The inverses of the openly embedded planes are charts.
  refine ⟨fun h ↦ nonempty_chartedSpace_of_forall_exists_mem_source fun x ↦ ?_,
    fun ⟨_⟩ ↦ isLocallyPlanar_of_chartedSpace Complex.finrank_real_complex X⟩
  obtain ⟨e, he, he0⟩ := h x
  exact ⟨(he.toOpenPartialHomeomorph e).symm, by simpa using ⟨0, he0⟩⟩

end TauCeti
