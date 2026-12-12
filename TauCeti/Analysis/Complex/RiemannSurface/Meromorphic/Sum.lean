/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic

/-!
# Meromorphy on a disjoint union

When an open embedding lifts the preferred chart at a point, both the coordinate
representative of a function and the point at which it is read agree with those for the
restriction. In particular, on a disjoint union one can compute meromorphy and order at an
injected point on the corresponding summand, without any compatibility assumption on the atlas.
-/

public section

open Topology

namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

section OpenEmbedding

variable {e : X → Y} {x : X}

private theorem chartData_of_lift_openEmbedding {A : Type*} (f : Y → A)
    (he : IsOpenEmbedding e)
    (h : chartAt ℂ (e x) = (chartAt ℂ x).lift_openEmbedding he) :
    f ∘ (chartAt ℂ (e x)).symm = (f ∘ e) ∘ (chartAt ℂ x).symm ∧
      chartAt ℂ (e x) (e x) = chartAt ℂ x x := by
  rw [h, OpenPartialHomeomorph.lift_openEmbedding_symm,
    OpenPartialHomeomorph.lift_openEmbedding_apply, Function.comp_assoc]
  exact ⟨rfl, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Y → E}

/-- Restriction along an open embedding preserves and reflects meromorphy at a point
whose preferred chart lifts to the preferred chart at its image. -/
theorem meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding (he : IsOpenEmbedding e)
    (h : chartAt ℂ (e x) = (chartAt ℂ x).lift_openEmbedding he) :
    MeromorphicAt f (e x) ↔ MeromorphicAt (f ∘ e) x := by
  obtain ⟨hf, hx⟩ := chartData_of_lift_openEmbedding f he h
  rw [meromorphicAt_def, meromorphicAt_def, hf, hx]

/-- Restriction along an open embedding preserves the order at a point whose preferred
chart lifts to the preferred chart at its image. -/
theorem meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding (he : IsOpenEmbedding e)
    (h : chartAt ℂ (e x) = (chartAt ℂ x).lift_openEmbedding he) :
    meromorphicOrderAt f (e x) = meromorphicOrderAt (f ∘ e) x := by
  obtain ⟨hf, hx⟩ := chartData_of_lift_openEmbedding f he h
  rw [meromorphicOrderAt_def, meromorphicOrderAt_def, hf, hx]

end OpenEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : X ⊕ Y → E}

/-- Meromorphy on the left summand is meromorphy of the restriction to it. -/
@[simp]
theorem meromorphicAt_sum_inl_iff {x : X} :
    MeromorphicAt f (.inl x) ↔ MeromorphicAt (f ∘ Sum.inl) x :=
  meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding IsOpenEmbedding.inl
    (ChartedSpace.sum_chartAt_inl x)

/-- Meromorphy on the right summand is meromorphy of the restriction to it. -/
@[simp]
theorem meromorphicAt_sum_inr_iff {y : Y} :
    MeromorphicAt f (.inr y) ↔ MeromorphicAt (f ∘ Sum.inr) y :=
  meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding IsOpenEmbedding.inr
    (ChartedSpace.sum_chartAt_inr y)

/-- Restricting to the left summand preserves the order at each of its points. -/
@[simp]
theorem meromorphicOrderAt_sum_inl {x : X} :
    meromorphicOrderAt f (.inl x) = meromorphicOrderAt (f ∘ Sum.inl) x :=
  meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding IsOpenEmbedding.inl
    (ChartedSpace.sum_chartAt_inl x)

/-- Restricting to the right summand preserves the order at each of its points. -/
@[simp]
theorem meromorphicOrderAt_sum_inr {y : Y} :
    meromorphicOrderAt f (.inr y) = meromorphicOrderAt (f ∘ Sum.inr) y :=
  meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding IsOpenEmbedding.inr
    (ChartedSpace.sum_chartAt_inr y)

end TauCeti.RiemannSurface
