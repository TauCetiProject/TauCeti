/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.Map
import all TauCeti.Geometry.Manifold.PLGroupoid.Map

/-!
# PL map germs on open subsets

PL maps and PL germs read on open subsets: a map between open subsets of model spaces that agrees
with a PL map of the ambient vector spaces is PL (`TauCeti.isPLMap_opens_of_isPLOn`), the
inclusion of an open subset does not change PL germs, and PL germs are local.
-/

open Function Set Filter Topology
open scoped Manifold

namespace TauCeti

variable {E F H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

private theorem chart_val {L : Type*} [TopologicalSpace L] {W : TopologicalSpace.Opens L}
    (a b : W) : chartAt L a b = (b : L) := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

/-- A continuous map between open subspaces of the models is PL when its ambient reading
agrees with an ambient PL map. -/
public theorem isPLMap_opens_of_isPLOn
    {U : TopologicalSpace.Opens H} {V : TopologicalSpace.Opens K}
    {f : U → V} (hf : Continuous f) {A : E → F} (hPL : IsPLOn A univ)
    (hA : ∀ x : U, J (f x : K) = A (I (x : H))) : IsPLMap I J f := by
  rw [isPLMap_iff_forall_isPLMapAt]
  intro x
  rw [isPLMapAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  have hxcoord : I (chartAt H x x) = I (x : H) := congrArg I (chart_val (W := U) x x)
  simp only [hxcoord]
  let S : Set E := I.symm ⁻¹' (chartAt H x).target ∩ range I
  have hxS : I (x : H) ∈ S := by
    refine ⟨?_, mem_range_self _⟩
    rw [mem_preimage, I.left_inv, ← chart_val (W := U) x x]
    exact (chartAt H x).map_source (mem_chart_source H x)
  have hread (z : E) (hz : z ∈ S) :
      (J ∘ chartAt K (f x) ∘ f ∘ (chartAt H x).symm ∘ I.symm) z = A z := by
    simp only [Function.comp_apply, chart_val (W := V), hA]
    rw [← chart_val (W := U) x ((chartAt H x).symm (I.symm z)), (chartAt H x).right_inv hz.1,
      I.right_inv hz.2]
  refine (((hPL.mono (subset_univ S)).isPLWithinAt hxS).congr hread
    (hread _ hxS)).mono_of_mem_nhdsWithin ?_
  exact inter_mem
    (mem_nhdsWithin_of_mem_nhds
      (((chartAt H x).open_target.preimage I.continuous_symm).mem_nhds hxS.1))
    self_mem_nhdsWithin

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]

/-- Restricting to an open neighborhood of the source preserves the PL germ. -/
public theorem isPLMapAt_comp_opens_val_iff {U : TopologicalSpace.Opens M}
    (f : M → N) (x : U) : IsPLMapAt I J (f ∘ Subtype.val) x ↔ IsPLMapAt I J f (x : M) := by
  unfold IsPLMapAt
  exact ((plWithinAtProp_localInvariantProp I J).liftPropAt_iff_comp_subtypeVal f x).symm

/-- Reading a map in an open target or in the ambient target gives the same PL germ. -/
public theorem isPLMapAt_opens_val_comp_iff {V : TopologicalSpace.Opens N}
    (f : M → V) (x : M) :
    IsPLMapAt I J (Subtype.val ∘ f) x ↔ IsPLMapAt I J f x := by
  rw [isPLMapAt_iff, isPLMapAt_iff]
  simp only [← IsInducing.subtypeVal.continuousAt_iff, TopologicalSpace.Opens.chartAt_eq,
    Function.comp_assoc]
  rfl

open Classical in
/-- Extend a map on an open set by a fixed value. The extension has the original PL germ
at each point of the open set. -/
public theorem isPLMapAt_extend_opens {U : TopologicalSpace.Opens M}
    (f : U → N) (fallback : N) (x : U) (hf : IsPLMapAt I J f x) :
    IsPLMapAt I J (fun z : M => if hz : z ∈ U then f ⟨z, hz⟩ else fallback) (x : M) := by
  let g : M → N := fun z => if hz : z ∈ U then f ⟨z, hz⟩ else fallback
  apply (isPLMapAt_comp_opens_val_iff g x).1
  have heq : g ∘ Subtype.val = f := by
    funext a
    simp [g, a.property]
  rw [heq]
  exact hf

/-- PL at a point depends only on the germ of the map there. -/
public theorem IsPLMapAt.congr_of_eventuallyEq {f g : M → N} {x : M}
    (h : IsPLMapAt I J f x) (heq : g =ᶠ[𝓝 x] f) : IsPLMapAt I J g x := by
  unfold IsPLMapAt at h ⊢
  exact (plWithinAtProp_localInvariantProp I J).liftPropAt_congr_of_eventuallyEq h heq

end TauCeti
