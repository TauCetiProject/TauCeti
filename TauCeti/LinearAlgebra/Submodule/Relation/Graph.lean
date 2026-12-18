/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Map

/-!
# Regular quotients of graphs

For the graph of a linear automorphism the regular quotient recovers the original
module and the monodromy recovers the given automorphism. This identification is
natural in intertwining maps. It computes the regular quotient on the parameter
space of a periodic word, once the period relation is identified with a graph.

The chain calculations separate the roles of the kernel and surjectivity.
-/

public section

namespace LinearMap

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : M →ₗ[R] M)

/-- Starting at zero and following a linear map only reaches zero. -/
@[simp]
theorem relFiniteChain_graph : f.graph.relFiniteChain = ⊥ := by
  apply eq_bot_iff.mpr
  apply relFiniteChain_le
  simp

/-- Every input has an infinite forward trajectory under a linear map. -/
@[simp]
theorem relInfiniteChain_relInv_graph : f.graph.relInv.relInfiniteChain = ⊤ := by
  apply eq_top_iff.mpr
  apply le_relInfiniteChain
  simp

/-- The bi-infinite part of a graph only requires backward chains. -/
@[simp]
theorem relSharp_graph : f.graph.relSharp = f.graph.relInfiniteChain := by
  simp [relSharp_def]

/-- In a graph, the denominator consists of backward chain points eventually
killed by the map. -/
theorem relFlat_graph :
    f.graph.relFlat = f.graph.relInfiniteChain ⊓ f.graph.relInv.relFiniteChain := by
  simp [relFlat_def]

/-- Existence of an infinite backward chain at every point is equivalent to surjectivity. -/
theorem relInfiniteChain_graph_eq_top_iff :
    f.graph.relInfiniteChain = ⊤ ↔ Function.Surjective f := by
  constructor
  · intro h
    have e := f.graph.relImage_relInfiniteChain
    rwa [h, relImage_graph, Submodule.map_top, range_eq_top] at e
  · intro h
    apply eq_top_iff.mpr
    apply le_relInfiniteChain
    rw [relImage_graph, Submodule.map_top, range_eq_top.mpr h]

/-- The submodule of points eventually mapped to zero is zero exactly when
the kernel is zero. This also works for semimodules. -/
theorem relFiniteChain_relInv_graph_eq_bot_iff :
    f.graph.relInv.relFiniteChain = ⊥ ↔ f.ker = ⊥ := by
  constructor
  · intro h
    have e := f.graph.relInv.relImage_relFiniteChain
    rwa [h, relImage_relInv_graph, Submodule.comap_bot] at e
  · intro h
    apply eq_bot_iff.mpr
    apply relFiniteChain_le
    rw [relImage_relInv_graph, Submodule.comap_bot, h]

/-- A surjective endomorphism has bi-infinite trajectories through all points. -/
theorem relSharp_graph_eq_top_of_surjective (hf : Function.Surjective f) :
    f.graph.relSharp = ⊤ := by
  rw [relSharp_graph, f.relInfiniteChain_graph_eq_top_iff.mpr hf]

/-- An injective endomorphism has zero denominator. -/
theorem relFlat_graph_eq_bot_of_injective (hf : Function.Injective f) :
    f.graph.relFlat = ⊥ := by
  rw [relFlat_graph, f.relFiniteChain_relInv_graph_eq_bot_iff.mpr
    (LinearMap.ker_eq_bot_of_injective hf), inf_bot_eq]

end LinearMap

namespace LinearEquiv

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (e : M ≃ₗ[R] M)

/-- Every element admits an infinite backward trajectory under an automorphism. -/
@[simp]
theorem relInfiniteChain_graph : e.toLinearMap.graph.relInfiniteChain = ⊤ :=
  e.toLinearMap.relInfiniteChain_graph_eq_top_iff.mpr e.surjective

/-- Every element lies on a bi-infinite trajectory of an automorphism. -/
theorem relSharp_graph : e.toLinearMap.graph.relSharp = ⊤ := by
  rw [LinearMap.relSharp_graph, relInfiniteChain_graph]

/-- Neither forward nor backward iteration of an automorphism kills a nonzero point. -/
@[simp]
theorem relFlat_graph : e.toLinearMap.graph.relFlat = ⊥ := by
  exact e.toLinearMap.relFlat_graph_eq_bot_of_injective e.injective

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] M)

/-- The regular quotient of the graph of an automorphism identifies canonically
with the underlying module. -/
noncomputable def graphRelRegularEquiv : e.toLinearMap.graph.RelRegular ≃ₗ[R] M :=
  (Submodule.quotEquivOfEqBot _ (by simp [submoduleOf])).trans
    (LinearEquiv.ofTop _ (e.toLinearMap.relSharp_graph_eq_top_of_surjective e.surjective))

/-- The identification sends a class to its underlying vector. -/
@[simp]
theorem graphRelRegularEquiv_apply_mk (x : e.toLinearMap.graph.relSharp) :
    e.graphRelRegularEquiv (Submodule.Quotient.mk x) = x.val := by
  rw [graphRelRegularEquiv, trans_apply, quotEquivOfEqBot_apply_mk, ofTop_apply]

/-- The inverse identification takes the class of a vector. -/
@[simp]
theorem graphRelRegularEquiv_symm_apply (x : M) :
    e.graphRelRegularEquiv.symm x =
      Submodule.Quotient.mk (⟨x, e.relSharp_graph.ge mem_top⟩ : e.toLinearMap.graph.relSharp) := by
  apply e.graphRelRegularEquiv.injective
  rw [apply_symm_apply, graphRelRegularEquiv_apply_mk]

/-- The regular automorphism of the graph recovers the given automorphism. -/
theorem graphRelRegularEquiv_relRegularEquiv (z : e.toLinearMap.graph.RelRegular) :
    e.graphRelRegularEquiv (e.toLinearMap.graph.relRegularEquiv z) =
      e (e.graphRelRegularEquiv z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hx : e x ∈ e.toLinearMap.graph.relSharp := e.relSharp_graph.ge mem_top
  rw [relRegularEquiv_apply_mk _ (y := ⟨e x, hx⟩)
    ((e.toLinearMap.mem_graph_iff _).mpr rfl), graphRelRegularEquiv_apply_mk,
    graphRelRegularEquiv_apply_mk]

/-- The identification recovers intertwining maps as well as objects. -/
theorem graphRelRegularEquiv_relRegularMap (d : N ≃ₗ[R] N) (f : M →ₗ[R] N)
    (h : f.comp e.toLinearMap = d.toLinearMap.comp f) (z : e.toLinearMap.graph.RelRegular) :
    d.graphRelRegularEquiv (e.toLinearMap.graph.relRegularMap d.toLinearMap.graph f
      ((LinearMap.relMapsTo_graph_iff _ _ _ _).mpr h) z) = f (e.graphRelRegularEquiv z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp

end LinearEquiv
