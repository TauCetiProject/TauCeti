/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Laurent

/-!
# Regular quotients of graphs

For the graph of a linear automorphism the regular quotient recovers the original
module and the monodromy recovers the given automorphism. This identification is
natural in intertwining maps. It computes the regular quotient on the parameter
space of a periodic word, once the period relation is identified with a graph.
When the automorphism acts as the Laurent variable, `graphRelRegularLaurentEquiv`
recovers the original Laurent module.
-/

public section

namespace LinearMap

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : M →ₗ[R] M)

/-- The bi-infinite part of a graph only requires backward chains. -/
@[simp]
theorem relSharp_graph : f.graph.relSharp = f.graph.relInfiniteChain := by
  simp [relSharp_def]

/-- In a graph, the denominator consists of backward chain points eventually
killed by the map. -/
theorem relFlat_graph :
    f.graph.relFlat = f.graph.relInfiniteChain ⊓ f.graph.relInv.relFiniteChain := by
  simp [relFlat_def]

/-- A surjective endomorphism has bi-infinite trajectories through all points. -/
theorem relSharp_graph_eq_top_of_surjective (hf : Function.Surjective f) :
    f.graph.relSharp = ⊤ := by
  rw [relSharp_graph, f.relInfiniteChain_graph_eq_top_iff.mpr hf]

/-- An endomorphism with zero kernel has zero denominator. -/
theorem relFlat_graph_eq_bot_of_ker_eq_bot (hf : f.ker = ⊥) :
    f.graph.relFlat = ⊥ := by
  rw [relFlat_graph, f.relFiniteChain_relInv_graph_eq_bot_iff.mpr hf, inf_bot_eq]

end LinearMap

namespace LinearEquiv

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (e : M ≃ₗ[R] M)

/-- Every element lies on a bi-infinite trajectory of an automorphism. -/
theorem relSharp_graph : e.toLinearMap.graph.relSharp = ⊤ := by
  rw [LinearMap.relSharp_graph, relInfiniteChain_graph]

/-- Neither forward nor backward iteration of an automorphism kills a nonzero point. -/
@[simp]
theorem relFlat_graph : e.toLinearMap.graph.relFlat = ⊥ := by
  exact e.toLinearMap.relFlat_graph_eq_bot_of_ker_eq_bot
    (LinearMap.ker_eq_bot_of_injective e.injective)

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

namespace LinearEquiv

open LaurentPolynomial Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
  (e : M ≃ₗ[R] M) (he : ∀ x, e x = (T 1 : R[T;T⁻¹]) • x)

/-- If the automorphism acts as the Laurent variable, the regular quotient of its
graph recovers the given Laurent module. -/
noncomputable def graphRelRegularLaurentEquiv :
    e.toLinearMap.graph.RelRegular ≃ₗ[R[T;T⁻¹]] M where
  toAddEquiv := e.graphRelRegularEquiv.toAddEquiv
  map_smul' := e.graphRelRegularEquiv.toLinearMap.map_smul_of_map_T_one_smul
    (AlgHom.id R R[T;T⁻¹]) (fun x => by
      simp only [T_one_smul_relRegular, coe_toLinearMap,
        graphRelRegularEquiv_relRegularEquiv, he, AlgHom.id_apply])

@[simp]
theorem graphRelRegularLaurentEquiv_apply (x : e.toLinearMap.graph.RelRegular) :
    e.graphRelRegularLaurentEquiv he x = e.graphRelRegularEquiv x := (rfl)

@[simp]
theorem graphRelRegularLaurentEquiv_symm_apply (x : M) :
    (e.graphRelRegularLaurentEquiv he).symm x = e.graphRelRegularEquiv.symm x := (rfl)

end LinearEquiv
