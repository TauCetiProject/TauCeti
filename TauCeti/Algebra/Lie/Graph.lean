/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod

/-!
# Graphs of Lie algebra homomorphisms

This file packages the graph of a Lie algebra homomorphism as a Lie subalgebra of the product.
The underlying submodule is `LinearMap.graph`; preservation of the Lie bracket is exactly the
condition that the map is a Lie algebra homomorphism.

The API follows Mathlib's `MonoidHom.graph` and Tau Ceti's `MonoidHomClass.graphEquiv`
formalizations for group homomorphisms.

## Main definitions

* `LieHom.graph`: the graph of a Lie algebra homomorphism as a Lie subalgebra.
* `LieHom.graphEquiv`: the canonical Lie equivalence from the source to the graph.

## Main results

* `LieSubalgebra.eq_graph_iff`: recognition by the first projection and coordinate agreement.
* `LieHom.mem_graph_iff`: membership in the graph is equality with the image.
* `LieHom.graph_eq_range_prod`: the graph is the range of the product of the identity with the map.
-/

public section

universe u v w

variable {R : Type u} {L : Type v} {L₂ : Type w}
variable [CommRing R]
variable [LieRing L] [LieAlgebra R L]
variable [LieRing L₂] [LieAlgebra R L₂]

namespace LieHom

/-- The graph of a Lie algebra homomorphism, as a Lie subalgebra of the product. -/
def graph (f : L →ₗ⁅R⁆ L₂) : LieSubalgebra R (L × L₂) where
  toSubmodule := f.toLinearMap.graph
  lie_mem' {x y} hx hy := by
    simp only [LinearMap.graph, Set.mem_ofPred_eq, LieAlgebra.Prod.bracket_apply] at hx hy ⊢
    rw [hx, hy]
    exact (f.map_lie x.1 y.1).symm

/-- A pair belongs to the graph exactly when its second coordinate is the image of its first. -/
@[simp]
theorem mem_graph_iff (f : L →ₗ⁅R⁆ L₂) (x : L × L₂) :
    x ∈ f.graph ↔ x.2 = f x.1 :=
  Iff.rfl

/-- The graph of a Lie algebra homomorphism is the range of the product of the identity with
the homomorphism. -/
theorem graph_eq_range_prod (f : L →ₗ⁅R⁆ L₂) :
    f.graph = (LieHom.prod LieHom.id f).range := by
  rw [← LieSubalgebra.toSubmodule_inj]
  exact LinearMap.graph_eq_range_prod f.toLinearMap

/-- A Lie algebra is naturally equivalent to the graph of any homomorphism out of it. -/
def graphEquiv (f : L →ₗ⁅R⁆ L₂) : L ≃ₗ⁅R⁆ f.graph where
  toFun x := ⟨(x, f x), (f.mem_graph_iff _).2 rfl⟩
  invFun x := x.val.1
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  map_lie' {x y} := by ext <;> simp
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff _).1 x.property).symm)

/-- The canonical equivalence to the graph sends `x` to `(x, f x)`. -/
@[simp]
theorem coe_graphEquiv_apply (f : L →ₗ⁅R⁆ L₂) (x : L) :
    (f.graphEquiv x : L × L₂) = (x, f x) := (rfl)

/-- The inverse of the canonical equivalence to the graph is first-coordinate projection. -/
@[simp]
theorem graphEquiv_symm_apply (f : L →ₗ⁅R⁆ L₂) (x : f.graph) :
    f.graphEquiv.symm x = x.val.1 := (rfl)

end LieHom

namespace LieSubalgebra

/-- A Lie subalgebra is the graph of a given homomorphism exactly when its first projection
is surjective and its second coordinate agrees with that homomorphism. -/
theorem eq_graph_iff (S : LieSubalgebra R (L × L₂)) (f : L →ₗ⁅R⁆ L₂) :
    S = f.graph ↔ Function.Surjective (fun x : S ↦ x.val.1) ∧
      ∀ x : S, x.val.2 = f x.val.1 := by
  constructor
  · rintro rfl
    exact ⟨fun a ↦ ⟨⟨(a, f a), (f.mem_graph_iff _).mpr rfl⟩, rfl⟩,
      fun x ↦ (f.mem_graph_iff _).mp x.property⟩
  · rintro ⟨hf, hc⟩
    apply SetLike.ext
    rintro ⟨a, b⟩
    rw [f.mem_graph_iff]
    constructor
    · exact fun hz ↦ hc ⟨(a, b), hz⟩
    · intro hab
      obtain ⟨x, hx⟩ := hf a
      have he : x.val = (a, b) := Prod.ext hx ((hc x).trans ((congrArg f hx).trans hab.symm))
      exact he ▸ x.property

end LieSubalgebra
