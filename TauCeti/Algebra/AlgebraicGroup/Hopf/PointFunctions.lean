/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Coordinate functions on a group of points

Let `H` be a commutative Hopf algebra over a commutative semiring `k`, and let
`e : G ≃* (H →ₐ[k] k)` identify an abstract group `G` with the group of `k`-points of `H`. An
element `x` of `H` gives the function `g ↦ x(e g)` on `G`. These functions form an algebra, stable
under inversion on `G`.

## Main definitions

* `TauCeti.HopfAlgebra.pointFunctions`: the coordinate functions, as functions on `G`.

## Main results

* `TauCeti.HopfAlgebra.comp_inv_mem_pointFunctions`: they are stable under inversion.
-/

public section

open WithConv

namespace TauCeti

namespace HopfAlgebra

variable {k G H : Type*} [CommSemiring k] [Group G] [CommRing H] [HopfAlgebra k H]

/-- **The coordinate functions on a group of points**: for `e : G ≃* (H →ₐ[k] k)`, the functions
`g ↦ x(e g)` on `G` given by elements `x` of `H`. -/
noncomputable def pointFunctions (e : G ≃* WithConv (H →ₐ[k] k)) : Subalgebra k (G → k) :=
  (AlgHom.pi fun g ↦ (e g).ofConv).range

variable {e : G ≃* WithConv (H →ₐ[k] k)}

/-- A function on `G` is a coordinate function when an element of `H` takes its values. -/
theorem mem_pointFunctions {a : G → k} :
    a ∈ pointFunctions e ↔ ∃ x : H, ∀ g, (e g).ofConv x = a g := by
  simp [pointFunctions, funext_iff]

/-- An element of `H` gives a coordinate function. -/
theorem apply_mem_pointFunctions (x : H) : (fun g ↦ (e g).ofConv x) ∈ pointFunctions e :=
  mem_pointFunctions.mpr ⟨x, fun _ ↦ rfl⟩

/-- The coordinate functions are stable under inversion on the group, by the antipode. -/
theorem comp_inv_mem_pointFunctions {a : G → k} (ha : a ∈ pointFunctions e) :
    (fun g ↦ a g⁻¹) ∈ pointFunctions e := by
  obtain ⟨x, hx⟩ := mem_pointFunctions.mp ha
  exact mem_pointFunctions.mpr ⟨HopfAlgebra.antipode k x, fun g ↦ by
    rw [← hx, map_inv, WithConv.algHom_inv_def, ofConv_toConv, AlgHom.antipodeComp_apply]⟩

end HopfAlgebra

end TauCeti
