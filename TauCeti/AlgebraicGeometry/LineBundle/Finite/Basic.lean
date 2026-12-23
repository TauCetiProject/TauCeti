/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Triviality

/-!
# Local triviality of line bundles over finite morphisms

A line bundle on a scheme finite over a base is trivial on the preimage of an open
neighborhood of each point of the base.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme

universe u

/-- For a finite morphism `f : X ⟶ Y`, each point of `Y` has a neighborhood whose
inverse image trivializes a given line bundle on `X`. -/
theorem exists_preimage_trivialization_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (L : InvertibleSheaf X) (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧
      LineBundleClass.pullback (f ⁻¹ᵁ W).ι (LineBundleClass.mk L) = 1 := by
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by trivial)
  have hFU : f ⁻¹' ({y} : Set Y) ⊆ f ⁻¹ᵁ U := fun x hx ↦
    f.mem_preimage.mpr ((Set.mem_singleton_iff.mp hx).symm ▸ hyU)
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_subset_nonvanishingLocus_of_finite L.obj
    (hU.preimage f) (f.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField y)
    hFU
  let d := (f ⁻¹ᵁ U).ι
  have hV : ⊤ ≤ d ⁻¹ᵁ (f ⁻¹ᵁ U) := fun x _ ↦ x.property
  refine L.exists_trivialization_open_of_fiber_subset_nonvanishingLocus d
    (d.pullbackSectionsLE L.obj (f ⁻¹ᵁ U) ⊤ hV s) f f.isClosedMap y ?_
  intro x hx
  refine ⟨⟨x, hFU hx⟩, ?_, rfl⟩
  rw [d.nonvanishingLocus_pullbackSectionsLE hV s, top_inf_eq]
  exact hs hx

end TauCeti.AlgebraicGeometry.InvertibleSheaf
