/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Preconnected fibres and clopen images

A morphism with clopen image is surjective when its image meets each fibre of a morphism
with preconnected fibres. This applies to clopen images containing a section of the base map.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A morphism with clopen image is surjective if its image meets every fibre of a map
with preconnected fibres. -/
theorem Scheme.Hom.surjective_of_isClopen_range {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ S)
    (hconn : ∀ s : S, PreconnectedSpace (p.fiber s)) (hf : IsClopen (Set.range f))
    (hmeet : ∀ s : S, (p.fiberι s ⁻¹' Set.range f).Nonempty) : Surjective f := by
  refine ⟨fun y ↦ ?_⟩
  let _ := hconn (p y)
  have hfull : p.fiberι (p y) ⁻¹' Set.range f = Set.univ :=
    (hf.preimage (p.fiberι (p y)).continuous).eq_univ (hmeet (p y))
  have hy : p.asFiber y ∈ p.fiberι (p y) ⁻¹' Set.range f := hfull ▸ Set.mem_univ _
  rwa [Set.mem_preimage, p.fiberι_asFiber] at hy

end AlgebraicGeometry
