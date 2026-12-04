/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Idempotents

/-!
# The coordinate idempotents of a finite product of modules

For a finite family of modules `φ i`, the endomorphisms `single i ∘ proj i` of `Π i, φ i`, which
keep the `i`-th coordinate and kill the others, form a complete family of orthogonal idempotents
of the endomorphism ring (`LinearMap.completeOrthogonalIdempotents_single_comp_proj`). Relative
to this family, the component `e j * f * e i` of an endomorphism `f` is the map `φ i → φ j` read
off from `f`, so statements about block matrices of linear maps, such as triangularity, can be
phrased in the endomorphism ring: the component vanishes exactly when the map
`proj j ∘ f ∘ single i` does
(`LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff`). The block calculus of linear
maps between finite products is in `TauCeti.LinearAlgebra.Pi.Blocks`.
-/

public section

namespace LinearMap

variable (R : Type*) {ι : Type*} (φ : ι → Type*) [Semiring R] [∀ i, AddCommMonoid (φ i)]
  [∀ i, Module R (φ i)]

section Idempotents

variable [DecidableEq ι]

/-- The coordinate projections `single i ∘ proj i` of a finite product of modules form a complete
family of orthogonal idempotents of its endomorphism ring. -/
theorem completeOrthogonalIdempotents_single_comp_proj [Fintype ι] :
    CompleteOrthogonalIdempotents
      fun i ↦ (single R φ i ∘ₗ proj i : Module.End R ((i : ι) → φ i)) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j hij ↦ ?_, ?_⟩
  · ext k x l
    simp [Ne.symm hij]
  · ext k x l
    simp

/-- The component of an endomorphism of `Π i, φ i` relative to the coordinate idempotents vanishes
exactly when the map `φ i → φ j` read off from it vanishes. -/
theorem single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff
    (f : Module.End R ((i : ι) → φ i)) (i j : ι) :
    (single R φ j ∘ₗ proj j) * f * (single R φ i ∘ₗ proj i) = 0 ↔
      proj j ∘ₗ f ∘ₗ single R φ i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simpa using congr($h (Pi.single i x) j)
  · refine LinearMap.ext fun x ↦ ?_
    simpa using congr(Pi.single j ($h (x i)))

end Idempotents

end LinearMap
