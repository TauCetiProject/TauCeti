/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution

/-!
# Syzygies in minimal resolutions

Let `P` be a projective resolution of a module `M` over a ring, and let
`K = ker (P₀ ⟶ M)` be the first syzygy. Dropping the degree-zero term of `P` gives the projective
resolution `CategoryTheory.ProjectiveResolution.truncate` of `K`. This file records how
finiteness and minimality pass to the syzygy:

* if the terms of `P` are finite modules, so are `M`, `K` and the terms of the syzygy resolution;
* if `P` is minimal (over a commutative ring), then `K` lies in the Jacobson radical times `P₀`,
  since it is the image of the first differential `P₁ ⟶ P₀`. The syzygy resolution is then
  minimal as well, by `HomologicalComplex.IsMinimal.truncate_obj`, since its complex is the
  truncation of that of `P`.

Iterating this passes from `M` to its higher syzygies, as in the proof that minimal resolutions
over a hypersurface become periodic.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

section Ring

variable {R : Type u} [Ring R] {M : ModuleCat.{v} R} (P : ProjectiveResolution M)

/-- A module with a projective resolution whose degree-zero term is finite is finite, being a
quotient of that term. -/
theorem finite_of_finite_complex_X_zero [Module.Finite R (P.complex.X 0)] : Module.Finite R M :=
  -- The augmentation lands in `M` placed in degree zero, whose degree-zero term is `M`.
  Module.Finite.of_surjective (P.π.f 0).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The terms of the syzygy resolution of a resolution by finite modules are finite. -/
instance finite_truncate_complex_X [∀ i, Module.Finite R (P.complex.X i)] (i : ℕ) :
    Module.Finite R (P.truncate.complex.X i) := by
  rw [truncate_complex, ChainComplex.truncate_obj_X]
  infer_instance

/-- The first syzygy of a module is finite when the degree-one term of its resolution is finite,
being a quotient of that term. -/
instance finite_kernel [Module.Finite R (P.complex.X 1)] :
    Module.Finite R ↑(kernel (P.π.f 0)) :=
  have : Module.Finite R (P.truncate.complex.X 0) := by
    rw [truncate_complex, ChainComplex.truncate_obj_X]
    infer_instance
  Module.Finite.of_surjective (P.truncate.π.f 0).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

end Ring

section CommRing

variable {R : Type u} [CommRing R] {M : ModuleCat.{v} R} (P : ProjectiveResolution M)

/-- In a minimal resolution, the first syzygy lies in the Jacobson radical times `P₀`. -/
theorem range_kernel_ι_le_jacobson_smul (hP : P.complex.IsMinimal) :
    LinearMap.range (kernel.ι (P.π.f 0)).hom ≤ Ring.jacobson R • ⊤ := by
  -- The syzygy is the image of the first differential `P₁ ⟶ P₀`.
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.truncate.π.f 0)).1 inferInstance y
  have hz := congrArg (fun k ↦ k.hom z) P.truncate_π_f_zero_comp_kernel_ι
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hz
  rw [hz]
  exact hP.d_apply_mem 1 0 z

end CommRing

end CategoryTheory.ProjectiveResolution
