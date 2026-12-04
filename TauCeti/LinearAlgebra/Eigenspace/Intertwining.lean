/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Spectral differences from intertwining maps

A nonzero map `X : E →ₗ[K] F` satisfying `A (X w) = X (B w) + z • X w` forces `z` to be a
difference of spectral values of `A` and `B`, when `E` is finite-dimensional and `K` is
algebraically closed. The codomain `F` may be infinite-dimensional. This gives a spectral
obstruction to shifted intertwining, used to compute spectra of Sylvester operators.

## References

Adapted from `exists_sub_mem_spectrum_of_intertwining` in the Lean project
`lean-NASC` (https://github.com/bjbraams/lean-NASC), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`.
-/

public section

namespace Module.End

variable {K E F : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F]

/-- Let `X : E →ₗ[K] F` be a nonzero linear map from a finite-dimensional space over an
algebraically closed field, with `A (X w) = X (B w) + z • X w` for all `w`. Then `z = a - b` for
an eigenvalue `a` of `A` and an eigenvalue `b` of `B`. -/
theorem exists_sub_mem_spectrum_of_intertwining (A : End K F) (B : End K E) (X : E →ₗ[K] F)
    {z : K} (hX : X ≠ 0) (h : ∀ w, A (X w) = X (B w) + z • X w) :
    ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, z = a - b := by
  let U := LinearMap.range X
  have : Nontrivial U :=
    Submodule.nontrivial_iff_ne_bot.mpr fun he ↦ hX (LinearMap.range_eq_bot.mp he)
  have hAU : ∀ v ∈ U, A v ∈ U := by
    rintro _ ⟨w, rfl⟩
    exact ⟨B w + z • w, by rw [map_add, map_smul, h]⟩
  let A' : End K U := A.restrict hAU
  obtain ⟨a, ha⟩ := exists_eigenvalue A'
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hvA : A' v = a • v := mem_eigenspace_iff.mp hv.1
  have hne : (v : F) ≠ 0 := fun he ↦ hv.2 (Subtype.ext he)
  have ha' : A.HasEigenvector a (v : F) :=
    hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hvA), hne⟩
  refine ⟨a, (hasEigenvalue_of_hasEigenvector ha').mem_spectrum, a - z, ?_, by ring⟩
  by_contra hz
  let C : End K E := algebraMap K (End K E) (a - z) - B
  let D : End K U := algebraMap K (End K U) a - A'
  have hC : Function.Surjective C := ((isUnit_iff C).mp (spectrum.notMem_iff.mp hz)).2
  have hD : Function.Surjective D := by
    rintro ⟨_, w, rfl⟩
    obtain ⟨t, rfl⟩ := hC w
    refine ⟨⟨X t, LinearMap.mem_range_self X t⟩, Subtype.ext ?_⟩
    simp only [D, C, LinearMap.sub_apply, algebraMap_end_apply, Submodule.coe_sub,
      Submodule.coe_smul, LinearMap.coe_restrict_apply, A', map_sub, map_smul, h]
    abel
  have hzero : D v = D 0 := by
    simp only [D, LinearMap.sub_apply, algebraMap_end_apply, hvA, sub_self, map_zero]
  exact hv.2 (LinearMap.injective_iff_surjective.mpr hD hzero)

end Module.End
