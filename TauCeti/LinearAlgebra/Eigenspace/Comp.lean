/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Eigenspaces of `g ∘ f` and `f ∘ g`

For linear maps `f : M → N` and `g : N → M` and a unit `μ`, the map `f` carries the
`μ`-eigenspace of `g ∘ f` isomorphically onto the `μ`-eigenspace of `f ∘ g`, with inverse
`μ⁻¹ • g`. In particular the two composites have the same eigenvalue multiplicities at every
nonzero eigenvalue over a field. The two composites also have the same nonzero spectrum, in any
dimension, which is Mathlib's `spectrum.nonzero_mul_comm` for maps between different modules.
Applied to `f = A` and `g = A†` this shows that the source and target Gram operators `A† A` and
`A A†` of a linear map between inner product spaces have the same nonzero eigenvalues with
multiplicity.

## Main declarations

* `Module.End.spectrum_comp_comm_sdiff_zero`: `g ∘ₗ f` and `f ∘ₗ g` have the same nonzero spectrum.
* `Module.End.eigenspaceCompEquiv`: the linear equivalence induced by `f` between the
  `μ`-eigenspaces of `g ∘ₗ f` and `f ∘ₗ g`.
* `Module.End.finrank_eigenspace_comp_comm`: the two eigenspaces have the same dimension.
* `Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id`: the conjugate `P ∘ₗ A ∘ₗ Q` of `A`
  by a map `P` with left inverse `Q` has the same eigenvalue multiplicities as `A` at every unit.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 1.3.22.
-/

public section

namespace Module.End

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The composites `g ∘ₗ f` and `f ∘ₗ g` have the same nonzero spectrum. This is
`spectrum.nonzero_mul_comm` for linear maps between two different spaces. -/
theorem spectrum_comp_comm_sdiff_zero (f : M →ₗ[K] N) (g : N →ₗ[K] M) :
    spectrum K (g ∘ₗ f : Module.End K M) \ {0} = spectrum K (f ∘ₗ g : Module.End K N) \ {0} := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_left fun hμ ↦ ?_
  lift μ to Kˣ using IsUnit.mk0 μ hμ
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← Units.smul_def, ← Units.smul_def,
    IsUnit.smul_sub_iff_sub_inv_smul, IsUnit.smul_sub_iff_sub_inv_smul, ← LinearMap.smul_comp,
    LinearMap.isUnit_one_sub_comp_comm, LinearMap.comp_smul]

end Field

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a unit `μ`, `f` restricts to a linear equivalence from the `μ`-eigenspace of `g ∘ₗ f`
onto the `μ`-eigenspace of `f ∘ₗ g`; the inverse is the restriction of `μ⁻¹ • g`. -/
noncomputable def eigenspaceCompEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    eigenspace (g ∘ₗ f) μ ≃ₗ[R] eigenspace (f ∘ₗ g) μ :=
  LinearEquiv.ofLinearMap
    (f.restrict fun _ hx ↦ mapsTo_genEigenspace_of_comp f (LinearMap.comp_assoc f g f) μ 1 hx)
    (((↑hμ.unit⁻¹ : R) • g).restrict fun _ hy ↦ Submodule.smul_mem _ _ <|
      mapsTo_genEigenspace_of_comp g (LinearMap.comp_assoc g f g) μ 1 hy)
    (by
      ext ⟨y, hy⟩
      rw [mem_eigenspace_iff, LinearMap.comp_apply] at hy
      simp [hy, smul_smul])
    (by
      ext ⟨x, hx⟩
      rw [mem_eigenspace_iff, LinearMap.comp_apply] at hx
      simp [hx, smul_smul])

@[simp]
theorem coe_eigenspaceCompEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (x : eigenspace (g ∘ₗ f) μ) : (eigenspaceCompEquiv f g hμ x : N) = f x :=
  (rfl)

@[simp]
theorem coe_eigenspaceCompEquiv_symm_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (y : eigenspace (f ∘ₗ g) μ) :
    ((eigenspaceCompEquiv f g hμ).symm y : M) = (↑hμ.unit⁻¹ : R) • g y :=
  (rfl)

/-- At a unit `μ`, the `μ`-eigenspaces of `g ∘ₗ f` and `f ∘ₗ g` have the same dimension. -/
theorem finrank_eigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    finrank R (eigenspace (g ∘ₗ f) μ) = finrank R (eigenspace (f ∘ₗ g) μ) :=
  (eigenspaceCompEquiv f g hμ).finrank_eq

/-- **Conjugation preserves the multiplicity of a unit eigenvalue.** If `Q ∘ₗ P = id`, then at a
unit `μ` the `μ`-eigenspaces of `P ∘ₗ A ∘ₗ Q` and of `A` have the same dimension. For instance,
`P A P⁻¹` and `A` have the same eigenvalue multiplicities at every unit. -/
theorem finrank_eigenspace_comp_comp_of_comp_eq_id (A : Module.End R M) {P : M →ₗ[R] N}
    {Q : N →ₗ[R] M} (hQP : Q ∘ₗ P = LinearMap.id) {μ : R} (hμ : IsUnit μ) :
    finrank R (eigenspace (P ∘ₗ A ∘ₗ Q) μ) = finrank R (eigenspace A μ) := by
  rw [← finrank_eigenspace_comp_comm P (A ∘ₗ Q) hμ, LinearMap.comp_assoc, hQP, LinearMap.comp_id]

end Module.End
