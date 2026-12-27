/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Eigenspaces after flat extension of scalars

An eigenspace is the kernel of a scalar translate of an endomorphism. Flat extension of scalars
therefore carries it to the eigenspace at the image of its eigenvalue. This allows a spanning
family of eigenspaces over a larger field to descend when its eigenvalues lie in the ground field.
Flat extension also carries a decomposition into eigenspaces to one. If the extension is faithfully
flat, for instance an extension of fields, it also follows that an element of the base ring is an
eigenvalue after the extension exactly when it is one before.

## Main results

* `Module.End.tmul_mem_eigenspace_baseChange`: pure tensors with an eigenvector are eigenvectors of
  the extension, without flatness.
* `Module.End.eigenspace_baseChange_of_flat`: flat extension of scalars commutes with eigenspaces.
* `Module.End.isInternal_eigenspace_baseChange`: flat extension of scalars carries a decomposition
  into eigenspaces to one.
* `Module.End.hasEigenvalue_baseChange_algebraMap_iff`: faithfully flat extension of scalars
  preserves and reflects the eigenvalues in the base ring.
-/

public section

namespace Module.End

open scoped TensorProduct

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- If `x` is in the eigenspace of `f` at `μ`, then `a ⊗ x` is in the eigenspace of the extension of
`f` at the image of `μ`. Flatness is not needed. -/
theorem tmul_mem_eigenspace_baseChange {f : End R M} {μ : R} {x : M} (hx : x ∈ f.eigenspace μ)
    (a : A) : a ⊗ₜ[R] x ∈ eigenspace (f.baseChange A) (algebraMap R A μ) := by
  rw [mem_eigenspace_iff] at hx ⊢
  rw [LinearMap.baseChange_tmul, hx, algebraMap_smul, TensorProduct.tmul_smul]

/-- Flat extension of scalars commutes with the eigenspace at a specified eigenvalue. -/
theorem eigenspace_baseChange_of_flat [Module.Flat R A] (f : End R M) (μ : R) :
    eigenspace (f.baseChange A) (algebraMap R A μ) = (f.eigenspace μ).baseChange A := by
  rw [eigenspace_def, eigenspace_def, ← LinearMap.ker_baseChange_of_flat]
  simp

variable (A) in
/-- **Decompositions into eigenspaces after flat extension of scalars.** If the eigenspaces of `f`
at a family of eigenvalues decompose `M`, then the eigenspaces of the extension of `f` at their
images decompose `A ⊗ M`. -/
theorem isInternal_eigenspace_baseChange [Module.Flat R A] {ι : Type*} [DecidableEq ι]
    {f : End R M} {μ : ι → R} (h : DirectSum.IsInternal fun i ↦ f.eigenspace (μ i)) :
    DirectSum.IsInternal fun i ↦ eigenspace (f.baseChange A) (algebraMap R A (μ i)) := by
  simpa only [eigenspace_baseChange_of_flat] using DirectSum.IsInternal.baseChange (S := A) _ h

/-- Faithfully flat extension of scalars preserves and reflects the eigenvalues of an endomorphism
that lie in the base ring. The module need not be finite. -/
@[simp]
theorem hasEigenvalue_baseChange_algebraMap_iff [Module.FaithfullyFlat R A] {f : End R M} {μ : R} :
    HasEigenvalue (f.baseChange A) (algebraMap R A μ) ↔ HasEigenvalue f μ := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, eigenspace_baseChange_of_flat,
    ← Submodule.baseChange_bot, ne_eq, Submodule.baseChange_inj]

end Module.End
