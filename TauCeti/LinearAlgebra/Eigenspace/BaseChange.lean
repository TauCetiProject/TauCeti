/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Eigenspaces after flat extension of scalars

An eigenspace is the kernel of a scalar translate of an endomorphism. Flat extension of scalars
therefore carries it to the eigenspace at the image of its eigenvalue. This allows a spanning
family of eigenspaces over a larger field to descend when its eigenvalues lie in the ground field.
If the extension is faithfully flat, for instance an extension of fields, it also follows that an
element of the base ring is an eigenvalue after the extension exactly when it is one before.

## Main results

* `Module.End.eigenspace_baseChange_of_flat`: flat extension of scalars commutes with eigenspaces.
* `Module.End.hasEigenvalue_baseChange_algebraMap_iff`: faithfully flat extension of scalars
  preserves and reflects the eigenvalues in the base ring.
-/

public section

namespace Module.End

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Flat extension of scalars commutes with the eigenspace at a specified eigenvalue. -/
theorem eigenspace_baseChange_of_flat [Module.Flat R A] (f : End R M) (μ : R) :
    eigenspace (f.baseChange A) (algebraMap R A μ) = (f.eigenspace μ).baseChange A := by
  rw [eigenspace_def, eigenspace_def, ← LinearMap.ker_baseChange_of_flat]
  simp

/-- Faithfully flat extension of scalars preserves and reflects the eigenvalues of an endomorphism
that lie in the base ring. The module need not be finite. -/
@[simp]
theorem hasEigenvalue_baseChange_algebraMap_iff [Module.FaithfullyFlat R A] {f : End R M} {μ : R} :
    HasEigenvalue (f.baseChange A) (algebraMap R A μ) ↔ HasEigenvalue f μ := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, eigenspace_baseChange_of_flat,
    ← Submodule.baseChange_bot, ne_eq, Submodule.baseChange_inj]

end Module.End
