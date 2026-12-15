/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Traceless self-adjoint endomorphisms annihilating a vector

Let `B` be a bilinear form on a module `M` and let `v` be a vector of `M`. The endomorphisms of
`M` that are self-adjoint for `B`, have trace zero and annihilate `v` make up a submodule
`LinearMap.BilinForm.tracelessSelfAdjointSubmodule B v` of the endomorphisms of `M`.

When `B` is symmetric and nondegenerate on a finite-dimensional space, `A ↦ B(A ·, ·)`
identifies the self-adjoint endomorphisms with the symmetric bilinear forms. Those annihilating
a vector `v` that is not isotropic are the symmetric forms on the orthogonal complement of `v`,
and the condition on the trace removes the multiples of the restriction of `B`. So this
submodule is the traceless part of the symmetric square of the orthogonal complement of `v`. No
dimension is computed here.

An equivalence `e` preserving `B` acts on the endomorphisms by conjugation. Conjugation
preserves self-adjointness and the trace, and it carries the endomorphisms annihilating `v` to
those annihilating `e v`.

## Main declarations

* `LinearMap.BilinForm.tracelessSelfAdjointSubmodule`: the traceless self-adjoint endomorphisms
  annihilating a vector.
* `LinearMap.IsOrthogonal.isSelfAdjoint_conj_iff`: conjugation by an equivalence preserving the
  form preserves self-adjointness.
* `LinearMap.IsOrthogonal.conj_mem_tracelessSelfAdjointSubmodule_iff`: conjugation by an
  equivalence `e` preserving the form carries the submodule at `v` to the submodule at `e v`.
-/

public section

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {A : Module.End R M} {v : M}

namespace BilinForm

variable (B v) in
/-- The endomorphisms that are self-adjoint for the bilinear form `B`, have trace zero and
annihilate the vector `v`. -/
noncomputable def tracelessSelfAdjointSubmodule : Submodule R (Module.End R M) :=
  B.selfAdjointSubmodule ⊓ LinearMap.ker (LinearMap.trace R M) ⊓
    LinearMap.ker (LinearMap.applyₗ v)

/-- An endomorphism lies in `LinearMap.BilinForm.tracelessSelfAdjointSubmodule B v` exactly when
it is self-adjoint for `B`, has trace zero and annihilates `v`. -/
@[simp]
theorem mem_tracelessSelfAdjointSubmodule_iff :
    A ∈ B.tracelessSelfAdjointSubmodule v ↔
      B.IsSelfAdjoint A ∧ LinearMap.trace R M A = 0 ∧ A v = 0 := by
  simp [tracelessSelfAdjointSubmodule, and_assoc]

end BilinForm

namespace IsOrthogonal

variable {e : M ≃ₗ[R] M}

/-- The conjugate `e A e⁻¹` of an endomorphism `A` by an equivalence `e` preserving the bilinear
form `B` is self-adjoint for `B` exactly when `A` is. -/
theorem isSelfAdjoint_conj_iff (he : B.IsOrthogonal e) :
    B.IsSelfAdjoint (e.conj A) ↔ B.IsSelfAdjoint A := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h (e x) (e y)
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, he _ _] using hxy
  · have hxy := h (e.symm x) (e.symm y)
    rw [← he, ← he (e.symm x)] at hxy
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using hxy

/-- Conjugation by an equivalence `e` preserving the bilinear form `B` carries the traceless
self-adjoint endomorphisms annihilating `v` to those annihilating `e v`. -/
theorem conj_mem_tracelessSelfAdjointSubmodule_iff (he : B.IsOrthogonal e) :
    e.conj A ∈ B.tracelessSelfAdjointSubmodule (e v) ↔
      A ∈ B.tracelessSelfAdjointSubmodule v := by
  simp [he.isSelfAdjoint_conj_iff]

end IsOrthogonal

end LinearMap
