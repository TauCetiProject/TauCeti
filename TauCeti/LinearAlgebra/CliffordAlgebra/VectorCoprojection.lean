/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# The vectors of a Clifford algebra as the kernel of a projection

For a quadratic form `Q` on a free module `M`, in every characteristic, the vectors `ι(M)` form a
direct summand of the Clifford algebra `C(Q)`, as `ι` has a linear left inverse
(`CliffordAlgebra.exists_leftInverse_ι_of_free`). The projection of `C(Q)` onto a complement of
`ι(M)` describes the vectors by a linear equation, which stays valid after extension of scalars.

## Main declarations

* `CliffordAlgebra.vectorCoprojection`: a projection of `C(Q)` with kernel `ι(M)`.
* `CliffordAlgebra.vectorCoprojection_eq_zero_iff`: its kernel is `ι(M)`.
* `CliffordAlgebra.baseChange_vectorCoprojection_eq_zero_iff`: the kernel of its scalar extension to
  `A` is the image of `A ⊗[R] M`.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  (Q : QuadraticForm R M)

/-- A projection of `C(Q)` onto a complement of the vectors `ι(M)`, for a form on a free module:
`x ↦ x - ι (f x)` for a chosen linear left inverse `f` of `ι`. The complement depends on this
choice, but the kernel is `ι(M)` (`CliffordAlgebra.vectorCoprojection_eq_zero_iff`). -/
noncomputable def vectorCoprojection : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  LinearMap.id - ι Q ∘ₗ (exists_leftInverse_ι_of_free Q).choose

variable {Q}

/-- The projection `vectorCoprojection Q` kills the vectors. -/
@[simp]
theorem vectorCoprojection_ι (m : M) : vectorCoprojection Q (ι Q m) = 0 := by
  simp [vectorCoprojection, (exists_leftInverse_ι_of_free Q).choose_spec _]

/-- **The kernel of the scalar extension of `vectorCoprojection Q`** is the image of the scalar
extension of `ι`. -/
theorem baseChange_vectorCoprojection_eq_zero_iff {A : Type*} [CommRing A] [Algebra R A]
    {z : A ⊗[R] CliffordAlgebra Q} :
    (vectorCoprojection Q).baseChange A z = 0 ↔ z ∈ LinearMap.range ((ι Q).baseChange A) := by
  constructor
  · intro hz
    refine ⟨((exists_leftInverse_ι_of_free Q).choose).baseChange A z, ?_⟩
    rw [vectorCoprojection, LinearMap.baseChange_sub, LinearMap.sub_apply, LinearMap.baseChange_id,
      LinearMap.id_apply, sub_eq_zero, LinearMap.baseChange_comp, LinearMap.comp_apply] at hz
    exact hz.symm
  · rintro ⟨y, rfl⟩
    have h : vectorCoprojection Q ∘ₗ ι Q = 0 := LinearMap.ext vectorCoprojection_ι
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_zero,
      LinearMap.zero_apply]

/-- **The kernel of `vectorCoprojection Q`** consists of the vectors. -/
theorem vectorCoprojection_eq_zero_iff {x : CliffordAlgebra Q} :
    vectorCoprojection Q x = 0 ↔ x ∈ LinearMap.range (ι Q) := by
  constructor
  · intro hx
    rw [vectorCoprojection, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact ⟨_, hx.symm⟩
  · rintro ⟨m, rfl⟩
    exact vectorCoprojection_ι m

end CliffordAlgebra
