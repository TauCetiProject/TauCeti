/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The vectors of a Clifford algebra as the kernel of a projection

For a quadratic form `Q` on a projective module `M`, in every characteristic, the vectors `ι(M)`
form a direct summand of the Clifford algebra `C(Q)`, as `ι` has a linear left inverse
(`CliffordAlgebra.exists_leftInverse_ι_of_projective`). The projection of `C(Q)` onto a complement
of `ι(M)` describes the vectors by a linear equation, which stays valid after extension of scalars.

## Main declarations

* `CliffordAlgebra.vectorComplementProj`: a projection of `C(Q)` with kernel `ι(M)`.
* `CliffordAlgebra.vectorComplementProj_eq_zero_iff`: its kernel is `ι(M)`.
* `CliffordAlgebra.sub_vectorComplementProj_mem_range_ι`,
  `CliffordAlgebra.vectorComplementProj_vectorComplementProj`: it is the identity up to vectors, and
  idempotent.
* `CliffordAlgebra.baseChange_vectorComplementProj_eq_zero_iff`: the kernel of its scalar extension
  to `A` is the image of `A ⊗[R] M`.
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Projective R M]
  (Q : QuadraticForm R M)

/-- The chosen linear left inverse of `ι`, as an equality of linear maps. -/
private theorem choose_comp_ι :
    (exists_leftInverse_ι_of_projective Q).choose ∘ₗ ι Q = LinearMap.id :=
  LinearMap.ext (exists_leftInverse_ι_of_projective Q).choose_spec

/-- A projection of `C(Q)` onto a complement of the vectors `ι(M)`, for a form on a projective
module: `x ↦ x - ι (f x)` for a chosen linear left inverse `f` of `ι`. The complement depends on
this choice, but the kernel is `ι(M)` (`CliffordAlgebra.vectorComplementProj_eq_zero_iff`). -/
noncomputable def vectorComplementProj : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  LinearMap.id - ι Q ∘ₗ (exists_leftInverse_ι_of_projective Q).choose

variable {Q}

/-- **The kernel of `vectorComplementProj Q`** consists of the vectors. -/
theorem vectorComplementProj_eq_zero_iff {x : CliffordAlgebra Q} :
    vectorComplementProj Q x = 0 ↔ x ∈ LinearMap.range (ι Q) := by
  rw [LinearMap.range_eq_ker_of_leftInverse (LinearMap.congr_fun (choose_comp_ι Q)),
    LinearMap.mem_ker, vectorComplementProj, LinearMap.sub_apply, LinearMap.sub_apply,
    sub_eq_zero, sub_eq_zero, eq_comm]

/-- The projection `vectorComplementProj Q` kills the vectors. -/
@[simp]
theorem vectorComplementProj_ι (m : M) : vectorComplementProj Q (ι Q m) = 0 :=
  vectorComplementProj_eq_zero_iff.2 (LinearMap.mem_range_self _ m)

/-- **The kernel of the scalar extension of `vectorComplementProj Q`** is the image of the scalar
extension of `ι`. -/
theorem baseChange_vectorComplementProj_eq_zero_iff {A : Type*} [CommRing A] [Algebra R A]
    {z : A ⊗[R] CliffordAlgebra Q} :
    (vectorComplementProj Q).baseChange A z = 0 ↔ z ∈ LinearMap.range ((ι Q).baseChange A) := by
  rw [LinearMap.range_eq_ker_of_leftInverse (LinearMap.baseChange_leftInverse (choose_comp_ι Q)),
    LinearMap.mem_ker, vectorComplementProj, LinearMap.baseChange_sub, LinearMap.baseChange_id,
    LinearMap.baseChange_comp, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, sub_eq_zero,
    eq_comm]

variable (Q) in
/-- `vectorComplementProj Q` changes an element of `C(Q)` by a vector. -/
theorem sub_vectorComplementProj_mem_range_ι (x : CliffordAlgebra Q) :
    x - vectorComplementProj Q x ∈ LinearMap.range (ι Q) := by
  rw [vectorComplementProj, LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
  exact LinearMap.mem_range_self _ _

/-- `vectorComplementProj Q` is idempotent. -/
@[simp]
theorem vectorComplementProj_vectorComplementProj (x : CliffordAlgebra Q) :
    vectorComplementProj Q (vectorComplementProj Q x) = vectorComplementProj Q x := by
  rw [← mul_apply_eq_comp, vectorComplementProj,
    (LinearMap.isIdempotentElem_id_sub_comp_of_comp_eq_id (choose_comp_ι Q)).eq]

end CliffordAlgebra
