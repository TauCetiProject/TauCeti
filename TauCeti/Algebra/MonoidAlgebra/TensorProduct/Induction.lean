/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Induction on the tensor product of a graded module with a monoid algebra

Let `M` be a graded module over a commutative semiring `R`, and `G` a type. The tensor product
`M ⊗ R[G]` is spanned by the tensors `m ⊗ single g 1` with `m` homogeneous. This file states this as
an induction principle.

## Main results

* `AddMonoidAlgebra.tmul_single_induction`: a linear property of the elements of `M ⊗ R[G]` may be
  checked on `m ⊗ single g 1` with `m` homogeneous.
-/

public section

namespace AddMonoidAlgebra

open TensorProduct in
/-- Let `M` be a graded module. A property of the elements of `M ⊗ R[G]` that is stable under sums
and scalars and holds for `m ⊗ single g 1` with `m` homogeneous holds for every element. -/
@[elab_as_elim]
theorem tmul_single_induction {R G M I : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [DecidableEq I] (ℳ : I → Submodule R M) [DirectSum.Decomposition ℳ]
    {P : M ⊗[R] AddMonoidAlgebra R G → Prop} (zero : P 0) (add : ∀ v w, P v → P w → P (v + w))
    (smul : ∀ (c : R) v, P v → P (c • v))
    (tmul_single : ∀ i, ∀ m ∈ ℳ i, ∀ g, P (m ⊗ₜ single g 1)) (v : M ⊗[R] AddMonoidAlgebra R G) :
    P v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => exact add v w hv hw
  | tmul m a =>
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simpa using zero
  | add a b ha hb => simpa only [tmul_add] using add _ _ ha hb
  | single g c =>
  have hc : single g c = c • single g (1 : R) := by simp
  rw [hc, tmul_smul]
  refine smul c _ ?_
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simpa using zero
  | homogeneous m => exact tmul_single _ m m.property g
  | add m n hm hn => simpa only [add_tmul] using add _ _ hm hn

end AddMonoidAlgebra
