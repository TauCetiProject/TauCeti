/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Induction on tensor products with monoid algebras

Over a commutative semiring `R`, a tensor with one factor in a monoid algebra can be expanded
using the monoid elements, moving coefficients to the other factor. For a principal left ideal
use the translates of its generator instead.

## Main results

* `MonoidAlgebra.span_singleton_tmul_induction`: the tensors `g a ⊗ m` generate
  `R[G] a ⊗[R] M` additively.
* `AddMonoidAlgebra.tmul_single_induction`: a linear property of the elements of `M ⊗ R[G]` may be
  checked on `m ⊗ single g 1` with `m` homogeneous.
-/

public section

namespace MonoidAlgebra

open TensorProduct
open TauCeti (spanSingletonGenerator exists_smul_spanSingletonGenerator)

/-- A property of `R[G] a ⊗[R] M` closed under addition holds everywhere if it holds on
`g a ⊗ m` for each `g : G` and `m : M`. No closure under `R`-scalars is required: the tensor
relation moves each coefficient to `m`. -/
@[elab_as_elim]
theorem span_singleton_tmul_induction {R G M : Type*} [CommSemiring R] [Monoid G]
    [AddCommMonoid M] [Module R M] (a : MonoidAlgebra R G)
    {motive : (Ideal.span {a} : Ideal (MonoidAlgebra R G)) ⊗[R] M → Prop}
    (tmul : ∀ (g : G) (m : M), motive ((of R G g • spanSingletonGenerator a) ⊗ₜ[R] m))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (t : (Ideal.span {a} : Ideal (MonoidAlgebra R G)) ⊗[R] M) : motive t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => exact add _ _ hx hy
  | tmul b m =>
    obtain ⟨x, rfl⟩ := exists_smul_spanSingletonGenerator b
    induction x using MonoidAlgebra.induction_on generalizing m with
    | of g => exact tmul g m
    | add x y hx hy =>
      rw [add_smul, TensorProduct.add_tmul]
      exact add _ _ (hx m) (hy m)
    | smul r x hx =>
      rw [smul_assoc, TensorProduct.smul_tmul]
      exact hx _

end MonoidAlgebra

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
