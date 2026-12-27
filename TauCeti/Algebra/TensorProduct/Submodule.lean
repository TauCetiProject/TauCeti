/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Bimodule

/-!
# Submodules over tensor-product algebras

For a submodule over a tensor product, forgetting the second action and restricting
scalars on the first preserves membership. For a bimodule over a tensor product, the
subbimodule spanned by a set is generated additively by its left and right translates
by pure tensors.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace Subbimodule

attribute [local instance] TensorProduct.Algebra.module

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
  [AddCommMonoid M] [Module k M] [Module A M] [Module B M]
  [IsScalarTower k A M] [IsScalarTower k B M] [SMulCommClass A B M]

/-- Forgetting the second action and restricting the first preserves membership. -/
theorem mem_restrictScalars_toSubmodule (S : Type*) [Semiring S] [Module S M] [SMul S A]
    [IsScalarTower S A M] {p : Submodule (A ⊗[k] B) M} {x : M} :
    x ∈ (toSubmodule p).restrictScalars S ↔ x ∈ p := by
  have hmem : x ∈ toSubmodule p ↔ x ∈ p := by
    rw [← SetLike.mem_coe, coe_toSubmodule, SetLike.mem_coe]
  exact (Submodule.restrictScalars_mem S _ x).trans hmem

end Subbimodule

/-- To prove an additive predicate throughout the span over the enveloping algebra of
`A ⊗[k] B`, it suffices to treat generators multiplied on both sides by pure tensors. -/
@[elab_as_elim]
theorem Submodule.span_induction_on_tensorProduct_enveloping
    {k A B X : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    [AddCommMonoid X] [Module ((A ⊗[k] B) ⊗[k] (A ⊗[k] B)ᵐᵒᵖ) X]
    {s : Set X} {x : X} {motive : X → Prop}
    (hx : x ∈ Submodule.span ((A ⊗[k] B) ⊗[k] (A ⊗[k] B)ᵐᵒᵖ) s)
    (tmul : ∀ y ∈ s, ∀ (a : A) (b : B) (c : A) (d : B),
      motive (((a ⊗ₜ[k] b) ⊗ₜ[k] op (c ⊗ₜ[k] d)) • y))
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v)) :
    motive x := by
  induction hx using Submodule.closure_induction with
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul_mem r y hy =>
    induction r using TensorProduct.inductionOn with
    | add r t hr ht => rw [add_smul]; exact add _ _ hr ht
    | tmul r t =>
      obtain ⟨t, rfl⟩ := op_surjective t
      induction r using TensorProduct.inductionOn with
      | add r r' hr hr' => rw [TensorProduct.add_tmul, add_smul]; exact add _ _ hr hr'
      | tmul a b =>
        induction t using TensorProduct.inductionOn with
        | add t t' ht ht' => rw [op_add, TensorProduct.tmul_add, add_smul]; exact add _ _ ht ht'
        | tmul c d => exact tmul y hy a b c d
